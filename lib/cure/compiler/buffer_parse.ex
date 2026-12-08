defmodule Cure.Compiler.BufferParse do
  @moduledoc """
  Ephemeral shared parsing context for an active buffer and saved providers.

  Imported grammar uses the canonical manifest and Expansion provider ordering.
  The active text is a read override, not a source write or an interface field.
  Checking and publication remain the caller's ordinary Program authority.
  """

  alias Cure.Compiler.Context, as: CompilerContext
  alias Cure.Compiler.{ModuleIndex, ModuleManifest, Parser, SourceResolver}
  alias Cure.Compiler.ModulePipeline.Expansion
  alias Cure.Compiler.Parser.{BuiltinFixity, FixityScan}

  @doc false
  def active?, do: not is_nil(CompilerContext.get(:buffer_parse))

  @doc false
  def scope(fun) do
    if CompilerContext.get(:buffer_parse) do
      fun.()
    else
      previous_index = CompilerContext.module_index()
      supplied = if previous_index, do: Map.values(previous_index.entries), else: []

      CompilerContext.with_context(
        [
          buffer_parse: %{sources: %{}, units: %{}, requested: MapSet.new(), supplied: supplied},
          module_index: previous_index
        ],
        fn -> SourceResolver.with_fresh_user_paths(fun) end
      )
    end
  end

  @doc false
  def parse(source, tokens, opts) do
    scope(fn ->
      file = Keyword.get(opts, :file, "nofile")
      path = Path.expand(file)
      edition = source_edition(source, opts)
      key = {path, file, :crypto.hash(:sha256, source), edition, Keyword.get(opts, :prelude_providers, [])}
      context = CompilerContext.get(:buffer_parse)
      CompilerContext.put(:buffer_parse, %{context | sources: Map.put(context.sources, path, source)})

      case Map.fetch(context.units, key) do
        {:ok, ast} ->
          emit(ast, file, opts)
          {:ok, ast}

        :error ->
          facts = FixityScan.harvest_source(source, file, BuiltinFixity.table())

          if Enum.any?(facts.uses, &user_module?(&1.target)) do
            expand_buffer(source, path, file, facts, opts)
          else
            Parser.parse(tokens, opts)
          end
      end
    end)
  end

  defp expand_buffer(_source, path, file, facts, opts) do
    with {:ok, sources, known} <- gather([path], %{}, %{}),
         reader = reader(sources),
         options = [
           package: "buffer",
           source_reader: reader,
           source_names: %{path => file},
           parser_options: %{path => opts},
           implicit_modules: %{path => facts.module || "Main"},
           known_modules: Map.keys(known),
           edition: Keyword.get(opts, :edition, Cure.Edition.current()),
           validate_fixity_cycles: Keyword.get(opts, :validate_fixity_cycles, false)
         ],
         {:ok, manifest} <- ModuleManifest.build(Map.keys(sources), options),
         {:ok, expanded} <- Expansion.run(manifest, options) do
      cache_units(expanded, opts)
      ast = Map.fetch!(expanded.asts, manifest.paths[path])
      emit(ast, file, opts)
      {:ok, ast}
    else
      {:error, {:module_skeleton_error, {"buffer", name}, reason}} when name == facts.module or name == "Main" ->
        {:error, reason}

      {:error, _} = error ->
        error
    end
  end

  @spec gather([Path.t()], %{optional(Path.t()) => String.t()}, %{optional(String.t()) => true}) ::
          {:ok, %{optional(Path.t()) => String.t()}, %{optional(String.t()) => true}} | {:error, term()}
  defp gather([], sources, known), do: {:ok, sources, known}

  defp gather([path | rest], sources, known) do
    if Map.has_key?(sources, path) do
      gather(rest, sources, known)
    else
      with {:ok, source} <- reader(CompilerContext.get(:buffer_parse).sources).(path) do
        facts = FixityScan.harvest_source(source, path, BuiltinFixity.table())
        references = Enum.uniq_by(facts.uses ++ facts.qualified_targets, & &1.target)
        names = references |> Enum.map(& &1.target) |> Enum.filter(&user_module?/1)

        with :ok <- index_requested(names),
             {:ok, providers, known} <- resolve(references, [], known) do
          gather(rest ++ providers, Map.put(sources, path, source), known)
        end
      end
    end
  end

  # Only requested identities participate in ambiguity checks. Unrelated
  # examples and test fixtures may legitimately share names such as Main.
  defp index_requested(names) do
    context = CompilerContext.get(:buffer_parse)
    requested = MapSet.union(context.requested, MapSet.new(names))

    if MapSet.equal?(requested, context.requested) do
      :ok
    else
      roots = CompilerContext.source_roots([])
      paths = Enum.flat_map(roots, &Path.wildcard(Path.join(&1, "**/*.cure")))
      sources = context.sources
      # Only real files on disk belong in `:cure_module_index`. Virtual buffers
      # such as `"nofile"` are already passed to `ModuleManifest.build` via
      # `sources`, whereas indexing a non-existent path would make downstream
      # `Program.module_slice_env/1` call `File.read/1` on it and fail with
      # `:enoent`.
      source_paths = sources |> Map.keys() |> Enum.filter(&File.regular?/1)
      paths = Enum.uniq(source_paths ++ paths)
      supplied_names = context.supplied |> Enum.flat_map(& &1.provided_modules) |> MapSet.new()
      missing = MapSet.difference(requested, supplied_names)

      with {:ok, discovered} <-
             ModuleIndex.build(paths,
               source_reader: reader(sources),
               only_modules: missing,
               ignore_unidentified: true,
               validate_dependencies: false
             ),
           {:ok, index} <-
             ModuleIndex.from_entries(context.supplied ++ Map.values(discovered.entries),
               validate_dependencies: false
             ) do
        CompilerContext.put(:module_index, index)
        CompilerContext.put(:buffer_parse, %{context | requested: requested})
        :ok
      else
        {:error, {:duplicate_module, name, paths}} ->
          {:error, {:duplicate_module_identity, name, paths}}

        {:error, _} = error ->
          error
      end
    end
  end

  @spec resolve([map()], [Path.t()], %{optional(String.t()) => true}) ::
          {:ok, [Path.t()], %{optional(String.t()) => true}}
  defp resolve([], paths, known), do: {:ok, Enum.uniq(paths), known}

  defp resolve([reference | rest], paths, known) do
    name = reference.target

    cond do
      ModuleIndex.compiler_owned?(name) ->
        resolve(rest, paths, Map.put(known, name, true))

      not user_module?(name) ->
        case SourceResolver.module_path(name) do
          {:ok, _path} -> resolve(rest, paths, Map.put(known, name, true))
          :not_found -> resolve(rest, paths, known)
        end

      true ->
        case SourceResolver.module_path(name) do
          {:ok, path} -> resolve(rest, [Path.expand(path) | paths], known)
          # Manifest validation produces the canonical missing identity error.
          :not_found -> resolve(rest, paths, known)
        end
    end
  end

  defp reader(overrides) do
    fn path ->
      case Map.fetch(overrides, Path.expand(path)) do
        {:ok, text} -> {:ok, text}
        :error -> File.read(path)
      end
    end
  end

  defp cache_units(expanded, opts) do
    context = CompilerContext.get(:buffer_parse)
    edition = Keyword.get(opts, :edition, Cure.Edition.current())

    units =
      Enum.reduce(expanded.asts, context.units, fn {identity, ast}, units ->
        path = expanded.manifest.entries[identity].source_path
        source = Map.fetch!(expanded.sources, identity)
        root? = path == Path.expand(Keyword.get(opts, :file, "nofile"))
        file = if root?, do: Keyword.get(opts, :file, "nofile"), else: path
        providers = if root?, do: Keyword.get(opts, :prelude_providers, []), else: []
        normalized_edition = source_edition(source, edition: edition)
        Map.put(units, {path, file, :crypto.hash(:sha256, source), normalized_edition, providers}, ast)
      end)

    CompilerContext.put(:buffer_parse, %{context | units: units})
  end

  # A `use` target that must be gathered from SOURCE (rather than resolved as an
  # already-known interface) is a user module. `Std.*` is the kernel-checked
  # standard library and `Trusted.*` is the second-level one; both are resolved
  # through `Cure.Stdlib.Paths`, so neither is a user module. Without the
  # `Trusted.` clause the buffer path looked for `Trusted.File` among the user
  # source roots, failed, and reported it as `missing_module` — even though the
  # file exists and `cure check` resolves it fine.
  defp user_module?(name) do
    not String.starts_with?(name, "Std.") and
      not String.starts_with?(name, "Trusted.") and
      not ModuleIndex.compiler_owned?(name)
  end

  defp source_edition(source, opts) do
    value = Cure.Edition.pragma_edition(source) || Keyword.get(opts, :edition, Cure.Edition.current())
    # Authoritative Compiler/Expansion validation still owns invalid-edition
    # diagnostics; this key only identifies already-validated parsed units.
    case Cure.Edition.parse(value) do
      {:ok, edition} -> edition
      {:error, _} -> value
    end
  end

  defp emit(ast, file, opts) do
    if Keyword.get(opts, :emit_events, true),
      do: Cure.Pipeline.Events.emit(:parser, :parse_complete, ast, Cure.Pipeline.Events.meta(file, 1))
  end
end
