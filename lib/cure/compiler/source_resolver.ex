defmodule Cure.Compiler.SourceResolver do
  @moduledoc """
  Resolve a Cure module NAME to a source PATH, on demand, by name only —
  the same resolution `Cure.Elab.Program.import_source_path/1` performs for
  `use` imports, reduced to the path (no elaboration-layer return tags).
  Used by the fixity resolver to walk the `use`-closure at parse time
  without a precomputed dependency graph. User-module matching uses the
  tolerant harvest (never a full parse), so it cannot recurse into fixity
  resolution.
  """

  alias Cure.Compiler.Context, as: CompilerContext
  alias Cure.Stdlib.Paths
  alias Cure.Compiler.Parser.FixityScan
  alias Cure.Compiler.Parser.FixityTable

  @doc false
  def with_fresh_user_paths(fun) do
    roots = CompilerContext.source_roots([])
    cache = CompilerContext.get(:source_resolver_cache, %{})
    CompilerContext.with_field(:source_resolver_cache, Map.delete(cache, roots), fun)
  end

  @spec module_path(String.t()) :: {:ok, Path.t()} | :not_found
  def module_path(name) when is_binary(name) do
    case indexed_path(name) do
      {:ok, _} = indexed ->
        indexed

      :not_found ->
        case stdlib_path(name) do
          {:ok, _} = ok -> ok
          :not_found -> user_path(name)
        end
    end
  end

  defp indexed_path(name) do
    case CompilerContext.module_index() do
      %Cure.Compiler.ModuleIndex{} = index ->
        case Cure.Compiler.ModuleIndex.fetch(index, name) do
          {:ok, entry} -> {:ok, entry.source_path}
          {:error, _} -> :not_found
        end

      _ ->
        :not_found
    end
  end

  defp stdlib_path("Std." <> _ = name),
    do: resolve_stdlib_name(name, Paths.standard_source_dirs())

  defp stdlib_path("Trusted." <> _ = name), do: resolve_stdlib_name(name, Paths.trusted_source_dirs())

  defp stdlib_path(_), do: :not_found

  # `Std.*` and `Trusted.*` share one resolution RULE (snake_case the segments,
  # try the legacy all-downcase join as a fallback) but NOT one directory set.
  #
  # They cannot share a set: `Trusted.Time` and `Std.Time` have the same stem,
  # and a union searched in `all_source_dirs/0` order finds `lib/std/time.cure`
  # first — so `use Trusted.Time` would silently resolve to the STANDARD LIBRARY
  # module. That is a namespace escape, not a near-miss: the caller asked for
  # the trusted layer and would get a different module with different types.
  #
  # Each namespace therefore searches only its own tree, with the embedded
  # package directories appended for `Std.*` (Regex lives there).
  defp resolve_stdlib_name(name, dirs) do
    case dirs do
      [] ->
        :not_found

      dirs ->
        segments = name |> String.split(".") |> tl()
        stems = [Enum.map_join(segments, "_", &Macro.underscore/1), String.downcase(Enum.join(segments, "_"))]

        dirs
        |> Enum.flat_map(fn dir -> Enum.map(stems, &Path.join(dir, &1 <> ".cure")) end)
        |> Enum.uniq()
        |> Enum.find(&File.exists?(&1, [:raw]))
        |> case do
          nil -> :not_found
          path -> {:ok, path}
        end
    end
  end

  defp user_path(name) do
    roots = CompilerContext.source_roots([])
    cache = CompilerContext.get(:source_resolver_cache, %{})

    map =
      case Map.get(cache, roots) do
        %{} = cached ->
          cached

        nil ->
          built = build_user_path_index(roots)
          CompilerContext.put(:source_resolver_cache, Map.put(cache, roots, built))
          built
      end

    case Map.fetch(map, name) do
      {:ok, [path]} -> {:ok, path}
      _ -> :not_found
    end
  end

  # Grouped by declared name (not `Map.put_new`'d to a single winner): two
  # source files under the same roots declaring the same module name is an
  # ambiguity the caller must not silently resolve by wildcard-scan order —
  # `user_path/1` above treats anything but exactly one candidate as
  # `:not_found`, matching the pre-caching behaviour this index replaces.
  defp build_user_path_index(roots) do
    roots
    |> Enum.flat_map(fn root -> Path.wildcard(Path.join(root, "**/*.cure")) end)
    |> Enum.uniq()
    |> Enum.reduce(%{}, fn path, acc ->
      case declared_module(path) do
        name when is_binary(name) and name != "" -> Map.update(acc, name, [path], &[path | &1])
        _ -> acc
      end
    end)
  end

  defp declared_module(path) do
    case File.read(path) do
      {:ok, source} -> FixityScan.harvest_source(source, path, FixityTable.new()).module
      _ -> nil
    end
  end
end
