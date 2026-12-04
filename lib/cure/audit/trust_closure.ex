defmodule Cure.Audit.TrustClosure do
  @moduledoc false

  alias Cure.Audit.{Ledger, Refs, Source}
  alias Cure.Compiler.Parser.{FixityScan, FixityTable}
  alias Cure.Elab.{Name, Program, SourceMetadata}

  @doc false
  def expand(env, path, opts \\ []) do
    paths =
      Enum.reduce(Map.keys(env.defs), %{env.module_owner => path}, fn name, paths ->
        case SourceMetadata.declaration_span(name) do
          %{path: source_path} when is_binary(source_path) ->
            Map.put_new(paths, Name.owner(name), source_path)

          _ ->
            paths
        end
      end)

    walk(env, Ledger.roots(env), %{}, %{}, paths, opts)
  end

  @doc false
  def source_path("Std." <> _ = owner, paths), do: namespace_source_path(owner, paths)
  def source_path("Trusted." <> _ = owner, paths), do: namespace_source_path(owner, paths)

  def source_path(owner, paths), do: recorded_source_path(owner, paths)

  defp namespace_source_path(owner, paths) do
    case Source.locate(owner) do
      {:error, :not_found} -> recorded_source_path(owner, paths)
      resolved -> resolved
    end
  end

  defp recorded_source_path(owner, paths) do
    case Map.get(paths, owner) do
      path when is_binary(path) ->
        if File.regular?(path), do: {:ok, path}, else: Source.locate(owner)

      _ ->
        Source.locate(owner)
    end
  end

  defp walk(env, [], _seen, _loaded, paths, _opts), do: {:ok, env, paths}

  defp walk(env, [name | rest], seen, loaded, paths, opts) do
    cond do
      Map.has_key?(seen, name) ->
        walk(env, rest, seen, loaded, paths, opts)

      match?(%{body: {:hole, "__interface_opaque__"}}, Map.get(env.defs, name)) ->
        owner = Name.owner(name)

        with false <- Map.has_key?(loaded, owner),
             {:ok, path} <- source_path(owner, paths),
             {:ok, source} <- File.read(path),
             ^owner <- FixityScan.harvest_source(source, path, FixityTable.new()).module,
             {:ok, full} <- Program.elaborate(source, file: path, source_roots: Keyword.get(opts, :source_roots, [])) do
          own_defs = Map.filter(full.defs, fn {key, _} -> Name.owner(key) == owner end)
          expanded = merge_owned(env, full, own_defs)
          paths = Map.put(paths, owner, path)

          paths =
            Enum.reduce(Map.keys(full.defs), paths, fn key, acc ->
              case SourceMetadata.declaration_span(key) do
                %{path: source_path} when is_binary(source_path) -> Map.put_new(acc, Name.owner(key), source_path)
                _ -> acc
              end
            end)

          walk(expanded, [name | rest], seen, Map.put(loaded, owner, true), paths, opts)
        else
          reason -> {:error, {:incomplete_trust_source_closure, name, reason}}
        end

      true ->
        refs =
          case Map.get(env.defs, name) do
            nil -> []
            definition -> Refs.globals(definition.type) ++ Refs.globals(definition.body)
          end

        walk(env, refs ++ rest, Map.put(seen, name, true), loaded, paths, opts)
    end
  end

  # This is a reporting view, never a new admission authority. Both sides came
  # from successful elaboration; only the defining owner's bodies replace its
  # deliberately opaque interface projection.
  defp merge_owned(env, full, own_defs) do
    %{
      env
      | defs: Map.merge(Map.merge(full.defs, env.defs), own_defs),
        families: Map.merge(full.families, env.families),
        ctors: Map.merge(full.ctors, env.ctors),
        ctor_to_family: Map.merge(full.ctor_to_family, env.ctor_to_family),
        certified: union(env.certified, full.certified),
        totality_certified: union(env.totality_certified, full.totality_certified)
    }
  end

  defp union(nil, right), do: right
  defp union(left, nil), do: left
  defp union(left, right), do: MapSet.union(left, right)
end
