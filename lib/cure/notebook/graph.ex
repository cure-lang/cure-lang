defmodule Cure.Notebook.Graph do
  @moduledoc """
  Cell dependency graph for Cure notebooks.

  A notebook cell may define names (`fn`, `type`, `rec`, ...) that later
  cells reference. This module derives that relationship statically so a
  notebook runner can re-evaluate only the cells an edit actually
  invalidated, instead of replaying the whole document.

  ## What is a dependency

  Cell *j* **depends on** cell *i* when *j* references a name that *i*
  defines. The graph is therefore directed from definer to user, and
  acyclic by construction when cells only reference names defined above
  them -- which is the only shape that evaluates successfully, since
  cells run top-to-bottom.

  A cell that references a name defined *below* it has no edge in that
  direction: the reference resolves to nothing, and the cell fails on its
  own. The graph does not attempt to model that.

  ## Invalidation

  `invalidated/2` answers the question a watch loop actually asks: *I
  edited cell N -- which cells must be re-evaluated?* The answer is cell
  N itself plus every cell that transitively depends on it. Cells before
  N, and cells that do not reach N, keep their previous results.

  ## Example

      markdown = \"\"\"
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      add(1, 2)
      ```
      \"\"\"

      graph = Cure.Notebook.Graph.build(markdown)
      Cure.Notebook.Graph.invalidated(graph, 1)
      #=> [1, 2]

      Cure.Notebook.Graph.invalidated(graph, 2)
      #=> [2]

  ## Limits

  The reference scan is *syntactic*: it walks the parsed AST for
  `{:variable, _, name}` nodes and collects the names. It does not
  resolve scopes, so a local binding that shadows a cell-defined name
  still registers as a reference. That over-approximation is deliberate
  -- a spurious edge costs one unnecessary re-evaluation, while a missed
  edge would leave a stale result on screen.
  """

  alias Cure.REPL.Session

  @typedoc "A cell's static footprint: the names it defines and the names it references."
  @type footprint :: %{
          defines: MapSet.t(String.t()),
          references: MapSet.t(String.t())
        }

  @typedoc "The dependency graph of a notebook."
  @type t :: %{
          cells: pos_integer(),
          footprints: %{pos_integer() => footprint()},
          edges: %{pos_integer() => [pos_integer()]}
        }

  @doc """
  Build the dependency graph for notebook Markdown.

  Options:

    * `:path` -- the notebook's path, used for diagnostics. Defaults to
      `"nofile.cure.md"`.
  """
  @spec build(String.t(), keyword()) :: t()
  def build(markdown, opts \\ []) when is_binary(markdown) do
    cells = Cure.Notebook.cells(markdown, Keyword.get(opts, :path, "nofile.cure.md"))

    footprints =
      Map.new(cells, fn cell ->
        {cell.index, footprint(cell.code)}
      end)

    %{
      cells: length(cells),
      footprints: footprints,
      edges: edges(footprints)
    }
  end

  @doc """
  The static footprint of one cell: the names it defines and the names it
  references.
  """
  @spec footprint(String.t()) :: footprint()
  def footprint(source) when is_binary(source) do
    %{
      defines: defined_names(source),
      references: referenced_names(source)
    }
  end

  @doc """
  Return the cells that must be re-evaluated when `cell` changes: the
  cell itself plus every cell that transitively depends on it, in
  ascending order.
  """
  @spec invalidated(t(), pos_integer()) :: [pos_integer()]
  def invalidated(%{cells: cells, edges: edges}, cell)
      when is_integer(cell) and cell >= 1 and cell <= cells do
    reachable(edges, [cell], MapSet.new([cell]))
    |> MapSet.to_list()
    |> Enum.sort()
  end

  @doc """
  Return the direct dependents of `cell` -- the cells that reference a
  name it defines.
  """
  @spec dependents(t(), pos_integer()) :: [pos_integer()]
  def dependents(%{edges: edges}, cell), do: Map.get(edges, cell, [])

  @doc """
  Return whether cell `a` transitively depends on cell `b`.
  """
  @spec depends_on?(t(), pos_integer(), pos_integer()) :: boolean()
  def depends_on?(graph, a, b) do
    b in invalidated(graph, a) and a != b
  end

  # -- Graph construction -----------------------------------------------------

  # An edge `i -> j` means "j depends on i": j references something i defines.
  # Only definitions *above* the referencing cell can be reached at evaluation
  # time, so an edge is only drawn when the definer precedes the user.
  defp edges(footprints) do
    indices = footprints |> Map.keys() |> Enum.sort()

    Map.new(indices, fn i ->
      defined = footprints[i].defines

      users =
        indices
        |> Enum.filter(&(&1 > i))
        |> Enum.filter(fn j ->
          not MapSet.disjoint?(footprints[j].references, defined)
        end)

      {i, users}
    end)
    |> Enum.reject(fn {_i, users} -> users == [] end)
    |> Map.new()
  end

  defp reachable(_edges, [], seen), do: seen

  defp reachable(edges, [cell | rest], seen) do
    next = Map.get(edges, cell, [])
    fresh = Enum.reject(next, &MapSet.member?(seen, &1))

    reachable(
      edges,
      rest ++ fresh,
      Enum.reduce(fresh, seen, &MapSet.put(&2, &1))
    )
  end

  # -- Name collection --------------------------------------------------------

  # The names a cell defines, taken from the same classification the REPL
  # session uses to decide what to absorb. A cell that is not a definition
  # (an expression) defines nothing.
  defp defined_names(source) do
    case Session.classify(source) do
      {:definitions, entries} ->
        entries
        |> Enum.map(&entry_name/1)
        |> Enum.reject(&is_nil/1)
        |> MapSet.new()

      :expression ->
        MapSet.new()
    end
  end

  # An entry's `:key` is `{:fn, name, arity, visibility}`, `{:type, name}`,
  # `{:rec, name}`, `{:interface, name}`, `{:implementation, iface, for}` or
  # `{:proof, name}`. The name is always the second element.
  defp entry_name(%{key: {_kind, name}}) when is_binary(name), do: name
  defp entry_name(%{key: {_kind, name, _arity, _visibility}}) when is_binary(name), do: name
  defp entry_name(%{key: {_kind, _interface, name}}) when is_binary(name), do: name
  defp entry_name(_entry), do: nil

  # Every name the cell's AST mentions. Over-approximates (see @moduledoc).
  #
  # Two places carry names, and both must be walked:
  #
  #   * `{:variable, meta, name}` children -- a bare identifier, a parameter
  #     reference, a type name.
  #   * `meta[:name]` -- the callee of a `function_call` and the name of a
  #     `function_def`. A call's arguments are children, but its callee is
  #     *not* a child node: `add(1, 2)` parses to
  #     `{:function_call, [name: "add", ...], [<1>, <2>]}`, so a walk that
  #     only looks at children never sees `add`.
  #
  # Meta also nests whole AST nodes (a `function_def`'s `params`, `return_type`
  # and body live there), so meta values are walked recursively too -- the same
  # reason `Cure.Compiler.Parser.collect_used_value/1` walks meta.
  defp referenced_names(source) do
    case Cure.quote(source, file: "notebook") do
      {:ok, ast} -> collect_variables(ast)
      {:error, _} -> MapSet.new()
    end
  end

  defp collect_variables({:variable, _meta, name}) when is_binary(name),
    do: MapSet.new([name])

  defp collect_variables({_tag, meta, children}) when is_list(children) do
    Enum.reduce(children, collect_meta_names(meta), fn child, acc ->
      MapSet.union(acc, collect_variables(child))
    end)
  end

  defp collect_variables(list) when is_list(list) do
    Enum.reduce(list, MapSet.new(), fn item, acc ->
      MapSet.union(acc, collect_variables(item))
    end)
  end

  defp collect_variables(_other), do: MapSet.new()

  # Names carried in a node's metadata: the `:name` keyword (a call's callee, a
  # definition's name) and any AST node nested in a meta value.
  defp collect_meta_names(meta) when is_list(meta) do
    Enum.reduce(meta, MapSet.new(), fn
      {:name, name}, acc when is_binary(name) -> MapSet.put(acc, name)
      {_key, value}, acc -> MapSet.union(acc, collect_variables(value))
      _other, acc -> acc
    end)
  end

  defp collect_meta_names(_meta), do: MapSet.new()
end
