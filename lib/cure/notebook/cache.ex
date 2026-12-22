defmodule Cure.Notebook.Cache do
  @moduledoc """
  Compiled-artifact cache for Cure notebooks (`.cnb` files).

  A `.cnb` file is the result of running a `.cure.md` notebook: the
  cells, their results, and the dependency graph, each cell stamped with
  a content hash so a later run can tell what changed.

  ## Why per-cell hashing

  A whole-file hash would invalidate the entire cache on any edit, which
  defeats `Cure.Notebook.Graph` -- the graph exists precisely so an edit
  to one cell only re-runs that cell and its dependents. The cache
  therefore stores a hash per cell and re-runs a cell when:

    * its own code changed (the hash differs), **or**
    * a cell it depends on was re-run (the dependency was invalidated).

  That is the same closure `Cure.Notebook.Graph.invalidated/2` computes,
  applied across runs instead of within one.

  ## File format

  Follows the `Cure.REPL.Snap` precedent:

      "CURECNB\\0" <> <<0x01>> <> gzip(term_to_binary(cnb_map))

  The `cnb_map` contains:

    * `cells` -- list of `%{index, line, code, hash, status, output}`
    * `graph` -- the dependency graph (`Cure.Notebook.Graph.t()`)
    * `source_hash` -- hash of the whole notebook source, for a fast
      "nothing changed at all" check
    * `cnb_vsn` -- schema version string

  ## Staleness

  `stale_cells/2` answers the question a runner asks: *given this cache
  and the current source, which cells must be re-evaluated?* It compares
  each cell's stored hash against the hash of the same cell in the
  current source, then takes the transitive closure over the graph.
  """

  alias Cure.Notebook
  alias Cure.Notebook.Graph

  @magic "CURECNB\0"
  @vsn <<0x01>>
  @cnb_vsn "0.1"

  @type cell_entry :: %{
          index: pos_integer(),
          line: pos_integer(),
          code: String.t(),
          hash: String.t(),
          status: atom(),
          output: String.t()
        }

  @type t :: %{
          cells: [cell_entry()],
          graph: Graph.t(),
          source_hash: String.t(),
          cnb_vsn: String.t()
        }

  @doc """
  Build a cache map from a notebook source and its run results.

  The graph is derived from the same source, and each cell is stamped
  with a content hash of its code.
  """
  @spec build(String.t(), [Notebook.result()], keyword()) :: t()
  def build(markdown, results, opts \\ []) when is_binary(markdown) do
    path = Keyword.get(opts, :path, "nofile.cure.md")
    cells = Notebook.cells(markdown, path)

    entries =
      Enum.map(cells, fn cell ->
        result = Enum.find(results, &(&1.index == cell.index))

        %{
          index: cell.index,
          line: cell.line,
          code: cell.code,
          hash: cell_hash(cell),
          status: (result && result.status) || :skipped,
          output: (result && result.output) || ""
        }
      end)

    %{
      cells: entries,
      graph: Graph.build(markdown, path: path),
      source_hash: hash(markdown),
      cnb_vsn: @cnb_vsn
    }
  end

  @doc """
  The `.cnb` cache path for a notebook source path.

  A notebook's extension is two segments (`.cure.md`), so a single
  `Path.rootname/2` is not enough -- it would leave `tour.cure` and yield
  `tour.cure.cnb`. Strip the `.cure.md` suffix when present, else just the
  final extension.

      iex> Cure.Notebook.Cache.path_for("tour.cure.md")
      "tour.cnb"

      iex> Cure.Notebook.Cache.path_for("notes.md")
      "notes.cnb"
  """
  @spec path_for(Path.t()) :: Path.t()
  def path_for(path) when is_binary(path) do
    base =
      case String.replace_suffix(path, ".cure.md", "") do
        ^path -> Path.rootname(path, Path.extname(path))
        stripped -> stripped
      end

    base <> ".cnb"
  end

  @doc """
  Write a cache map to a `.cnb` file.
  """
  @spec save(t(), Path.t()) :: :ok | {:error, term()}
  def save(%{} = cnb, path) when is_binary(path) do
    bytes = @magic <> @vsn <> :zlib.gzip(:erlang.term_to_binary(cnb))

    case File.write(path, bytes) do
      :ok -> :ok
      {:error, reason} -> {:error, {:file_write_error, path, reason}}
    end
  end

  @doc """
  Read a `.cnb` file.

  Returns `{:ok, cnb_map}`, `{:error, :E071}` on a schema mismatch,
  `{:error, :corrupt}` on malformed data, or
  `{:error, {:file_read_error, path, reason}}` on I/O failure.
  """
  @spec load(Path.t()) :: {:ok, t()} | {:error, term()}
  def load(path) when is_binary(path) do
    case File.read(path) do
      {:ok, bytes} -> deserialize(bytes)
      {:error, reason} -> {:error, {:file_read_error, path, reason}}
    end
  end

  @doc """
  The cells that must be re-evaluated given a cache and the current
  notebook source, in ascending order.

  A cell is stale when its code hash differs from the cached one, or
  when it transitively depends on a stale cell. A cell that is new (not
  in the cache) is stale.
  """
  @spec stale_cells(t(), String.t(), keyword()) :: [pos_integer()]
  def stale_cells(%{cells: cached}, markdown, opts \\ []) when is_binary(markdown) do
    path = Keyword.get(opts, :path, "nofile.cure.md")
    current = Notebook.cells(markdown, path)
    graph = Graph.build(markdown, path: path)

    cached_by_index = Map.new(cached, &{&1.index, &1})

    # A cell is directly stale when it is new, its code changed, or its tags changed.
    directly_stale =
      current
      |> Enum.filter(fn cell ->
        case Map.get(cached_by_index, cell.index) do
          nil -> true
          entry -> entry.hash != cell_hash(cell)
        end
      end)
      |> Enum.map(& &1.index)

    # Then propagate: everything that transitively depends on a stale cell
    # is stale too.
    directly_stale
    |> Enum.flat_map(&Graph.invalidated(graph, &1))
    |> Enum.uniq()
    |> Enum.sort()
  end

  @doc """
  Return the cached results that are still valid, keyed by cell index.

  A cell whose index is in `stale` is excluded; the caller re-runs it.
  """
  @spec fresh_results(t(), [pos_integer()]) :: %{pos_integer() => Notebook.result()}
  def fresh_results(%{cells: cached}, stale) do
    cached
    |> Enum.reject(&(&1.index in stale))
    |> Map.new(fn entry ->
      {entry.index,
       %{
         index: entry.index,
         line: entry.line,
         code: entry.code,
         status: entry.status,
         output: entry.output
       }}
    end)
  end

  @doc "Content hash of a cell's code or a whole source string."
  @spec hash(String.t()) :: String.t()
  def hash(text) when is_binary(text) do
    :crypto.hash(:sha256, text)
    |> Base.encode16(case: :lower)
    |> binary_part(0, 16)
  end

  # Hash a cell's code together with its tags so toggling `skip`, `silent`,
  # or an `E###` tag invalidates the cell even when the code is unchanged.
  defp cell_hash(%{code: code, tags: tags}) do
    if MapSet.size(tags) == 0 do
      hash(code)
    else
      tag_str = tags |> MapSet.to_list() |> Enum.sort() |> Enum.join(",")
      hash(tag_str <> "\0" <> code)
    end
  end

  # -- Internal ----------------------------------------------------------------

  defp deserialize(<<@magic, version::binary-size(1), rest::binary>>) do
    if version == @vsn do
      try do
        cnb = rest |> :zlib.gunzip() |> :erlang.binary_to_term([:safe])

        case Map.get(cnb, :cnb_vsn) do
          @cnb_vsn -> {:ok, cnb}
          nil -> {:ok, cnb}
          _other -> {:error, :E071}
        end
      rescue
        _ -> {:error, :corrupt}
      end
    else
      {:error, :E071}
    end
  end

  defp deserialize(_), do: {:error, :corrupt}
end
