defmodule CureSiteWeb.Notebook do
  @moduledoc """
  A live Cure notebook session for the browser notebook.

  Each notebook is a `GenServer` holding a mixed list of `:code` (Cure)
  and `:markdown` (prose) cells, the last run's results, and a
  `Cure.Notebook.Cache` for staleness detection and incremental
  re-evaluation. LiveView processes look a session up through
  `CureSiteWeb.Notebook.Registry` and subscribe to `CureSite.PubSub`
  (`"notebook:<id>"`) so multiple tabs stay synchronized in real time.

  ## Evaluation & Isolation

  Evaluation is delegated to `Cure.Notebook` — the same module the CLI
  uses — so a browser cell and a `cure notebook run` cell take identical
  code paths. `Cure.Notebook.Graph` decides what an edit invalidated, so
  editing one cell marks only that cell and its dependents stale and
  re-runs only those cells.

  Each run happens in a separate `spawn_opt` process with a hard kill
  timer and `:max_heap_size`, so a runaway cell is killed and reported
  rather than hanging or OOMing the session.
  """

  use GenServer, restart: :temporary

  alias Cure.Doc.Snippets
  alias Cure.Notebook
  alias Cure.Notebook.Cache
  alias Cure.Notebook.Livebook, as: LivebookFormat

  @registry CureSiteWeb.Notebook.Registry
  @supervisor CureSiteWeb.Notebook.Supervisor
  @pubsub CureSite.PubSub
  @run_timeout_ms 5_000
  @max_heap_words 64_000_000
  @idle_timeout_ms :timer.minutes(30)

  @type cell_type :: :code | :markdown

  @type cell :: %{
          index: pos_integer(),
          type: cell_type(),
          code: String.t(),
          skip: boolean(),
          silent: boolean(),
          expect_error: String.t() | nil
        }

  # -- Public API --------------------------------------------------------------

  @doc "PubSub topic for live multi-tab synchronization of notebook `id`."
  @spec topic(term()) :: String.t()
  def topic(id), do: "notebook:#{id}"

  @doc """
  Start a notebook session under the supervisor and register it.

  Returns `{:ok, pid}`.
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts \\ []) do
    id = Keyword.get(opts, :id, make_ref())
    GenServer.start_link(__MODULE__, Keyword.put(opts, :id, id), name: via(id))
  end

  @doc """
  Look up a running notebook session, starting one if it does not exist.

  Returns `{:ok, pid}`.
  """
  @spec ensure_started(term()) :: {:ok, pid()}
  def ensure_started(id) do
    case Registry.lookup(@registry, id) do
      [{pid, _}] ->
        {:ok, pid}

      [] ->
        case DynamicSupervisor.start_child(@supervisor, {__MODULE__, id: id}) do
          {:ok, pid} -> {:ok, pid}
          {:error, {:already_started, pid}} -> {:ok, pid}
        end
    end
  end

  @doc "Return the current cells."
  @spec cells(GenServer.server()) :: [cell()]
  def cells(server), do: GenServer.call(server, :cells)

  @doc "Return the last run's results (keyed/indexed by document cell index)."
  @spec results(GenServer.server()) :: [Notebook.result()]
  def results(server), do: GenServer.call(server, :results)

  @doc "Return the `MapSet` of document cell indices that are currently stale."
  @spec stale_indices(GenServer.server()) :: MapSet.t(pos_integer())
  def stale_indices(server), do: GenServer.call(server, :stale_indices)

  @doc "Replace the cell list (a list of `%{code: ...}` maps)."
  @spec set_cells(GenServer.server(), [map()]) :: :ok
  def set_cells(server, cells) when is_list(cells),
    do: GenServer.call(server, {:set_cells, cells})

  @doc "Insert a new cell at 1-based `index` (clamped to valid range)."
  @spec insert_cell(GenServer.server(), pos_integer(), map()) :: [cell()]
  def insert_cell(server, index, cell) when is_integer(index) and is_map(cell),
    do: GenServer.call(server, {:insert_cell, index, cell})

  @doc "Move the cell at `index` `:up` or `:down` by one position."
  @spec move_cell(GenServer.server(), pos_integer(), :up | :down) :: [cell()]
  def move_cell(server, index, direction) when direction in [:up, :down],
    do: GenServer.call(server, {:move_cell, index, direction})

  @doc "Clear all cached results and reset the notebook session."
  @spec reset(GenServer.server()) :: :ok
  def reset(server), do: GenServer.call(server, :reset)

  @doc """
  Evaluate the notebook, returning one result map per Cure cell.

  Only cells invalidated since the last run are re-evaluated; the rest
  carry their previous result over.
  """
  @spec run(GenServer.server(), keyword()) ::
          {:ok, [Notebook.result()]} | {:error, String.t()}
  def run(server, opts \\ []) do
    timeout = Keyword.get(opts, :timeout_ms, @run_timeout_ms)
    GenServer.call(server, {:run, opts}, timeout + 1_000)
  end

  @doc """
  Evaluate a single Cure cell (and any stale prerequisites above it),
  returning the updated results list.
  """
  @spec run_cell(GenServer.server(), pos_integer(), keyword()) ::
          {:ok, [Notebook.result()]} | {:error, String.t()}
  def run_cell(server, index, opts \\ []) when is_integer(index) do
    timeout = Keyword.get(opts, :timeout_ms, @run_timeout_ms)
    GenServer.call(server, {:run_cell, index, opts}, timeout + 1_000)
  end

  @doc "The `.cure.md` Markdown source of the notebook, in document order."
  @spec markdown(GenServer.server()) :: String.t()
  def markdown(server), do: GenServer.call(server, :markdown)

  @doc "Export the notebook as an Elixir Livebook `.livemd` document."
  @spec export_livemd(GenServer.server(), keyword()) :: String.t()
  def export_livemd(server, opts \\ []), do: GenServer.call(server, {:export_livemd, opts})

  @doc """
  Replace the notebook's cells by importing a `.cure.md` or `.livemd` string.
  """
  @spec import_source(GenServer.server(), String.t()) :: [cell()]
  def import_source(server, source) when is_binary(source),
    do: GenServer.call(server, {:import_source, source})

  # -- GenServer ---------------------------------------------------------------

  @impl true
  def init(opts) do
    id = Keyword.get(opts, :id)
    cells = Keyword.get(opts, :cells, [])
    idle_timeout_ms = Keyword.get(opts, :idle_timeout_ms, @idle_timeout_ms)

    {:ok,
     %{
       id: id,
       cells: normalize_cells(cells),
       results: [],
       cache: nil,
       idle_timeout_ms: idle_timeout_ms
     }, idle_timeout_ms}
  end

  @impl true
  def handle_call(:cells, _from, state),
    do: {:reply, state.cells, state, state.idle_timeout_ms}

  def handle_call(:results, _from, state),
    do: {:reply, state.results, state, state.idle_timeout_ms}

  def handle_call(:stale_indices, _from, state),
    do: {:reply, compute_stale_indices(state), state, state.idle_timeout_ms}

  def handle_call(:markdown, _from, state),
    do: {:reply, to_markdown(state.cells), state, state.idle_timeout_ms}

  def handle_call({:export_livemd, opts}, _from, state) do
    livemd = state.cells |> to_markdown() |> LivebookFormat.to_livemd(opts)
    {:reply, livemd, state, state.idle_timeout_ms}
  end

  def handle_call({:set_cells, cells}, _from, state) do
    next = %{state | cells: normalize_cells(cells)}
    broadcast(next)
    {:reply, :ok, next, state.idle_timeout_ms}
  end

  def handle_call({:insert_cell, index, cell}, _from, state) do
    pos = max(0, min(index - 1, length(state.cells)))
    updated_cells = state.cells |> List.insert_at(pos, cell) |> normalize_cells()
    next = %{state | cells: updated_cells}
    broadcast(next)
    {:reply, updated_cells, next, state.idle_timeout_ms}
  end

  def handle_call({:move_cell, index, direction}, _from, state) do
    updated_cells = swap_cell(state.cells, index, direction) |> normalize_cells()
    next = %{state | cells: updated_cells, cache: nil}
    broadcast(next)
    {:reply, updated_cells, next, state.idle_timeout_ms}
  end

  def handle_call(:reset, _from, state) do
    next = %{state | results: [], cache: nil}
    broadcast(next)
    {:reply, :ok, next, state.idle_timeout_ms}
  end

  def handle_call({:import_source, source}, _from, state) do
    cure_md =
      if livemd_source?(source) do
        LivebookFormat.from_livemd(source)
      else
        source
      end

    cells = parse_markdown_to_cells(cure_md) |> normalize_cells()
    next = %{state | cells: cells, results: [], cache: nil}
    broadcast(next)
    {:reply, cells, next, state.idle_timeout_ms}
  end

  def handle_call({:run, opts}, _from, state) do
    markdown = to_markdown(state.cells)

    case run_isolated(markdown, state.cache, opts) do
      {:ok, raw_results, cache} ->
        results = map_results_to_doc_indices(state.cells, raw_results)
        next = %{state | results: results, cache: cache}
        broadcast(next)
        {:reply, {:ok, results}, next, state.idle_timeout_ms}

      {:error, reason} ->
        {:reply, {:error, reason}, state, state.idle_timeout_ms}
    end
  end

  def handle_call({:run_cell, doc_index, opts}, _from, state) do
    case code_ordinal_for(state.cells, doc_index) do
      nil ->
        {:reply, {:ok, state.results}, state, state.idle_timeout_ms}

      code_ordinal ->
        markdown = to_markdown(state.cells)
        run_opts = Keyword.put(opts, :only, [code_ordinal])

        case run_isolated_single(markdown, state.cache, code_ordinal, run_opts) do
          {:ok, raw_results, cache} ->
            results = map_results_to_doc_indices(state.cells, raw_results)
            next = %{state | results: results, cache: cache}
            broadcast(next)
            {:reply, {:ok, results}, next, state.idle_timeout_ms}

          {:error, reason} ->
            {:reply, {:error, reason}, state, state.idle_timeout_ms}
        end
    end
  end

  @impl true
  def handle_info(:timeout, state) do
    {:stop, :normal, state}
  end

  # -- Isolated evaluation -----------------------------------------------------

  defp run_isolated(markdown, cache, opts) do
    run_in_worker(opts, fn eval_opts ->
      do_run(markdown, cache, eval_opts)
    end)
  end

  defp run_isolated_single(markdown, cache, code_ordinal, opts) do
    run_in_worker(opts, fn eval_opts ->
      case cache do
        nil ->
          results = Notebook.run(markdown, Keyword.put(eval_opts, :only, [code_ordinal]))
          {:ok, results, Cache.build(markdown, results)}

        existing ->
          stale = Cache.stale_cells(existing, markdown)
          targets = Enum.uniq([code_ordinal | Enum.filter(stale, &(&1 <= code_ordinal))])

          {:ok, results, updated} =
            Notebook.run_cached(existing, markdown, Keyword.put(eval_opts, :only, targets))

          {:ok, results, updated}
      end
    end)
  end

  defp run_in_worker(opts, fun) do
    timeout_ms = Keyword.get(opts, :timeout_ms, @run_timeout_ms)
    max_heap_words = Keyword.get(opts, :max_heap_words, @max_heap_words)
    eval_opts = run_opts(opts)
    parent = self()
    ref = make_ref()

    {pid, monitor} =
      :erlang.spawn_opt(
        fn ->
          result =
            :global.trans(
              {__MODULE__, :repl_session},
              fn -> fun.(eval_opts) end,
              [node()]
            )

          send(parent, {ref, result})
        end,
        [:monitor, max_heap_size: max_heap_words, message_queue_data: :off_heap]
      )

    receive do
      {^ref, result} ->
        Process.demonitor(monitor, [:flush])
        result

      {:DOWN, ^monitor, :process, ^pid, reason} ->
        {:error, "evaluation crashed: #{inspect(reason)}"}
    after
      timeout_ms ->
        Process.demonitor(monitor, [:flush])
        Process.exit(pid, :kill)
        {:error, "evaluation timed out after #{timeout_ms} ms"}
    end
  end

  defp do_run(markdown, nil, opts) do
    results = Notebook.run(markdown, opts)
    {:ok, results, Cache.build(markdown, results)}
  end

  defp do_run(markdown, cache, opts) do
    {:ok, results, updated} = Notebook.run_cached(cache, markdown, opts)
    {:ok, results, updated}
  end

  # -- PubSub ------------------------------------------------------------------

  defp broadcast(%{id: nil}), do: :ok

  defp broadcast(state) do
    if Process.whereis(@pubsub) do
      Phoenix.PubSub.broadcast(
        @pubsub,
        topic(state.id),
        {:notebook_updated,
         %{
           cells: state.cells,
           results: state.results,
           stale: compute_stale_indices(state)
         }}
      )
    end

    :ok
  end

  # -- Internals ---------------------------------------------------------------

  defp via(id), do: {:via, Registry, {@registry, id}}

  defp run_opts(opts) do
    [path: "notebook.cure.md", quiet: true, io: :stdio]
    |> Keyword.merge(Keyword.take(opts, [:project_dir, :source_roots, :uses]))
  end

  defp normalize_cells(cells) do
    cells
    |> Enum.with_index(1)
    |> Enum.map(fn {cell, index} ->
      type =
        case Map.get(cell, :type, :code) do
          :markdown -> :markdown
          "markdown" -> :markdown
          _ -> :code
        end

      %{
        index: index,
        type: type,
        code: Map.get(cell, :code, ""),
        skip: Map.get(cell, :skip, false),
        silent: Map.get(cell, :silent, false),
        expect_error: Map.get(cell, :expect_error)
      }
    end)
  end

  defp swap_cell(cells, index, :up) when index > 1 do
    i = index - 1
    prev = Enum.at(cells, i - 1)
    curr = Enum.at(cells, i)

    if prev && curr do
      cells |> List.replace_at(i - 1, curr) |> List.replace_at(i, prev)
    else
      cells
    end
  end

  defp swap_cell(cells, index, :down) do
    i = index - 1
    curr = Enum.at(cells, i)
    next = Enum.at(cells, i + 1)

    if curr && next do
      cells |> List.replace_at(i, next) |> List.replace_at(i + 1, curr)
    else
      cells
    end
  end

  defp swap_cell(cells, _index, _dir), do: cells

  defp to_markdown(cells) do
    cells
    |> Enum.map_join("\n\n", fn
      %{type: :markdown, code: text} ->
        String.trim_trailing(text)

      %{type: :code} = cell ->
        tags =
          []
          |> then(fn t -> if cell.skip, do: ["skip" | t], else: t end)
          |> then(fn t -> if cell.silent, do: ["silent" | t], else: t end)
          |> then(fn t ->
            if is_binary(cell.expect_error) and cell.expect_error != "" do
              [cell.expect_error | t]
            else
              t
            end
          end)
          |> Enum.reverse()

        tag_str = if tags == [], do: "", else: " " <> Enum.join(tags, " ")
        "```cure#{tag_str}\n#{cell.code}\n```"
    end)
    |> Kernel.<>("\n")
  end

  # Map 1-based code-cell ordinal -> 1-based document cell index.
  defp code_index_map(cells) do
    cells
    |> Enum.filter(&(&1.type == :code))
    |> Enum.with_index(1)
    |> Map.new(fn {cell, ordinal} -> {ordinal, cell.index} end)
  end

  defp code_ordinal_for(cells, doc_index) do
    cells
    |> Enum.filter(&(&1.type == :code))
    |> Enum.with_index(1)
    |> Enum.find_value(fn {cell, ordinal} -> if cell.index == doc_index, do: ordinal end)
  end

  defp map_results_to_doc_indices(cells, raw_results) do
    mapping = code_index_map(cells)

    Enum.map(raw_results, fn res ->
      doc_idx = Map.get(mapping, res.index, res.index)
      %{res | index: doc_idx}
    end)
  end

  defp compute_stale_indices(%{cache: nil, cells: cells}) do
    cells
    |> Enum.filter(&(&1.type == :code))
    |> Enum.map(& &1.index)
    |> MapSet.new()
  end

  defp compute_stale_indices(%{cache: cache, cells: cells}) do
    mapping = code_index_map(cells)
    markdown = to_markdown(cells)

    cache
    |> Cache.stale_cells(markdown)
    |> Enum.map(&Map.get(mapping, &1, &1))
    |> MapSet.new()
  end

  defp livemd_source?(source) do
    String.contains?(source, "<!-- livebook:") or
      (String.contains?(source, "Mix.install(") and String.contains?(source, "Cure.Livebook"))
  end

  defp parse_markdown_to_cells(markdown) do
    markdown
    |> String.split("\n")
    |> split_markdown_blocks([], [])
    |> Enum.reverse()
  end

  defp split_markdown_blocks([], prose_acc, cells_acc) do
    flush_prose(prose_acc, cells_acc)
  end

  defp split_markdown_blocks([line | rest], prose_acc, cells_acc) do
    trimmed = String.trim_leading(line)

    case Regex.run(~r/^(`{3,}|~{3,})\s*cure(?:\s+(.*))?$/, trimmed) do
      [_, fence | extra_list] ->
        cells_acc = flush_prose(prose_acc, cells_acc)
        {code_lines, remaining} = collect_until_close(rest, fence, [])
        info = "cure " <> (List.first(extra_list) || "")
        tags = Snippets.tags(info)

        expect_error =
          tags
          |> Enum.find(&Regex.match?(~r/^E\d{3}$/, &1))

        cell = %{
          type: :code,
          code: Enum.join(code_lines, "\n"),
          skip: MapSet.member?(tags, "skip"),
          silent: MapSet.member?(tags, "silent"),
          expect_error: expect_error
        }

        split_markdown_blocks(remaining, [], [cell | cells_acc])

      _ ->
        split_markdown_blocks(rest, [line | prose_acc], cells_acc)
    end
  end

  defp flush_prose(prose_acc, cells_acc) do
    text = prose_acc |> Enum.reverse() |> Enum.join("\n") |> String.trim()

    if text == "" do
      cells_acc
    else
      [%{type: :markdown, code: text} | cells_acc]
    end
  end

  defp collect_until_close([], _fence, acc), do: {Enum.reverse(acc), []}

  defp collect_until_close([line | rest], fence, acc) do
    if String.trim(line) == fence do
      {Enum.reverse(acc), rest}
    else
      collect_until_close(rest, fence, [line | acc])
    end
  end
end
