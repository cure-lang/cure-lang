defmodule CureSiteWeb.Notebook do
  @moduledoc """
  A live Cure notebook session for the browser notebook (Phase 4).

  Each notebook is a `GenServer` holding the cell list and the last run's
  results. LiveView processes look a session up through
  `CureSiteWeb.Notebook.Registry` and drive it with `set_cells/2` and
  `run/2`.

  ## Why a separate process

  A notebook session must outlive a single LiveView mount: a page reload
  or a second browser tab should see the same cells and results. It must
  also be killable — notebook code is user-supplied, so a runaway cell
  cannot be allowed to take the site down. A supervised `GenServer` per
  notebook gives both: the session survives reconnects, and a crash is
  contained by the supervisor.

  ## Evaluation

  Evaluation is delegated to `Cure.Notebook` — the same module the CLI
  uses — so a browser cell and a `cure notebook run` cell take identical
  code paths. `Cure.Notebook.Graph` decides what an edit invalidated, so
  editing one cell re-runs only that cell and its dependents.

  ## Isolation

  `Cure.Notebook.run/2` evaluates in the calling process. Running it
  directly in the `GenServer` would mean a runaway cell blocks the
  session; instead each run happens in a linked `Task` with a timeout, so
  a cell that never terminates is killed and reported rather than hanging
  the notebook.
  """

  use GenServer, restart: :temporary

  alias Cure.Notebook

  @registry CureSiteWeb.Notebook.Registry
  @supervisor CureSiteWeb.Notebook.Supervisor
  @run_timeout_ms 5_000
  @max_heap_words 64_000_000
  @idle_timeout_ms :timer.minutes(30)

  # -- Public API --------------------------------------------------------------

  @doc """
  Start a notebook session under the supervisor and register it.

  Returns `{:ok, pid}`.
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts \\ []) do
    id = Keyword.get(opts, :id, make_ref())
    GenServer.start_link(__MODULE__, opts, name: via(id))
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
  @spec cells(GenServer.server()) :: [Notebook.cell()]
  def cells(server), do: GenServer.call(server, :cells)

  @doc "Return the last run's results."
  @spec results(GenServer.server()) :: [Notebook.result()]
  def results(server), do: GenServer.call(server, :results)

  @doc "Replace the cell list (a list of `%{code: ...}` maps)."
  @spec set_cells(GenServer.server(), [map()]) :: :ok
  def set_cells(server, cells) when is_list(cells),
    do: GenServer.call(server, {:set_cells, cells})

  @doc """
  Evaluate the notebook, returning one result map per cell.

  Only cells invalidated since the last run are re-evaluated; the rest
  carry their previous result over.

  Returns `{:ok, results}`, or `{:error, reason}` when the evaluation
  timed out or crashed (a runaway cell is killed rather than allowed to
  hang the session).
  """
  @spec run(GenServer.server(), keyword()) ::
          {:ok, [Notebook.result()]} | {:error, String.t()}
  def run(server, opts \\ []) do
    timeout = Keyword.get(opts, :timeout_ms, @run_timeout_ms)
    GenServer.call(server, {:run, opts}, timeout + 1_000)
  end

  @doc "The Markdown source of the notebook, in document order."
  @spec markdown(GenServer.server()) :: String.t()
  def markdown(server), do: GenServer.call(server, :markdown)

  # -- GenServer ---------------------------------------------------------------

  @impl true
  def init(opts) do
    cells = Keyword.get(opts, :cells, [])
    idle_timeout_ms = Keyword.get(opts, :idle_timeout_ms, @idle_timeout_ms)

    {:ok,
     %{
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

  def handle_call(:markdown, _from, state),
    do: {:reply, to_markdown(state.cells), state, state.idle_timeout_ms}

  def handle_call({:set_cells, cells}, _from, state) do
    {:reply, :ok, %{state | cells: normalize_cells(cells)}, state.idle_timeout_ms}
  end

  def handle_call({:run, opts}, _from, state) do
    markdown = to_markdown(state.cells)

    case run_isolated(markdown, state.cache, opts) do
      {:ok, results, cache} ->
        {:reply, {:ok, results}, %{state | results: results, cache: cache},
         state.idle_timeout_ms}

      {:error, reason} ->
        {:reply, {:error, reason}, state, state.idle_timeout_ms}
    end
  end

  @impl true
  def handle_info(:timeout, state) do
    {:stop, :normal, state}
  end

  # Evaluate in a separate process with a hard kill timer and heap cap, so a
  # cell that never terminates or allocates without bound cannot hang or OOM
  # the session. Same technique `CureSiteWeb.Eval` uses: `spawn_opt` with
  # `:max_heap_size` + `:monitor`, kill on timeout.
  #
  # Runs inside a node-local `:global.trans/3` lock so concurrent notebook
  # sessions do not clobber the process-global `:"Cure.Repl.Session"` BEAM
  # module mid-evaluation; if the worker crashes or is killed, `:global`
  # releases the lock automatically.
  defp run_isolated(markdown, cache, opts) do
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
              fn -> do_run(markdown, cache, eval_opts) end,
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
    {:ok, results, Notebook.Cache.build(markdown, results)}
  end

  defp do_run(markdown, cache, opts) do
    {:ok, results, updated} = Notebook.run_cached(cache, markdown, opts)
    {:ok, results, updated}
  end

  # -- Internals ---------------------------------------------------------------

  defp via(id), do: {:via, Registry, {@registry, id}}

  defp run_opts(opts) do
    [path: "notebook.cure.md", quiet: true, io: :stdio]
    |> Keyword.merge(Keyword.take(opts, [:project_dir, :source_roots, :uses]))
  end

  # A cell is a map with at least `:code`. A `:skip` flag becomes the `skip`
  # fence tag, so the browser's per-cell "skip" checkbox round-trips through
  # the same tag the CLI uses.
  defp normalize_cells(cells) do
    cells
    |> Enum.with_index(1)
    |> Enum.map(fn {cell, index} ->
      %{
        index: index,
        code: Map.get(cell, :code, ""),
        skip: Map.get(cell, :skip, false)
      }
    end)
  end

  # Render the cell list back to Markdown so `Cure.Notebook` sees exactly the
  # document a `.cure.md` file would contain.
  defp to_markdown(cells) do
    cells
    |> Enum.map_join("\n", fn cell ->
      tag = if cell.skip, do: " skip", else: ""
      "```cure#{tag}\n#{cell.code}\n```\n"
    end)
  end
end
