defmodule Cure.Livebook.Session do
  @moduledoc """
  Stateful Cure evaluation session for Elixir Livebook.

  Each session is a supervised `GenServer` holding a `Cure.REPL` state so
  that definitions (`fn`, `type`, `rec`, `interface`, `implementation`,
  `proof`) accumulate across Livebook cells just like they do in
  `Cure.Notebook` and `Cure.REPL`.

  Sessions are looked up by name (default `:default`) via
  `Cure.Livebook.SessionRegistry` and started lazily under
  `Cure.Livebook.SessionSupervisor`.
  """

  use GenServer, restart: :temporary

  alias Cure.Livebook.Result
  alias Cure.REPL
  alias Cure.REPL.Session, as: ReplSession

  @registry Cure.Livebook.SessionRegistry
  @supervisor Cure.Livebook.SessionSupervisor

  @type session_id :: term()

  # -- Public API --------------------------------------------------------------

  @doc "Start a named Cure Livebook session."
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts \\ []) do
    id = Keyword.get(opts, :id, :default)
    GenServer.start_link(__MODULE__, opts, name: via(id))
  end

  @doc "Return the pid of the session `id`, starting it if needed."
  @spec ensure_started(session_id(), keyword()) :: {:ok, pid()}
  def ensure_started(id \\ :default, opts \\ []) do
    case Registry.lookup(@registry, id) do
      [{pid, _}] ->
        {:ok, pid}

      [] ->
        case DynamicSupervisor.start_child(@supervisor, {__MODULE__, Keyword.put(opts, :id, id)}) do
          {:ok, pid} -> {:ok, pid}
          {:error, {:already_started, pid}} -> {:ok, pid}
        end
    end
  end

  @doc """
  Evaluate Cure source code against the given session.

  Options:

    * `:tags` -- list or `MapSet` of cell tags (`"silent"`, `"skip"`, `"E###"`).
    * `:timeout` -- GenServer call timeout in ms (default `:infinity`).
  """
  @spec eval(session_id() | pid(), String.t(), keyword()) :: Result.t()
  def eval(session \\ :default, code, opts \\ []) when is_binary(code) do
    pid = resolve_pid(session, opts)
    timeout = Keyword.get(opts, :timeout, :infinity)
    GenServer.call(pid, {:eval, code, opts}, timeout)
  end

  @doc "Reset the session back to a clean state."
  @spec reset(session_id() | pid(), keyword()) :: :ok
  def reset(session \\ :default, opts \\ []) do
    pid = resolve_pid(session, opts)
    GenServer.call(pid, {:reset, opts})
  end

  @doc "Return the labels of all definitions currently installed in the session."
  @spec defs(session_id() | pid()) :: [String.t()]
  def defs(session \\ :default) do
    pid = resolve_pid(session, [])
    GenServer.call(pid, :defs)
  end

  # -- GenServer ---------------------------------------------------------------

  @impl true
  def init(opts) do
    {:ok, %{repl: new_repl_state(opts), opts: opts}}
  end

  @impl true
  def handle_call({:eval, code, opts}, _from, state) do
    tags = normalize_tags(Keyword.get(opts, :tags, []))

    if MapSet.member?(tags, "skip") do
      result = %Result{
        status: :skipped,
        kind: :skipped,
        value: nil,
        output: "",
        code: code,
        tags: tags
      }

      {:reply, result, state}
    else
      {result, new_repl} = do_eval(code, tags, state.repl)
      {:reply, result, %{state | repl: new_repl}}
    end
  end

  def handle_call({:reset, opts}, _from, state) do
    merged = Keyword.merge(state.opts, opts)
    {:reply, :ok, %{state | repl: new_repl_state(merged), opts: merged}}
  end

  def handle_call(:defs, _from, state) do
    labels = Enum.map(state.repl.defs, & &1.label)
    {:reply, labels, state}
  end

  # -- Internals ---------------------------------------------------------------

  defp via(id), do: {:via, Registry, {@registry, id}}

  defp resolve_pid(pid, _opts) when is_pid(pid), do: pid

  defp resolve_pid(id, opts) do
    {:ok, pid} = ensure_started(id, opts)
    pid
  end

  defp new_repl_state(opts) do
    color = Keyword.get(opts, :color, false)

    repl_opts =
      [
        theme: if(color, do: :dark, else: :mono),
        color: color,
        error_device: :stdio,
        uses: Keyword.get(opts, :uses, [])
      ]
      |> maybe_put(:project_dir, Keyword.get(opts, :project_dir))
      |> maybe_put(:source_roots, Keyword.get(opts, :source_roots))

    REPL.__new_state__(repl_opts)
  end

  defp maybe_put(opts, _key, nil), do: opts
  defp maybe_put(opts, key, value), do: Keyword.put(opts, key, value)

  defp do_eval(code, tags, repl_state) do
    kind =
      case ReplSession.classify(code) do
        {:definitions, _} -> :definitions
        :expression -> :expression
      end

    start = System.monotonic_time(:microsecond)

    output =
      capture_io(fn ->
        send(self(), {:livebook_repl_state, REPL.__submit__(repl_state, code)})
      end)

    duration_us = System.monotonic_time(:microsecond) - start

    new_repl =
      receive do
        {:livebook_repl_state, s} -> s
      after
        0 -> repl_state
      end

    status = cell_status(tags, new_repl)
    output = if status == :ok and MapSet.member?(tags, "silent"), do: "", else: output

    result = %Result{
      status: status,
      kind: kind,
      value: if(status == :ok and kind == :expression, do: new_repl.last_value, else: nil),
      output: output,
      code: code,
      error_code: new_repl.last_error_code,
      duration_us: duration_us,
      tags: tags
    }

    {result, new_repl}
  end

  defp cell_status(tags, %{last_status: :error, last_error_code: code}) do
    case expected_error(tags) do
      nil -> :error
      ^code -> :ok
      _other -> :error
    end
  end

  defp cell_status(tags, %{last_status: :ok}) do
    if expected_error(tags), do: :error, else: :ok
  end

  defp cell_status(_tags, _state), do: :error

  defp expected_error(tags) do
    case tags |> Enum.filter(&Regex.match?(~r/^E\d{3}$/, &1)) |> Enum.sort() do
      [code] -> code
      _ -> nil
    end
  end

  defp normalize_tags(%MapSet{} = tags), do: tags

  defp normalize_tags(tags) when is_list(tags) do
    tags
    |> Enum.map(&to_string/1)
    |> Enum.map(&String.trim/1)
    |> Enum.reject(&(&1 == ""))
    |> MapSet.new()
  end

  defp normalize_tags(_), do: MapSet.new()

  defp capture_io(fun) when is_function(fun, 0) do
    {:ok, string_io} = StringIO.open("")
    original = Process.group_leader()
    true = Process.group_leader(self(), string_io)

    try do
      fun.()
    after
      Process.group_leader(self(), original)
    end

    {:ok, {_input, output}} = StringIO.close(string_io)
    output
  end
end
