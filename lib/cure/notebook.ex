defmodule Cure.Notebook do
  @moduledoc """
  Executable Cure notebooks: `.cure.md` documents whose `cure` fenced
  blocks are evaluated top-to-bottom against a single stateful session.

  ## Document format

  A notebook is ordinary Markdown. Any fence whose info string starts
  with the complete word `cure` is a **cell**; everything else -- prose,
  non-Cure fences, headings, tables -- is inert and passes through
  untouched. This is the same extraction rule `Cure.Doc.Snippets` uses
  for documentation checking, so a `.cure.md` page is both a readable
  document and a runnable program.

  A cell may carry tags in its info string, whitespace- or
  comma-separated after `cure`:

      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure silent
      1 + 1
      ```

  Recognised tags:

    * `silent` -- evaluate the cell but print nothing. Useful for setup
      cells whose value is noise.
    * `skip` -- do not evaluate the cell at all. Useful for cells that
      only illustrate syntax.
    * an `E###` diagnostic code (e.g. `E091`) -- the cell must fail with
      exactly that code. A cell that compiles, or that fails with a
      different code, is reported as an error. This is the same tag
      convention `Cure.Doc.Snippets.expected_diagnostic/1` uses for doc
      fences, so a fence means the same thing in a doc page and in a
      notebook.

  Attribute tokens (`path=demo.cure`) are metadata, not tags, and are
  ignored by the runner.

  ## Evaluation model

  Cells are evaluated **in document order**, top-to-bottom, against one
  `Cure.REPL` session. Declarations (`fn`, `type`, `rec`, `interface`,
  `implementation`, `proof`) accumulate in the session exactly as they do
  interactively, so a later cell can call a function an earlier cell
  defined. Expressions are evaluated and their value printed.

  A cell that fails to compile or raises stops the run: the diagnostic is
  printed and no further cells are evaluated. This is deliberate -- a
  notebook is a program, and a broken cell invalidates everything below
  it. A cell tagged with an `E###` code is the exception: it is *expected*
  to fail, so the run continues past it.

  ## Output

  Output is written to stdout in document order. Each cell is preceded by
  a header naming its index and source line, so a long notebook's output
  stays attributable to the cell that produced it:

      ── cell 1 (line 3) ──
      => 3

      ── cell 2 (line 7) ──
      defined add/2

  ## Example

      Cure.Notebook.run_file("examples/tour.cure.md")

  Returns `{:ok, results}` where each result is a map describing one
  cell's outcome, or `{:error, reason}` when the document itself cannot
  be read or parsed.

  ## Relationship to the REPL

  The runner drives `Cure.REPL`'s own submission pipeline through the
  `__new_state__/1` and `__submit__/2` hooks, so a notebook cell and an
  interactive REPL submission go through *identical* code paths --
  classification, session merging, elaboration, compilation, and
  diagnostic rendering. Nothing about evaluation is reimplemented here.
  """

  alias Cure.Doc.Snippets
  alias Cure.REPL

  @typedoc "One executable cell extracted from a notebook."
  @type cell :: %{
          index: pos_integer(),
          line: pos_integer(),
          code: String.t(),
          info: String.t(),
          tags: MapSet.t(String.t())
        }

  @typedoc "The outcome of evaluating one cell."
  @type result :: %{
          index: pos_integer(),
          line: pos_integer(),
          code: String.t(),
          status: :ok | :skipped | :error,
          output: String.t()
        }

  @doc """
  Extract the executable cells from notebook Markdown, in document order.

  Each cell carries its 1-based index, the 1-based line of its opening
  fence, its source, its raw info string, and its parsed tags.
  """
  @spec cells(String.t(), Path.t()) :: [cell()]
  def cells(markdown, path \\ "nofile.cure.md") when is_binary(markdown) do
    markdown
    |> Snippets.extract(path)
    |> Enum.with_index(1)
    |> Enum.map(fn {snippet, index} ->
      %{
        index: index,
        line: snippet.line,
        code: snippet.code,
        info: snippet.info,
        tags: Snippets.tags(snippet.info)
      }
    end)
  end

  @doc """
  Read and run a notebook file (`.cure.md` or `.livemd`).

  Returns `{:ok, results}` on success, or `{:error, reason}` when the
  file cannot be read.
  """
  @spec run_file(Path.t(), keyword()) :: {:ok, [result()]} | {:error, term()}
  def run_file(path, opts \\ []) when is_binary(path) do
    case File.read(path) do
      {:ok, raw} ->
        markdown =
          if String.ends_with?(path, ".livemd") do
            Cure.Notebook.Livebook.from_livemd(raw)
          else
            raw
          end

        {:ok, run(markdown, Keyword.put(opts, :path, path))}

      {:error, reason} ->
        {:error, reason}
    end
  end

  @doc """
  Run notebook Markdown, returning one result map per cell.

  Options:

    * `:path` -- the notebook's path, used in cell headers and
      diagnostics. Defaults to `"nofile.cure.md"`.
    * `:io` -- an IO device for output. Defaults to `:stdio`.
    * `:color` -- whether to colour output. Defaults to `false`.
    * `:project_dir` -- a Cure project directory to load modules from,
      so cells can call into the project's own code.
    * `:quiet` -- suppress all output. Defaults to `false`.
    * `:only` -- evaluate only these cell indices (a list), skipping the
      rest without running them. Used by `rerun/3` to replay just the
      cells an edit invalidated. Cells not in the list are reported with
      status `:skipped`.
  """
  @spec run(String.t(), keyword()) :: [result()]
  def run(markdown, opts \\ []) when is_binary(markdown) do
    path = Keyword.get(opts, :path, "nofile.cure.md")
    io = Keyword.get(opts, :io, :stdio)
    quiet? = Keyword.get(opts, :quiet, false)
    only = Keyword.get(opts, :only)

    state = new_state(opts)

    markdown
    |> cells(path)
    |> Enum.reduce_while({state, []}, fn cell, {state, acc} ->
      {result, state} = run_cell(cell, state, opts, only)

      unless quiet? or silent_ok?(cell, result) do
        emit(result, io)
      end

      case result.status do
        :error -> {:halt, {state, [result | acc]}}
        _ -> {:cont, {state, [result | acc]}}
      end
    end)
    |> elem(1)
    |> Enum.reverse()
  end

  @doc """
  Re-evaluate only the cells an edit invalidated.

  Given the previous run's results and the notebook's current Markdown,
  this rebuilds the dependency graph, works out which cells the edit
  invalidated, and replays the whole document against a fresh session --
  but **only emits output for the invalidated cells**. Cells that kept
  their previous result are carried over unchanged.

  The replay is still top-to-bottom against one session, because a cell's
  value depends on the session state built by the cells above it. What
  selective re-evaluation saves is the *output* and the *result churn*,
  not the evaluation order: a cell that did not change still has to be
  re-submitted to rebuild the session that the changed cell runs against.

  Returns `{:ok, results}` where `results` is the merged list -- previous
  results for untouched cells, fresh results for invalidated ones.

  Options are those of `run/2`, plus:

    * `:edited` -- the cell index that changed. When given, only the
      cells `Cure.Notebook.Graph.invalidated/2` reports are re-run. When
      omitted, every cell is re-run (equivalent to `run/2`).
  """
  @spec rerun([result()], String.t(), keyword()) :: {:ok, [result()]}
  def rerun(previous, markdown, opts \\ []) when is_list(previous) and is_binary(markdown) do
    path = Keyword.get(opts, :path, "nofile.cure.md")
    edited = Keyword.get(opts, :edited)

    graph = Cure.Notebook.Graph.build(markdown, path: path)

    invalidated =
      case edited do
        nil -> Enum.to_list(1..max(graph.cells, 1))
        index -> Cure.Notebook.Graph.invalidated(graph, index)
      end

    fresh =
      markdown
      |> run(Keyword.put(opts, :only, invalidated))
      |> Map.new(&{&1.index, &1})

    # A cell outside `:only` came back `:skipped` with no output -- it was
    # submitted only to rebuild the session, so its *fresh* result carries no
    # information. Keep the previous result for it instead of letting the
    # empty one overwrite a real output.
    replayed = Map.filter(fresh, fn {_index, result} -> result.status != :skipped end)

    merged =
      previous
      |> Map.new(&{&1.index, &1})
      |> Map.merge(replayed)
      |> Map.values()
      |> Enum.sort_by(& &1.index)

    {:ok, merged}
  end

  @doc """
  Run a notebook using a `.cnb` cache to skip cells that are still fresh.

  Given the cached artifact and the current Markdown, this works out which
  cells are stale (`Cure.Notebook.Cache.stale_cells/3`) and re-runs only
  those, carrying the cached results over for the rest. The result is the
  merged list plus the updated cache, ready to be written back.

  Returns `{:ok, results, cache}`.

  Options are those of `run/2`.
  """
  @spec run_cached(Cure.Notebook.Cache.t(), String.t(), keyword()) ::
          {:ok, [result()], Cure.Notebook.Cache.t()}
  def run_cached(cache, markdown, opts \\ []) when is_map(cache) and is_binary(markdown) do
    path = Keyword.get(opts, :path, "nofile.cure.md")

    stale = Cure.Notebook.Cache.stale_cells(cache, markdown, path: path)

    # A caller may already have narrowed the run (the CLI's `--edited N` sets
    # `:only`). Honour both restrictions: evaluate a cell only when it is both
    # stale *and* requested. Without this, `run_cached` would silently drop the
    # caller's `:only`.
    only =
      case Keyword.get(opts, :only) do
        nil -> stale
        requested -> Enum.filter(stale, &(&1 in requested))
      end

    # Only the cells we actually re-run lose their cached result. A stale cell
    # the caller did not ask for keeps its cached output, so it must not be
    # dropped from the merge. Indices that no longer exist (when the notebook
    # shrank) are pruned so deleted cells cannot linger in the merged results.
    current_indices = markdown |> cells(path) |> Enum.map(& &1.index)

    carried =
      cache
      |> Cure.Notebook.Cache.fresh_results(only)
      |> Map.take(current_indices)

    fresh =
      markdown
      |> run(Keyword.put(opts, :only, only))
      |> Map.new(&{&1.index, &1})

    # A cell outside `:only` came back `:skipped` -- it was submitted only to
    # rebuild the session, so its fresh result carries no information. Keep
    # the cached result for it.
    replayed = Map.filter(fresh, fn {_index, result} -> result.status != :skipped end)

    merged =
      carried
      |> Map.merge(replayed)
      |> Map.values()
      |> Enum.sort_by(& &1.index)

    {:ok, merged, Cure.Notebook.Cache.build(markdown, merged, path: path)}
  end

  # -- Session ----------------------------------------------------------------

  # A notebook session is a REPL session with the caller's colour choice and
  # an in-memory-only history, so running a notebook never touches
  # `~/.cure_history`.
  defp new_state(opts) do
    repl_opts =
      [
        theme: if(Keyword.get(opts, :color, false), do: :dark, else: :mono),
        color: Keyword.get(opts, :color, false),
        error_device: :stdio,
        uses: Keyword.get(opts, :uses, [])
      ]
      |> maybe_put(:project_dir, Keyword.get(opts, :project_dir))
      |> maybe_put(:source_roots, Keyword.get(opts, :source_roots))

    state = REPL.__new_state__(repl_opts)

    # `__new_state__/1` builds history via `History.load(nil)`, which yields an
    # in-memory-only history with `path: nil` -- so a notebook run never reads
    # or writes `~/.cure_history`. The struct must stay a `%History{}` (not
    # `nil`), because `History.append/2` pattern-matches on it during submit.
    state
  end

  defp maybe_put(opts, _key, nil), do: opts
  defp maybe_put(opts, key, value), do: Keyword.put(opts, key, value)

  # -- Cell execution ---------------------------------------------------------

  defp run_cell(%{tags: tags} = cell, state, _opts, only) do
    cond do
      MapSet.member?(tags, "skip") ->
        {%{result_base(cell) | status: :skipped, output: ""}, state}

      # `:only` restricts evaluation to the listed cells. A cell outside the
      # list is still *submitted* -- the session it builds is what the listed
      # cells run against -- but its output is suppressed and its result is
      # reported as skipped, so the caller keeps the previous result for it.
      is_list(only) and cell.index not in only ->
        {skipped_result(cell), evaluate_silently(cell, state)}

      true ->
        evaluate_cell(cell, state)
    end
  end

  defp skipped_result(cell) do
    %{result_base(cell) | status: :skipped, output: ""}
  end

  # Submit a cell for its session side effects only, discarding its output.
  defp evaluate_silently(cell, state) do
    capture_io(fn ->
      send(self(), {:cell_state, REPL.__submit__(state, cell.code)})
    end)

    receive do
      {:cell_state, s} -> s
    after
      0 -> state
    end
  end

  defp result_base(cell) do
    %{index: cell.index, line: cell.line, code: cell.code, status: :ok, output: ""}
  end

  # Capture whatever the submission pipeline writes so the result map can
  # carry it, instead of letting the REPL print straight to the terminal.
  defp evaluate_cell(cell, state) do
    output =
      capture_io(fn ->
        send(self(), {:cell_state, REPL.__submit__(state, cell.code)})
      end)

    new_state =
      receive do
        {:cell_state, s} -> s
      after
        0 -> state
      end

    status = cell_status(cell, new_state)
    output = if status == :ok and MapSet.member?(cell.tags, "silent"), do: "", else: output

    {%{result_base(cell) | status: status, output: output}, new_state}
  end

  defp silent_ok?(%{tags: tags}, %{status: :ok}), do: MapSet.member?(tags, "silent")
  defp silent_ok?(_cell, _result), do: false

  # `Cure.REPL.__submit__/2` records whether the submission succeeded in
  # `:last_status` (`:ok` | `:error`) and, on failure, the diagnostic code in
  # `:last_error_code`. Neither can be inferred from the rest of the state:
  # `:n` advances unconditionally, and a failed definition leaves `:defs`
  # untouched while a failed expression leaves every field alone.
  #
  # A cell tagged with an `E###` code inverts the expectation: it must fail
  # with exactly that code. This mirrors `Cure.Doc.Snippets.expected_diagnostic/1`,
  # so the same fence tag means the same thing in a doc page and in a notebook.
  defp cell_status(cell, %{last_status: :error, last_error_code: code}) do
    case expected_error(cell) do
      nil -> :error
      ^code -> :ok
      _other -> :error
    end
  end

  defp cell_status(cell, %{last_status: :ok}) do
    # A cell that promised to fail but compiled is a failure of the claim.
    if expected_error(cell), do: :error, else: :ok
  end

  defp cell_status(_cell, _state), do: :error

  # The `E###` code a cell declares it must fail with, or `nil`.
  defp expected_error(%{tags: tags}) do
    case tags |> Enum.filter(&Regex.match?(~r/^E\d{3}$/, &1)) |> Enum.sort() do
      [code] -> code
      _ -> nil
    end
  end

  # Redirect the current process's group leader to a StringIO device for the
  # duration of `fun`, so REPL output lands in a string rather than the
  # terminal. Same technique `CureSiteWeb.Eval` uses.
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

  # -- Output -----------------------------------------------------------------

  defp emit(%{status: :skipped}, _io), do: :ok

  defp emit(%{index: index, line: line, output: output}, io) do
    IO.puts(io, "── cell #{index} (line #{line}) ──")

    case String.trim_trailing(output) do
      "" -> :ok
      text -> IO.puts(io, text)
    end

    IO.puts(io, "")
  end

  @doc """
  Render a run as a plain-text report.

  Useful for tests and for callers that want the whole run as one string
  rather than a stream of writes.
  """
  @spec format([result()]) :: String.t()
  def format(results) when is_list(results) do
    results
    |> Enum.map(fn
      %{status: :skipped, index: index} ->
        "── cell #{index} (skipped) ──"

      %{index: index, line: line, output: output} ->
        body =
          case String.trim_trailing(output) do
            "" -> ""
            text -> text <> "\n"
          end

        "── cell #{index} (line #{line}) ──\n" <> body
    end)
    |> Enum.join("\n")
  end

  @doc """
  Return whether every cell in a run succeeded or was skipped.
  """
  @spec success?([result()]) :: boolean()
  def success?(results) when is_list(results) do
    Enum.all?(results, &(&1.status in [:ok, :skipped]))
  end
end
