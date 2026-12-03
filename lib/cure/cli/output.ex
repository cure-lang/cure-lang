defmodule Cure.CLI.Output do
  @moduledoc """
  Mix-free output helpers for the `cure` escript.

  Four subcommands (`verify`, `snap`, `story`, `export-types`) are implemented
  as `Mix.Tasks.Cure.*` modules and are also reachable from the standalone
  `cure` escript, which is built with `escript: [main_module: Cure.CLI]` and
  does **not** bundle the `:mix` application. Those tasks used to print through
  `Mix.shell().info/1` / `Mix.shell().error/1`, so every one of them died with

      ** (UndefinedFunctionError) function Mix.shell/0 is undefined
         (module Mix is not available)

  before printing a single line — the command was unusable from the escript.

  This module is the single place that decides where a message goes:

    * when `Mix` is loaded (a real `mix cure.verify` run) it delegates to
      `Mix.shell/0`, preserving Mix's colouring and `--quiet`/`Shell.Process`
      behaviour;
    * otherwise (the escript) it writes straight to `:stdio`/`:stderr`.

  Both paths are total: `Mix.shell/0` is only called after an explicit
  `Code.ensure_loaded?(Mix)` guard, so the escript never touches an
  unavailable module.
  """

  @doc """
  Print an informational line.

  Goes to `Mix.shell().info/1` under Mix, `:stdio` in the escript.
  """
  @spec info(iodata()) :: :ok
  def info(message) when is_binary(message) or is_list(message) do
    if mix?(), do: Mix.shell().info(message), else: IO.puts(:stdio, message)
  end

  @doc """
  Print an error line.

  Goes to `Mix.shell().error/1` under Mix, `:stderr` in the escript, so a
  redirected `cure verify > out.txt` still surfaces failures on the terminal.
  """
  @spec error(iodata()) :: :ok
  def error(message) when is_binary(message) or is_list(message) do
    if mix?(), do: Mix.shell().error(message), else: IO.puts(:stderr, message)
  end

  @doc """
  Print a diagnostic rendered by `Cure.Diagnostic.Sink` as an error line.

  The sink is built here so every Mix task renders diagnostics through one
  width/colour policy instead of each carrying its own private copy of the
  same three lines.
  """
  @spec diagnostic(Cure.Diagnostic.t()) :: :ok
  def diagnostic(%Cure.Diagnostic{} = diagnostic) do
    rendered =
      Cure.Diagnostic.Sink.new(format: :plain, color: :auto, width: 80)
      |> Cure.Diagnostic.Sink.render(diagnostic)

    error(rendered)
  end

  @doc """
  Report a usage error: render it as an E099 diagnostic, then exit non-zero.

  Never returns. Used by the Mix tasks for the same reason `Cure.CLI` uses its
  private `usage_error/1`: a misused command must stop a `&&` chain and be
  visible to CI, not print and succeed.
  """
  @spec usage_error(String.t()) :: no_return()
  def usage_error(message) when is_binary(message) do
    diagnostic(Cure.Diagnostic.Operational.usage(message))
    exit({:shutdown, 1})
  end

  @doc """
  Whether the `Mix` application is available in this VM.

  `Code.ensure_loaded?/1` is the cheapest correct probe: the escript simply
  never has the module, while a `mix` run always has it loaded already.
  """
  @spec mix?() :: boolean()
  def mix?, do: Code.ensure_loaded?(Mix)
end
