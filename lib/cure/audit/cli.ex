defmodule Cure.Audit.CLI do
  @moduledoc """
  `cure audit trust <Module>` — print the unproved assumptions reachable from a
  module. Never wired into `cure build`: a compiler that refuses to build over an
  audit trains people to hate the audit.

  `run/2` is pure: it returns the report text and whether `--strict` should fail.
  The escript clause in `Cure.CLI` is what calls `System.halt/1`.

  ## The trusted layer

  `cure audit trust --check` runs the `Trusted.*` trust contract
  (`Cure.Audit.Trusted`) over `lib/trusted/` and fails when any module violates
  T1-T3. This is the CI gate that keeps the second-level library honest: the
  layer that cannot be kernel-checked is the one that most needs a mechanical
  check it cannot talk its way out of.
  """

  alias Cure.Audit.{Format, Ledger, Source, Trusted}

  @spec run(String.t(), keyword()) ::
          {:ok, String.t()} | {:strict_failure, String.t()} | {:error, :not_found}
  def run(module, opts) do
    with {:ok, path} <- Source.locate(module) do
      report = Ledger.audit_source(File.read!(path), module)
      text = Format.render(report, opts)

      if Keyword.get(opts, :strict, false) and report.unaudited != [] do
        {:strict_failure, text}
      else
        {:ok, text}
      end
    end
  end

  @doc """
  Run the `Trusted.*` trust contract over `lib/trusted/`.

  Returns `{:ok, text}` when every module satisfies T1-T3, or
  `{:violations, text}` when one does not. `--check` is the CI entry point; the
  caller turns `{:violations, _}` into a non-zero exit.
  """
  @spec check_trusted(Path.t()) :: {:ok, String.t()} | {:violations, String.t()}
  def check_trusted(root \\ File.cwd!()) do
    result = Trusted.check(root)
    text = render_trusted(result)

    if result.violations == [], do: {:ok, text}, else: {:violations, text}
  end

  defp render_trusted(%{modules: modules, violations: violations}) do
    header = "TRUSTED LAYER — #{length(modules)} module(s): #{Enum.join(modules, ", ")}"

    body =
      case violations do
        [] ->
          "  T1 total surface:      ok\n" <>
            "  T2 declared boundary:  ok\n" <>
            "  T3 no proof claims:    ok"

        found ->
          found
          |> Enum.group_by(& &1.module)
          |> Enum.sort_by(fn {module, _} -> module end)
          |> Enum.map_join("\n", fn {module, items} ->
            lines =
              items
              |> Enum.sort_by(& &1.detail)
              |> Enum.map_join("\n", fn v -> "    #{v.rule}  #{v.detail}" end)

            "  FAIL #{module}\n#{lines}"
          end)
      end

    header <> "\n\n" <> body <> "\n"
  end
end
