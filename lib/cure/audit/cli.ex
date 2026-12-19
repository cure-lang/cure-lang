defmodule Cure.Audit.CLI do
  @moduledoc """
  `cure audit trust <Module>` — print the unproved assumptions reachable from a
  module. Never wired into `cure build`: a compiler that refuses to build over an
  audit trains people to hate the audit.

  `run/2` is pure: it returns the report text and whether `--strict` should fail.
  The escript clause in `Cure.CLI` is what calls `System.halt/1`.

  ## The trusted layer

  `cure audit trust --check` runs the `Trusted.*` trust contract
  (`Cure.Audit.Trusted`) over the active trusted source tree and fails when any
  module violates T1-T4. This is the CI gate that keeps the second-level library
  honest: the layer that cannot be kernel-checked is the one that most needs a
  mechanical check it cannot talk its way out of.
  """

  alias Cure.Audit.{Format, Ledger, Source, Trusted, TrustSnapshot}

  @spec run(String.t(), keyword()) ::
          {:ok, String.t()} | {:strict_failure, String.t()} | {:error, term()}
  def run(module, opts) do
    with {:ok, path} <- Source.locate(module) do
      report = report_for(module, path)
      text = Format.render(report, opts)

      if Keyword.get(opts, :strict, false) and report.unaudited != [] do
        {:strict_failure, text}
      else
        {:ok, text}
      end
    end
  end

  defp report_for("Trusted." <> _ = module, path) do
    with {:ok, checked} <- Trusted.inspect_source(path),
         {:ok, report} <- TrustSnapshot.enrich(checked.report, checked.annotations) do
      case checked.violations do
        [] -> report
        violations -> %{report | unaudited: [{module, {:trust_contract, violations}}]}
      end
    else
      {:error, _path, reason} -> %Ledger.Report{unaudited: [{module, reason}]}
      {:error, reason} -> %Ledger.Report{unaudited: [{module, reason}]}
    end
  end

  defp report_for(module, path) do
    Ledger.audit_source(File.read!(path), module,
      file: path,
      source_roots: audit_source_roots(module, path)
    )
  end

  defp audit_source_roots("Std." <> _, path), do: [Path.dirname(Path.expand(path))]

  defp audit_source_roots(_module, path) do
    cwd = Path.expand(".")

    project_roots =
      case Application.get_env(:cure, :project_source_dir) do
        dir when is_binary(dir) ->
          [Path.expand(dir)]

        _ ->
          dep_roots =
            case Cure.Project.load(".") do
              {:ok, %Cure.Project{} = project} -> Cure.Project.dependency_source_paths(project)
              _ -> []
            end

          (Enum.reject(Source.project_source_dirs(), &(&1 == cwd)) ++ dep_roots)
          |> Enum.map(&Path.expand/1)
      end

    ([Path.dirname(Path.expand(path))] ++ project_roots)
    |> Enum.uniq()
    |> Enum.filter(&File.dir?/1)
  end

  @doc """
  Run the `Trusted.*` trust contract over the active installation.

  Returns `{:ok, text}` when every module satisfies T1-T4, or
  `{:violations, text}` when one does not. `--check` is the CI entry point; the
  caller turns `{:violations, _}` into a non-zero exit.
  """
  @spec check_trusted() :: {:ok, String.t()} | {:violations, String.t()}
  def check_trusted do
    Source.trusted_dir()
    |> Trusted.check_dir(snapshots: true)
    |> checked_result()
  end

  @spec check_trusted(Path.t()) :: {:ok, String.t()} | {:violations, String.t()}
  def check_trusted(root) do
    root
    |> Trusted.check(snapshots: true)
    |> checked_result()
  end

  defp checked_result(result) do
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
            "  T3 no proof claims:    ok\n" <>
            "  T4 reviewed snapshots: ok"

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
