defmodule Mix.Tasks.Cure.Release do
  @moduledoc """
  Build a BEAM release for a Cure project.

  ## Usage

      mix cure.release
      mix cure.release --include-erts
      mix cure.release --output _build/cure/rel/custom
      mix cure.release --upgrade-from 0.1.0
      mix cure.release --upgrade-from 0.1.0 --dry-run --strict-smt

  ## Options

  - `--include-erts`        -- bundle ERTS with the release (default: false)
  - `--output DIR`          -- override the output directory
  - `--overwrite`           -- wipe the output directory first (default: true)
  - `--upgrade-from VSN`    -- generate typed `.appup`/`relup` from a prior release
  - `--dry-run`             -- verify migrations without writing `.appup`/`relup`
  - `--strict-smt`          -- fail closed if an SMT invariant cannot be proven
  - `--tar`                 -- emit a `.tar.gz` release archive
  - `--with-proof`          -- emit a `.cureproof` release receipt

  The project must define an `app` container (see `docs/APP.md`) and
  ideally a `[release]` table in `Cure.toml`. Minimal projects without
  a `[release]` table work too, with defaults derived from
  `[project]` and `[application]`.
  """

  use Mix.Task

  alias Cure.Diagnostic.Sink

  @shortdoc "Builds a BEAM release for a Cure project"

  @impl Mix.Task
  def run(args) do
    {opts, _rest, _} =
      OptionParser.parse(args,
        switches: [
          include_erts: :boolean,
          output: :string,
          overwrite: :boolean,
          upgrade_from: :string,
          dry_run: :boolean,
          strict_smt: :boolean,
          tar: :boolean,
          with_proof: :boolean
        ]
      )

    Mix.Task.run("app.start", [])

    case Cure.Project.load() do
      {:ok, project} ->
        release_opts = [
          include_erts: Keyword.get(opts, :include_erts, false),
          output_dir: Keyword.get(opts, :output),
          overwrite: Keyword.get(opts, :overwrite, true),
          dry_run: Keyword.get(opts, :dry_run, false),
          strict_smt: Keyword.get(opts, :strict_smt, false),
          tar: Keyword.get(opts, :tar, false),
          emit_proof_receipt: Keyword.get(opts, :with_proof, false)
        ]

        release_opts = Enum.reject(release_opts, fn {_k, v} -> is_nil(v) end)

        case Keyword.get(opts, :upgrade_from) do
          nil ->
            case Cure.Release.build(project, release_opts) do
              {:ok, dir} ->
                Mix.shell().info("Release built: #{dir}")

              {:error, reason} ->
                Mix.shell().error(render_release_error(reason))
                exit({:shutdown, 1})
            end

          from ->
            case Cure.Release.upgrade(project, from, release_opts) do
              {:ok, dir, upgrade_result} ->
                Mix.shell().info("Release built: #{dir}")
                Mix.shell().info(Cure.Release.Upgrade.format_summary(upgrade_result))

              {:error, reason} ->
                Mix.shell().error(render_release_error(reason))
                exit({:shutdown, 1})
            end
        end

      {:error, :no_project_file} ->
        Mix.shell().error(
          render_diagnostic(Cure.Diagnostic.Operational.artifact_error("No Cure.toml found in current directory."))
        )

        exit({:shutdown, 1})

      {:error, reason} ->
        Mix.shell().error(render_diagnostic(Cure.Diagnostic.Operational.command_failure("cure release", reason)))

        exit({:shutdown, 1})
    end
  end

  defp render_release_error({tag, _detail} = reason)
       when tag in [:unmigrated_state, :migration_violates_invariant, :upgrade_relup_failed] do
    render_diagnostic(Cure.Diagnostic.Operational.from_error(reason))
  end

  defp render_release_error(reason) do
    render_diagnostic(Cure.Diagnostic.Operational.command_failure("cure release", reason))
  end

  defp render_diagnostic(diagnostic) do
    Sink.new(format: :plain, color: :auto, width: 80)
    |> Sink.render(diagnostic)
  end
end
