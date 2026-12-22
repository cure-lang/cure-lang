defmodule Cure.Release.Upgrade do
  @moduledoc """
  End-to-end typed hot code upgrade orchestrator for Cure releases.

  Coordinates:
    1. Loading the previous release snapshot (`Cure.Release.Snapshot`).
    2. Loading the newly built release snapshot.
    3. Computing the typed semantic diff (`Cure.Release.Diff`).
    4. Verifying all stateful process migrations (`Cure.Release.MigrationVerifier`),
       rejecting unmigrated state changes (`E124`) and SMT-refuted invariant
       violations (`E125`).
    5. Generating OTP `.appup` files (`Cure.Release.Appup`) for every upgraded
       application.
    6. Compiling the OTP `relup` file (`Cure.Release.Relup`) via
       `:systools.make_relup/4`.
    7. Optionally executing a live hot code upgrade against running BEAM
       processes (`apply_appup_live/2`) for runtime upgrades and integration
       verification.
  """

  alias Cure.Release.{Appup, Diff, MigrationVerifier, Relup, Snapshot}

  @type upgrade_result :: %{
          old_vsn: String.t(),
          new_vsn: String.t(),
          diff: Diff.t(),
          verification: MigrationVerifier.verification_report(),
          appups: %{atom() => {Path.t(), Appup.appup_term()}},
          relup_path: Path.t() | nil,
          relup: term(),
          tar_path: Path.t() | nil
        }

  @doc """
  Run the full typed upgrade pipeline between `old_snap` and `new_snap`.

  Options:
    * `:dry_run`    -- when `true`, diff and verify migrations without writing
      `.appup` or `relup` files (default: `false`).
    * `:strict_smt` -- fail closed when an SMT invariant cannot be proven
      (default: `false`).
    * `:smt_timeout` -- Z3 timeout in ms (default: `5_000`).
    * `:extra`      -- extra term passed to `{update, Mod, {:advanced, extra}}`
      (default: `[]`).
    * `:tar`        -- when `true`, also generate a release `.tar.gz` via
      `:systools.make_tar/2` (default: `false`).
    * `:downgrade`  -- include downgrade instructions in `relup` (default: `true`).
  """
  @spec generate(Snapshot.t(), Snapshot.t(), keyword()) ::
          {:ok, upgrade_result()} | {:error, term()}
  def generate(%Snapshot{} = old_snap, %Snapshot{} = new_snap, opts \\ []) do
    dry_run? = Keyword.get(opts, :dry_run, false)
    diff = Diff.diff(old_snap, new_snap, Keyword.take(opts, [:apps]))

    with {:ok, verification} <- MigrationVerifier.verify(diff, opts) do
      if dry_run? do
        {:ok,
         %{
           old_vsn: old_snap.vsn,
           new_vsn: new_snap.vsn,
           diff: diff,
           verification: verification,
           appups: %{},
           relup_path: nil,
           relup: nil,
           tar_path: nil
         }}
      else
        with {:ok, appups} <- write_appups(diff, new_snap, opts),
             {:ok, relup_path, relup_term} <- Relup.generate(old_snap, new_snap, opts),
             {:ok, tar_path} <- maybe_make_tar(new_snap, opts) do
          {:ok,
           %{
             old_vsn: old_snap.vsn,
             new_vsn: new_snap.vsn,
             diff: diff,
             verification: verification,
             appups: appups,
             relup_path: relup_path,
             relup: relup_term,
             tar_path: tar_path
           }}
        end
      end
    else
      {:error, [first_error | _]} -> {:error, first_error}
      {:error, reason} -> {:error, reason}
    end
  end

  @doc """
  Inspect and verify an upgrade between two releases on disk without writing
  `.appup` or `relup` files.
  """
  @spec inspect_upgrade(Path.t(), String.t(), String.t(), keyword()) ::
          {:ok, upgrade_result()} | {:error, term()}
  def inspect_upgrade(release_dir, old_vsn, new_vsn, opts \\ []) do
    with {:ok, old_snap} <- Snapshot.load(release_dir, old_vsn),
         {:ok, new_snap} <- Snapshot.load(release_dir, new_vsn) do
      generate(old_snap, new_snap, Keyword.put(opts, :dry_run, true))
    end
  end

  @doc """
  Execute an OTP `.appup` instruction list live against running processes in the
  current BEAM VM.

  For each instruction:
    * `{:add_module, mod}` / `{:load_module, mod, ...}` -- loads the new `.beam`
      from `new_ebin_dir` via `:code.purge/1` + `:code.load_binary/3`.
    * `{:update, mod, {:advanced, extra}, ...}` -- suspends every running process
      whose current module or `gen_server`/`gen_statem` callback module is `mod`,
      loads the new `.beam`, invokes `:sys.change_code/4` with `old_vsn` and
      `extra`, and resumes each process.
    * `{:update, mod, :supervisor}` -- reloads `mod` and triggers
      `:sys.change_code/4` on any running supervisor processes for `mod`.
    * `{:delete_module, mod}` -- soft-purges and deletes `mod`.

  Options:
    * `:pids` -- explicit list of PIDs (or `%{module() => [pid()]}`) to target
      for `:sys.suspend/change_code/resume`; when omitted, discovers live
      processes automatically via `:erlang.processes/0` + `:proc_lib.initial_call/1`.
    * `:old_vsn` -- old version passed to `:sys.change_code/4` (default: `:undefined`).
  """
  @spec apply_appup_live([Appup.instruction()], Path.t(), keyword()) ::
          :ok | {:error, term()}
  def apply_appup_live(instructions, new_ebin_dir, opts \\ [])
      when is_list(instructions) and is_binary(new_ebin_dir) do
    old_vsn = Keyword.get(opts, :old_vsn, :undefined)
    explicit_pids = Keyword.get(opts, :pids)

    Enum.reduce_while(instructions, :ok, fn instr, :ok ->
      case execute_live_instruction(instr, new_ebin_dir, old_vsn, explicit_pids) do
        :ok -> {:cont, :ok}
        {:error, _} = err -> {:halt, err}
      end
    end)
  end

  @doc "Format a concise human-readable summary of an upgrade result."
  @spec format_summary(upgrade_result()) :: String.t()
  def format_summary(result) do
    lines = [
      "Typed Hot Code Upgrade: #{result.diff.name} #{result.old_vsn} -> #{result.new_vsn}",
      "  Upgraded apps: #{length(result.diff.upgraded_apps)}, Added: #{length(result.diff.added_apps)}, Removed: #{length(result.diff.removed_apps)}"
    ]

    mod_lines =
      Enum.map(result.verification.modules, fn m ->
        label = m.cure_name || Atom.to_string(m.module)
        "  [#{m.status}] #{label} (#{m.old_state || "?"} -> #{m.new_state || "?"})"
      end)

    smt_lines =
      if result.verification.smt_proofs != [] do
        ["  SMT proofs discharged: #{length(result.verification.smt_proofs)}"]
      else
        []
      end

    relup_line =
      if result.relup_path do
        ["  Relup: #{result.relup_path}"]
      else
        []
      end

    Enum.join(lines ++ mod_lines ++ smt_lines ++ relup_line, "\n")
  end

  # -- Helpers ---------------------------------------------------------------

  defp write_appups(%Diff{upgraded_apps: upgraded_apps}, %Snapshot{} = new_snap, opts) do
    Enum.reduce_while(upgraded_apps, {:ok, %{}}, fn app_diff, {:ok, acc} ->
      case Map.fetch(new_snap.apps, app_diff.app) do
        {:ok, app_info} ->
          case Appup.write(app_diff, app_info.ebin_dir, opts) do
            {:ok, path, term} -> {:cont, {:ok, Map.put(acc, app_diff.app, {path, term})}}
            {:error, _} = err -> {:halt, err}
          end

        :error ->
          {:halt,
           {:error,
            {:upgrade_relup_failed, %{message: "Application `#{app_diff.app}` missing in new release snapshot"}}}}
      end
    end)
  end

  defp maybe_make_tar(new_snap, opts) do
    if Keyword.get(opts, :tar, false) do
      Relup.make_tar(new_snap, opts)
    else
      {:ok, nil}
    end
  end

  defp execute_live_instruction({:add_module, mod}, ebin_dir, _old_vsn, _pids),
    do: load_beam_from_ebin(mod, ebin_dir)

  defp execute_live_instruction({:load_module, mod}, ebin_dir, _old_vsn, _pids),
    do: load_beam_from_ebin(mod, ebin_dir)

  defp execute_live_instruction({:load_module, mod, _deps}, ebin_dir, _old_vsn, _pids),
    do: load_beam_from_ebin(mod, ebin_dir)

  defp execute_live_instruction({:delete_module, mod}, _ebin_dir, _old_vsn, _pids) do
    _ = :code.soft_purge(mod)
    _ = :code.delete(mod)
    :ok
  end

  defp execute_live_instruction({:update, mod, :supervisor}, ebin_dir, old_vsn, explicit_pids) do
    execute_live_update(mod, ebin_dir, old_vsn, [], explicit_pids)
  end

  defp execute_live_instruction({:update, mod, {:advanced, extra}}, ebin_dir, old_vsn, explicit_pids) do
    execute_live_update(mod, ebin_dir, old_vsn, extra, explicit_pids)
  end

  defp execute_live_instruction({:update, mod, {:advanced, extra}, _deps}, ebin_dir, old_vsn, explicit_pids) do
    execute_live_update(mod, ebin_dir, old_vsn, extra, explicit_pids)
  end

  defp execute_live_instruction({:update, mod, :soft}, ebin_dir, old_vsn, explicit_pids) do
    execute_live_update(mod, ebin_dir, old_vsn, [], explicit_pids)
  end

  defp execute_live_update(mod, ebin_dir, old_vsn, extra, explicit_pids) do
    pids = target_pids_for(mod, explicit_pids)

    # 1. Suspend all target processes
    Enum.each(pids, &:sys.suspend/1)

    try do
      # 2. Load new module code
      with :ok <- load_beam_from_ebin(mod, ebin_dir) do
        # 3. Invoke code_change/3 (or /4 for gen_statem) via :sys.change_code/4
        Enum.reduce_while(pids, :ok, fn pid, :ok ->
          case :sys.change_code(pid, mod, old_vsn, extra) do
            :ok -> {:cont, :ok}
            {:error, reason} -> {:halt, {:error, {:change_code_failed, mod, pid, reason}}}
          end
        end)
      end
    after
      # 4. Always resume suspended processes
      Enum.each(pids, fn pid ->
        if Process.alive?(pid), do: :sys.resume(pid)
      end)
    end
  end

  defp load_beam_from_ebin(mod, ebin_dir) do
    beam_path = Path.join(ebin_dir, "#{mod}.beam")

    with {:ok, binary} <- File.read(beam_path) do
      _ = :code.soft_purge(mod)

      case :code.load_binary(mod, String.to_charlist(beam_path), binary) do
        {:module, ^mod} -> :ok
        {:error, reason} -> {:error, {:beam_load_failed, mod, reason}}
      end
    else
      {:error, reason} -> {:error, {:beam_read_failed, beam_path, reason}}
    end
  end

  defp target_pids_for(mod, nil) do
    :erlang.processes()
    |> Enum.filter(fn pid ->
      case :proc_lib.initial_call(pid) do
        {^mod, _, _} ->
          true

        _ ->
          case Process.info(pid, :dictionary) do
            {:dictionary, dict} ->
              match?({^mod, _, _}, Keyword.get(dict, :"$initial_call"))

            _ ->
              false
          end
      end
    end)
  end

  defp target_pids_for(mod, pids) when is_map(pids), do: Map.get(pids, mod, [])
  defp target_pids_for(_mod, pids) when is_list(pids), do: pids
end
