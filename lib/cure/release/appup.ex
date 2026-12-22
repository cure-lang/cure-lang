defmodule Cure.Release.Appup do
  @moduledoc """
  Generates valid OTP `.appup` files from a verified `Cure.Release.Diff.AppDiff`.

  Emits both upgrade (`UpFromVsn`) and downgrade (`DownToVsn`) instruction lists
  ordered topologically by module dependencies, selecting the appropriate OTP
  instruction for each module kind:

    * Added modules       -> `{add_module, Mod}` (downgrade: `{delete_module, Mod}`)
    * Removed modules     -> `{delete_module, Mod}` (downgrade: `{add_module, Mod}`)
    * Supervisors         -> `{update, Mod, :supervisor}`
    * Stateful actors/FSMs with state migration or custom `code_change`
                          -> `{update, Mod, {:advanced, Extra}}` (with `DepMods` when applicable)
    * Pure / stateless modules
                          -> `{load_module, Mod}` (with `DepMods` when applicable)
  """

  alias Cure.Release.Diff.{AppDiff, ModuleChange}
  alias Cure.Release.Snapshot.ModuleInfo

  @type instruction :: tuple()
  @type appup_term :: {charlist(), [{charlist(), [instruction()]}], [{charlist(), [instruction()]}]}

  @doc """
  Build the OTP `.appup` Erlang term for an upgraded application.

  Options:
    * `:extra` -- extra term passed to `{update, Mod, {:advanced, extra}}` on
      upgrade (default: `[]`).
  """
  @spec generate(AppDiff.t(), keyword()) :: appup_term()
  def generate(%AppDiff{} = app_diff, opts \\ []) do
    extra = Keyword.get(opts, :extra, [])
    new_vsn = String.to_charlist(app_diff.new_vsn)
    old_vsn = String.to_charlist(app_diff.old_vsn)

    up_instructions = build_up_instructions(app_diff, extra)
    down_instructions = build_down_instructions(app_diff, app_diff.new_vsn)

    {new_vsn, [{old_vsn, up_instructions}], [{old_vsn, down_instructions}]}
  end

  @doc "Format an `.appup` Erlang term as a standard Erlang consulted file."
  @spec format(appup_term()) :: String.t()
  def format(appup_term) do
    :io_lib.format(~c"~p.~n", [appup_term])
    |> IO.iodata_to_binary()
  end

  @doc """
  Generate and write `<app>.appup` into `ebin_dir`.

  Returns `{:ok, appup_path, appup_term}` on success.
  """
  @spec write(AppDiff.t(), Path.t(), keyword()) :: {:ok, Path.t(), appup_term()} | {:error, term()}
  def write(%AppDiff{} = app_diff, ebin_dir, opts \\ []) when is_binary(ebin_dir) do
    term = generate(app_diff, opts)
    path = Path.join(ebin_dir, "#{app_diff.app}.appup")

    with :ok <- File.mkdir_p(ebin_dir),
         :ok <- File.write(path, format(term)),
         :ok <- validate_file(path) do
      {:ok, path, term}
    else
      {:error, reason} ->
        {:error,
         {:upgrade_relup_failed,
          %{message: "Failed to write `.appup` at `#{path}`: #{inspect(reason)}", path: path}}}
    end
  end

  @doc "Validate that an `.appup` file on disk parses cleanly via `:file.consult/1`."
  @spec validate_file(Path.t()) :: :ok | {:error, term()}
  def validate_file(path) when is_binary(path) do
    case :file.consult(String.to_charlist(path)) do
      {:ok, [{vsn, up, down}]} when is_list(vsn) and is_list(up) and is_list(down) ->
        :ok

      {:ok, other} ->
        {:error, {:malformed_appup, other}}

      {:error, reason} ->
        {:error, reason}
    end
  end

  # -- Instruction builders --------------------------------------------------

  defp build_up_instructions(%AppDiff{} = app_diff, extra) do
    added_instrs =
      app_diff.added_modules
      |> Enum.sort_by(& &1.module)
      |> Enum.map(fn %ModuleInfo{module: mod} -> {:add_module, mod} end)

    changed_mods = MapSet.new(Enum.map(app_diff.modified_modules, & &1.module))
    ordered_changes = topo_sort_changes(app_diff.modified_modules, changed_mods)

    modified_instrs =
      Enum.map(ordered_changes, fn %ModuleChange{} = change ->
        dep_mods =
          change.dependencies
          |> Enum.filter(&MapSet.member?(changed_mods, &1))
          |> Enum.reject(&(&1 == change.module))
          |> Enum.uniq()
          |> Enum.sort()

        up_instruction_for(change, extra, dep_mods)
      end)

    removed_instrs =
      app_diff.removed_modules
      |> Enum.sort_by(& &1.module)
      |> Enum.map(fn %ModuleInfo{module: mod} -> {:delete_module, mod} end)

    added_instrs ++ modified_instrs ++ removed_instrs
  end

  defp build_down_instructions(%AppDiff{} = app_diff, new_vsn) do
    # Re-add modules that were removed in the upgrade
    readd_instrs =
      app_diff.removed_modules
      |> Enum.sort_by(& &1.module)
      |> Enum.map(fn %ModuleInfo{module: mod} -> {:add_module, mod} end)

    changed_mods = MapSet.new(Enum.map(app_diff.modified_modules, & &1.module))

    ordered_changes =
      app_diff.modified_modules
      |> topo_sort_changes(changed_mods)
      |> Enum.reverse()

    modified_instrs =
      Enum.map(ordered_changes, fn %ModuleChange{} = change ->
        dep_mods =
          change.dependencies
          |> Enum.filter(&MapSet.member?(changed_mods, &1))
          |> Enum.reject(&(&1 == change.module))
          |> Enum.uniq()
          |> Enum.sort()

        down_instruction_for(change, {:down, String.to_charlist(new_vsn)}, dep_mods)
      end)

    # Delete modules that were added in the upgrade
    delete_instrs =
      app_diff.added_modules
      |> Enum.sort_by(& &1.module)
      |> Enum.map(fn %ModuleInfo{module: mod} -> {:delete_module, mod} end)

    readd_instrs ++ modified_instrs ++ delete_instrs
  end

  defp up_instruction_for(%ModuleChange{kind: :supervisor, module: mod}, _extra, _dep_mods) do
    {:update, mod, :supervisor}
  end

  defp up_instruction_for(%ModuleChange{kind: kind, module: mod} = change, extra, dep_mods)
       when kind in [:actor, :fsm] do
    if change.state_changed? or change.has_custom_code_change? or change.has_migrate? do
      if dep_mods == [] do
        {:update, mod, {:advanced, extra}}
      else
        {:update, mod, {:advanced, extra}, dep_mods}
      end
    else
      load_module_instr(mod, dep_mods)
    end
  end

  defp up_instruction_for(%ModuleChange{module: mod}, _extra, dep_mods) do
    load_module_instr(mod, dep_mods)
  end

  defp down_instruction_for(%ModuleChange{kind: :supervisor, module: mod}, _extra, _dep_mods) do
    {:update, mod, :supervisor}
  end

  defp down_instruction_for(%ModuleChange{kind: kind, module: mod} = change, extra, dep_mods)
       when kind in [:actor, :fsm] do
    if change.state_changed? or change.has_custom_code_change? or change.has_migrate? do
      if dep_mods == [] do
        {:update, mod, {:advanced, extra}}
      else
        {:update, mod, {:advanced, extra}, dep_mods}
      end
    else
      load_module_instr(mod, dep_mods)
    end
  end

  defp down_instruction_for(%ModuleChange{module: mod}, _extra, dep_mods) do
    load_module_instr(mod, dep_mods)
  end

  defp load_module_instr(mod, []), do: {:load_module, mod}
  defp load_module_instr(mod, dep_mods), do: {:load_module, mod, dep_mods}

  # Kahn-style topological sort so dependencies come before dependents;
  # falls back deterministically by module name on cycles.
  defp topo_sort_changes(changes, changed_mods) do
    by_mod = Map.new(changes, &{&1.module, &1})

    deps_map =
      Map.new(changes, fn c ->
        deps =
          c.dependencies
          |> Enum.filter(&MapSet.member?(changed_mods, &1))
          |> Enum.reject(&(&1 == c.module))
          |> MapSet.new()

        {c.module, deps}
      end)

    do_topo_sort(Map.keys(by_mod) |> Enum.sort(), deps_map, [])
    |> Enum.map(&Map.fetch!(by_mod, &1))
  end

  defp do_topo_sort([], _deps_map, acc), do: Enum.reverse(acc)

  defp do_topo_sort(remaining, deps_map, acc) do
    ready =
      Enum.filter(remaining, fn mod ->
        deps = Map.get(deps_map, mod, MapSet.new())
        MapSet.size(deps) == 0
      end)

    chosen =
      case ready do
        [first | _] -> first
        # Cycle fallback: pick lexicographically smallest remaining module
        [] -> hd(remaining)
      end

    next_remaining = List.delete(remaining, chosen)

    next_deps =
      Map.new(deps_map, fn {mod, deps} ->
        {mod, MapSet.delete(deps, chosen)}
      end)

    do_topo_sort(next_remaining, next_deps, [chosen | acc])
  end
end
