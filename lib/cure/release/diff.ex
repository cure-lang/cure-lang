defmodule Cure.Release.Diff do
  @moduledoc """
  Computes a typed semantic diff between two `Cure.Release.Snapshot` values.

  Produces:
    * Application-level changes (`added_apps`, `removed_apps`, `upgraded_apps`,
      `unchanged_apps`).
    * Per-upgraded-application module-level changes (`added_modules`,
      `removed_modules`, `modified_modules`, `unchanged_modules`).
    * For every modified module, whether its `State` type changed, whether it
      is stateful (`:actor` / `:fsm`), its inter-module dependencies, and any
      public API signature changes.
  """

  alias Cure.Release.Snapshot
  alias Cure.Release.Snapshot.{AppInfo, ModuleInfo}

  defmodule ModuleChange do
    @moduledoc "Semantic diff for a single modified module within an upgraded application."

    defstruct [
      :module,
      :cure_name,
      :kind,
      :old_info,
      :new_info,
      state_changed?: false,
      old_state_type: nil,
      new_state_type: nil,
      old_state_str: nil,
      new_state_str: nil,
      has_custom_code_change?: false,
      has_migrate?: false,
      dependencies: [],
      api_changes: []
    ]

    @type t :: %__MODULE__{
            module: module(),
            cure_name: String.t() | nil,
            kind: ModuleInfo.kind(),
            old_info: ModuleInfo.t(),
            new_info: ModuleInfo.t(),
            state_changed?: boolean(),
            old_state_type: term(),
            new_state_type: term(),
            old_state_str: String.t() | nil,
            new_state_str: String.t() | nil,
            has_custom_code_change?: boolean(),
            has_migrate?: boolean(),
            dependencies: [module()],
            api_changes: [map()]
          }
  end

  defmodule AppDiff do
    @moduledoc "Module-level diff for one upgraded application."

    defstruct [
      :app,
      :old_vsn,
      :new_vsn,
      added_modules: [],
      removed_modules: [],
      modified_modules: [],
      unchanged_modules: []
    ]

    @type t :: %__MODULE__{
            app: atom(),
            old_vsn: String.t(),
            new_vsn: String.t(),
            added_modules: [ModuleInfo.t()],
            removed_modules: [ModuleInfo.t()],
            modified_modules: [ModuleChange.t()],
            unchanged_modules: [module()]
          }
  end

  defstruct [
    :name,
    :old_vsn,
    :new_vsn,
    added_apps: [],
    removed_apps: [],
    upgraded_apps: [],
    unchanged_apps: []
  ]

  @type t :: %__MODULE__{
          name: String.t(),
          old_vsn: String.t(),
          new_vsn: String.t(),
          added_apps: [{atom(), String.t()}],
          removed_apps: [{atom(), String.t()}],
          upgraded_apps: [AppDiff.t()],
          unchanged_apps: [{atom(), String.t()}]
        }

  @doc """
  Compute the semantic diff from `old_snap` to `new_snap`.

  Options:
    * `:apps` -- optional list of app atoms to inspect in detail (defaults to
      all applications whose version changed or whose modules changed).
  """
  @spec diff(Snapshot.t(), Snapshot.t(), keyword()) :: t()
  def diff(%Snapshot{} = old_snap, %Snapshot{} = new_snap, opts \\ []) do
    old_apps = old_snap.apps
    new_apps = new_snap.apps
    filter_apps = Keyword.get(opts, :apps)

    all_app_names =
      (Map.keys(old_apps) ++ Map.keys(new_apps))
      |> Enum.uniq()
      |> Enum.sort()

    {added, removed, upgraded, unchanged} =
      Enum.reduce(all_app_names, {[], [], [], []}, fn app, {add, rem_acc, upg, unch} ->
        case {Map.get(old_apps, app), Map.get(new_apps, app)} do
          {nil, %AppInfo{vsn: new_vsn}} ->
            {[{app, new_vsn} | add], rem_acc, upg, unch}

          {%AppInfo{vsn: old_vsn}, nil} ->
            {add, [{app, old_vsn} | rem_acc], upg, unch}

          {%AppInfo{vsn: vsn} = old_app, %AppInfo{vsn: vsn} = new_app} ->
            if filter_apps != nil and app in filter_apps do
              app_diff = diff_app(old_app, new_app)

              if app_has_changes?(app_diff) do
                {add, rem_acc, [app_diff | upg], unch}
              else
                {add, rem_acc, upg, [{app, vsn} | unch]}
              end
            else
              {add, rem_acc, upg, [{app, vsn} | unch]}
            end

          {%AppInfo{} = old_app, %AppInfo{} = new_app} ->
            if filter_apps == nil or app in filter_apps do
              {add, rem_acc, [diff_app(old_app, new_app) | upg], unch}
            else
              {add, rem_acc, upg, [{app, new_app.vsn} | unch]}
            end
        end
      end)

    %__MODULE__{
      name: new_snap.name,
      old_vsn: old_snap.vsn,
      new_vsn: new_snap.vsn,
      added_apps: Enum.reverse(added),
      removed_apps: Enum.reverse(removed),
      upgraded_apps: Enum.reverse(upgraded),
      unchanged_apps: Enum.reverse(unchanged)
    }
  end

  @doc "Compute the module-level diff between two versions of the same application."
  @spec diff_app(AppInfo.t(), AppInfo.t()) :: AppDiff.t()
  def diff_app(%AppInfo{} = old_app, %AppInfo{} = new_app) do
    old_mods = old_app.modules
    new_mods = new_app.modules

    all_mods =
      (Map.keys(old_mods) ++ Map.keys(new_mods))
      |> Enum.uniq()
      |> Enum.sort()

    {added, removed, modified, unchanged} =
      Enum.reduce(all_mods, {[], [], [], []}, fn mod, {add, rem_acc, mod_acc, unch} ->
        case {Map.get(old_mods, mod), Map.get(new_mods, mod)} do
          {nil, %ModuleInfo{} = new_info} ->
            {[new_info | add], rem_acc, mod_acc, unch}

          {%ModuleInfo{} = old_info, nil} ->
            {add, [old_info | rem_acc], mod_acc, unch}

          {%ModuleInfo{} = old_info, %ModuleInfo{} = new_info} ->
            if module_changed?(old_info, new_info) do
              change = build_module_change(old_info, new_info)
              {add, rem_acc, [change | mod_acc], unch}
            else
              {add, rem_acc, mod_acc, [mod | unch]}
            end
        end
      end)

    %AppDiff{
      app: new_app.app,
      old_vsn: old_app.vsn,
      new_vsn: new_app.vsn,
      added_modules: Enum.reverse(added),
      removed_modules: Enum.reverse(removed),
      modified_modules: Enum.reverse(modified),
      unchanged_modules: Enum.reverse(unchanged)
    }
  end

  @doc "Return `true` when an `AppDiff` has any added, removed, or modified modules."
  @spec app_has_changes?(AppDiff.t()) :: boolean()
  def app_has_changes?(%AppDiff{} = d) do
    d.added_modules != [] or d.removed_modules != [] or d.modified_modules != []
  end

  @doc "Check whether two `State` type terms are semantically equal."
  @spec state_types_equal?(term(), term()) :: boolean()
  def state_types_equal?(t, t), do: true
  def state_types_equal?(nil, nil), do: true
  def state_types_equal?(_, _), do: false

  # -- Helpers ---------------------------------------------------------------

  defp module_changed?(%ModuleInfo{} = old_info, %ModuleInfo{} = new_info) do
    cond do
      not state_types_equal?(old_info.state_type, new_info.state_type) ->
        true

      old_info.interface_hash != nil and new_info.interface_hash != nil and
          old_info.interface_hash != new_info.interface_hash ->
        true

      old_info.beam_md5 != nil and new_info.beam_md5 != nil and
          old_info.beam_md5 != new_info.beam_md5 ->
        true

      old_info.source_hash != nil and new_info.source_hash != nil and
          old_info.source_hash != new_info.source_hash ->
        true

      old_info.code_change != new_info.code_change ->
        true

      old_info.migrate != new_info.migrate ->
        true

      true ->
        false
    end
  end

  defp build_module_change(%ModuleInfo{} = old_info, %ModuleInfo{} = new_info) do
    state_changed? = not state_types_equal?(old_info.state_type, new_info.state_type)

    has_custom_cc? =
      case new_info.code_change do
        %{is_default: false} -> true
        %{body: body} when not is_nil(body) -> not Map.get(new_info.code_change, :is_default, false)
        _ -> false
      end

    %ModuleChange{
      module: new_info.module,
      cure_name: new_info.cure_name || old_info.cure_name,
      kind: new_info.kind,
      old_info: old_info,
      new_info: new_info,
      state_changed?: state_changed?,
      old_state_type: old_info.state_type,
      new_state_type: new_info.state_type,
      old_state_str: old_info.state_type_str || Snapshot.format_type(old_info.state_type),
      new_state_str: new_info.state_type_str || Snapshot.format_type(new_info.state_type),
      has_custom_code_change?: has_custom_cc?,
      has_migrate?: new_info.migrate != nil,
      dependencies: new_info.dependencies,
      api_changes: diff_exported_sigs(old_info.exported_sigs, new_info.exported_sigs)
    }
  end

  defp diff_exported_sigs(old_sigs, new_sigs) when is_map(old_sigs) and is_map(new_sigs) do
    all_keys = (Map.keys(old_sigs) ++ Map.keys(new_sigs)) |> Enum.uniq() |> Enum.sort()

    Enum.flat_map(all_keys, fn name ->
      case {Map.get(old_sigs, name), Map.get(new_sigs, name)} do
        {nil, _new} -> [%{kind: :added, name: name}]
        {_old, nil} -> [%{kind: :removed, name: name}]
        {same, same} -> []
        {old_t, new_t} -> [%{kind: :changed, name: name, old_type: old_t, new_type: new_t}]
      end
    end)
  end

  defp diff_exported_sigs(_, _), do: []
end
