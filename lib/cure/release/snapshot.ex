defmodule Cure.Release.Snapshot do
  @moduledoc """
  Introspects a built Cure BEAM release on disk into a typed snapshot.

  A release built by `Cure.Release.build/2` has the standard OTP layout:

      <release_dir>/
        releases/<vsn>/<name>.rel
        lib/<app>-<app_vsn>/ebin/
          <app>.app
          *.beam
          *.cureinterface
          .cure_upgrade_meta        # optional, written by Cure.Release

  `Cure.Release.Snapshot.load/2` reads the `.rel` file, each included
  application's `.app` file, BEAM chunks (`:exports`, `:attributes`, `:md5`),
  `.cureinterface` files, and optional `.cure_upgrade_meta` files to produce a
  structured semantic summary of every application and module — including
  behaviour classification (`:actor`, `:fsm`, `:supervisor`, `:application`,
  `:module`), canonical `State` types, refinement predicates, `code_change` /
  `migrate` signatures and bodies, and inter-module dependencies.
  """

  alias Cure.Compiler.ModulePipeline.Interface

  @upgrade_meta_file ".cure_upgrade_meta"
  @upgrade_meta_schema 1

  defmodule ModuleInfo do
    @moduledoc "Typed semantic snapshot of a single BEAM/Cure module in a release."

    defstruct [
      :module,
      :cure_name,
      :kind,
      :beam_path,
      :beam_md5,
      :interface_hash,
      :source_hash,
      :source_path,
      exports: [],
      behaviours: [],
      dependencies: [],
      state_type: nil,
      state_type_str: nil,
      state_refinements: [],
      code_change: nil,
      migrate: nil,
      exported_sigs: %{}
    ]

    @type kind :: :actor | :fsm | :supervisor | :application | :module
    @type t :: %__MODULE__{
            module: module(),
            cure_name: String.t() | nil,
            kind: kind(),
            beam_path: String.t() | nil,
            beam_md5: binary() | nil,
            interface_hash: binary() | nil,
            source_hash: binary() | nil,
            source_path: String.t() | nil,
            exports: [{atom(), non_neg_integer()}],
            behaviours: [atom()],
            dependencies: [module()],
            state_type: term(),
            state_type_str: String.t() | nil,
            state_refinements: [map()],
            code_change: map() | nil,
            migrate: map() | nil,
            exported_sigs: %{atom() => term()}
          }
  end

  defmodule AppInfo do
    @moduledoc "Snapshot of a single OTP application inside a release."

    defstruct [
      :app,
      :vsn,
      :ebin_dir,
      :app_file,
      applications: [],
      mod: nil,
      registered: [],
      modules: %{}
    ]

    @type t :: %__MODULE__{
            app: atom(),
            vsn: String.t(),
            ebin_dir: String.t(),
            app_file: String.t() | nil,
            applications: [atom()],
            mod: term(),
            registered: [atom()],
            modules: %{module() => ModuleInfo.t()}
          }
  end

  defstruct [
    :release_dir,
    :name,
    :vsn,
    :erts_vsn,
    :rel_path,
    apps: %{}
  ]

  @type t :: %__MODULE__{
          release_dir: String.t(),
          name: String.t(),
          vsn: String.t(),
          erts_vsn: String.t(),
          rel_path: String.t(),
          apps: %{atom() => AppInfo.t()}
        }

  @doc "Filename used to persist optional lifted-module upgrade metadata inside an app's ebin."
  @spec upgrade_meta_filename() :: String.t()
  def upgrade_meta_filename, do: @upgrade_meta_file

  @doc """
  Write optional upgrade metadata (for lifted `actor`/`fsm`/`sup`/`app` modules
  and function bodies) into an application's `ebin` directory.
  """
  @spec write_upgrade_meta(Path.t(), %{module() => map()}) :: :ok | {:error, term()}
  def write_upgrade_meta(ebin_dir, module_meta) when is_binary(ebin_dir) and is_map(module_meta) do
    payload = %{schema: @upgrade_meta_schema, modules: module_meta}
    bytes = :erlang.term_to_binary(payload, [:deterministic, compressed: 6])
    File.write(Path.join(ebin_dir, @upgrade_meta_file), bytes)
  end

  @doc "Read optional upgrade metadata from an application's `ebin` directory."
  @spec read_upgrade_meta(Path.t()) :: %{module() => map()}
  def read_upgrade_meta(ebin_dir) when is_binary(ebin_dir) do
    path = Path.join(ebin_dir, @upgrade_meta_file)

    with {:ok, bytes} <- File.read(path),
         %{schema: @upgrade_meta_schema, modules: modules} when is_map(modules) <-
           safe_binary_to_term(bytes) do
      modules
    else
      _ -> %{}
    end
  end

  @doc """
  Load a release snapshot from `release_dir` and version `vsn` (or locate the
  `.rel` file automatically when `vsn` is a direct `.rel` path or a release
  directory containing a single version).
  """
  @spec load(Path.t(), String.t() | nil) :: {:ok, t()} | {:error, term()}
  def load(release_dir, vsn \\ nil)

  def load(path, nil) when is_binary(path) do
    cond do
      String.ends_with?(path, ".rel") and File.regular?(path) ->
        load_from_rel(path)

      File.dir?(path) ->
        case find_single_rel(path) do
          {:ok, rel_path} -> load_from_rel(rel_path)
          {:error, _} = err -> err
        end

      true ->
        {:error, {:upgrade_relup_failed, %{message: "Release path `#{path}` does not exist"}}}
    end
  end

  def load(release_dir, vsn) when is_binary(release_dir) and is_binary(vsn) do
    cond do
      String.ends_with?(vsn, ".rel") and File.regular?(vsn) ->
        load_from_rel(vsn)

      File.dir?(vsn) and File.dir?(Path.join(vsn, "releases")) ->
        load(vsn, nil)

      true ->
        vsn_dir = Path.join([release_dir, "releases", vsn])

        case Path.wildcard(Path.join(vsn_dir, "*.rel")) do
          [rel_path | _] ->
            load_from_rel(rel_path)

          [] ->
            {:error,
             {:upgrade_relup_failed,
              %{
                message: "Previous release version `#{vsn}` not found under `#{vsn_dir}`",
                release_dir: release_dir,
                vsn: vsn
              }}}
        end
    end
  end

  @doc "Load a release snapshot directly from a `.rel` file path."
  @spec load_from_rel(Path.t()) :: {:ok, t()} | {:error, term()}
  def load_from_rel(rel_path) when is_binary(rel_path) do
    rel_path = Path.expand(rel_path)
    release_dir = rel_path |> Path.dirname() |> Path.dirname() |> Path.dirname()

    case :file.consult(String.to_charlist(rel_path)) do
      {:ok, [{:release, {name_cl, vsn_cl}, {:erts, erts_cl}, rel_apps}]} ->
        name = to_str(name_cl)
        vsn = to_str(vsn_cl)
        erts_vsn = to_str(erts_cl)

        apps =
          rel_apps
          |> Enum.reduce(%{}, fn entry, acc ->
            {app_atom, app_vsn} = parse_rel_app_entry(entry)
            app_info = load_app(release_dir, app_atom, app_vsn)
            Map.put(acc, app_atom, app_info)
          end)

        {:ok,
         %__MODULE__{
           release_dir: release_dir,
           name: name,
           vsn: vsn,
           erts_vsn: erts_vsn,
           rel_path: rel_path,
           apps: apps
         }}

      {:ok, other} ->
        {:error,
         {:upgrade_relup_failed,
          %{message: "Malformed `.rel` file `#{rel_path}`: #{inspect(other)}", rel_path: rel_path}}}

      {:error, reason} ->
        {:error,
         {:upgrade_relup_failed,
          %{message: "Cannot read `.rel` file `#{rel_path}`: #{inspect(reason)}", rel_path: rel_path}}}
    end
  end

  # -- Application loading ---------------------------------------------------

  defp load_app(release_dir, app_atom, app_vsn) do
    ebin_dir = Path.join([release_dir, "lib", "#{app_atom}-#{app_vsn}", "ebin"])
    app_file = Path.join(ebin_dir, "#{app_atom}.app")

    app_props =
      case :file.consult(String.to_charlist(app_file)) do
        {:ok, [{:application, ^app_atom, props}]} -> props
        _ -> []
      end

    interfaces = load_interfaces(ebin_dir)
    upgrade_meta = read_upgrade_meta(ebin_dir)

    beam_modules =
      ebin_dir
      |> Path.join("*.beam")
      |> Path.wildcard()
      |> Enum.reduce(%{}, fn beam_path, acc ->
        case inspect_beam(beam_path, interfaces, upgrade_meta) do
          {:ok, mod_info} -> Map.put(acc, mod_info.module, mod_info)
          :error -> acc
        end
      end)

    # Also include any modules present in upgrade_meta that may not have a
    # separate .beam (e.g., synthetic test fixtures or lifted-only metadata).
    modules =
      Enum.reduce(upgrade_meta, beam_modules, fn {mod_atom, meta}, acc ->
        if Map.has_key?(acc, mod_atom) do
          acc
        else
          Map.put(acc, mod_atom, module_info_from_meta(mod_atom, meta))
        end
      end)

    %AppInfo{
      app: app_atom,
      vsn: app_vsn,
      ebin_dir: ebin_dir,
      app_file: if(File.regular?(app_file), do: app_file, else: nil),
      applications: Keyword.get(app_props, :applications, []),
      mod: Keyword.get(app_props, :mod),
      registered: Keyword.get(app_props, :registered, []),
      modules: modules
    }
  end

  defp load_interfaces(ebin_dir) do
    ebin_dir
    |> Path.join("*.cureinterface")
    |> Path.wildcard()
    |> Enum.reduce(%{}, fn path, acc ->
      case Interface.read(path) do
        {:ok, iface} ->
          mod_atom = String.to_atom("Cure." <> iface.module_name)
          acc |> Map.put(mod_atom, iface) |> Map.put(iface.module_name, iface)

        {:error, _} ->
          acc
      end
    end)
  end

  defp inspect_beam(beam_path, interfaces, upgrade_meta) do
    beam_cl = String.to_charlist(beam_path)

    case :beam_lib.chunks(beam_cl, [:exports, :attributes]) do
      {:ok, {mod_atom, chunks}} ->
        exports = Keyword.get(chunks, :exports, [])
        attrs = Keyword.get(chunks, :attributes, [])

        md5 =
          case :beam_lib.md5(beam_cl) do
            {:ok, {^mod_atom, digest}} -> digest
            _ -> :crypto.hash(:md5, File.read!(beam_path))
          end

        behaviours =
          (Keyword.get_values(attrs, :behaviour) ++ Keyword.get_values(attrs, :behavior))
          |> List.flatten()
          |> Enum.uniq()

        provenance =
          case Keyword.get(attrs, :cure_artifact) do
            [map | _] when is_map(map) -> map
            map when is_map(map) -> map
            _ -> nil
          end

        cure_name = provenance && Map.get(provenance, :module)
        iface = Map.get(interfaces, mod_atom) || (cure_name && Map.get(interfaces, cure_name))
        meta = Map.get(upgrade_meta, mod_atom, %{})

        iface_info = extract_interface_info(iface, cure_name)

        kind =
          Map.get(meta, :kind) ||
            classify_module(behaviours, exports, iface_info)

        state_type = Map.get(meta, :state_type, iface_info.state_type)
        state_type_str = Map.get(meta, :state_type_str) || format_type(state_type)

        state_refinements =
          Map.get(meta, :state_refinements) || extract_refinements(state_type)

        code_change =
          merge_handler_meta(iface_info.code_change, Map.get(meta, :code_change), exports)

        migrate =
          merge_handler_meta(iface_info.migrate, Map.get(meta, :migrate), exports)

        dependencies =
          (Map.get(meta, :dependencies, []) ++ iface_info.dependencies)
          |> Enum.uniq()
          |> Enum.reject(&(&1 == mod_atom))

        {:ok,
         %ModuleInfo{
           module: mod_atom,
           cure_name: cure_name || (iface && iface.module_name),
           kind: kind,
           beam_path: beam_path,
           beam_md5: md5,
           interface_hash: (iface && iface.interface_hash) || (provenance && Map.get(provenance, :interface_hash)),
           source_hash: (iface && iface.source_hash) || (provenance && Map.get(provenance, :source_hash)),
           source_path: (iface && iface.source_path) || (provenance && Map.get(provenance, :source_path)),
           exports: exports,
           behaviours: behaviours,
           dependencies: dependencies,
           state_type: state_type,
           state_type_str: state_type_str,
           state_refinements: state_refinements,
           code_change: code_change,
           migrate: migrate,
           exported_sigs: iface_info.exported_sigs
         }}

      _ ->
        :error
    end
  end

  defp module_info_from_meta(mod_atom, meta) do
    state_type = Map.get(meta, :state_type)

    %ModuleInfo{
      module: mod_atom,
      cure_name: Map.get(meta, :cure_name),
      kind: Map.get(meta, :kind, :module),
      beam_path: Map.get(meta, :beam_path),
      beam_md5: Map.get(meta, :beam_md5),
      interface_hash: Map.get(meta, :interface_hash),
      source_hash: Map.get(meta, :source_hash),
      source_path: Map.get(meta, :source_path),
      exports: Map.get(meta, :exports, []),
      behaviours: Map.get(meta, :behaviours, []),
      dependencies: Map.get(meta, :dependencies, []),
      state_type: state_type,
      state_type_str: Map.get(meta, :state_type_str) || format_type(state_type),
      state_refinements: Map.get(meta, :state_refinements) || extract_refinements(state_type),
      code_change: Map.get(meta, :code_change),
      migrate: Map.get(meta, :migrate),
      exported_sigs: Map.get(meta, :exported_sigs, %{})
    }
  end

  # -- Interface extraction --------------------------------------------------

  defp extract_interface_info(nil, _cure_name) do
    %{
      state_type: nil,
      code_change: nil,
      migrate: nil,
      dependencies: [],
      exported_sigs: %{},
      has_state_def?: false
    }
  end

  defp extract_interface_info(iface, cure_name) do
    mod_name = cure_name || iface.module_name
    defs = Map.get(iface.canonical_declarations, :defs, %{})

    state_def = find_def(defs, mod_name, "State")
    state_type = state_def && Map.get(state_def, :body)

    code_change_def = find_def(defs, mod_name, "code_change")
    migrate_def = find_def(defs, mod_name, "migrate")

    dependencies =
      iface.direct_edges
      |> Enum.map(&Map.get(&1, :target))
      |> Enum.reject(&is_nil/1)
      |> Enum.map(fn target ->
        target_str = to_string(target)

        if String.starts_with?(target_str, "Cure.") do
          String.to_atom(target_str)
        else
          String.to_atom("Cure." <> target_str)
        end
      end)
      |> Enum.uniq()

    exported_sigs =
      defs
      |> Enum.reduce(%{}, fn {name, def_map}, acc ->
        short = short_def_name(name)
        Map.put(acc, short, Map.get(def_map, :type))
      end)

    %{
      state_type: state_type,
      code_change: extract_code_change_from_def(code_change_def),
      migrate: extract_migrate_from_def(migrate_def),
      dependencies: dependencies,
      exported_sigs: exported_sigs,
      has_state_def?: state_def != nil
    }
  end

  defp find_def(defs, mod_name, short_name) when is_map(defs) do
    qualified = String.to_atom("#{mod_name}##{short_name}")
    bare = String.to_atom(short_name)

    Map.get(defs, qualified) ||
      Map.get(defs, bare) ||
      Enum.find_value(defs, fn {k, v} ->
        if short_def_name(k) == bare, do: v, else: nil
      end)
  end

  defp short_def_name(atom) when is_atom(atom) do
    case String.split(Atom.to_string(atom), "#", parts: 2) do
      [_mod, name] -> String.to_atom(name)
      [name] -> String.to_atom(name)
    end
  end

  defp extract_code_change_from_def(nil), do: nil

  defp extract_code_change_from_def(def_map) when is_map(def_map) do
    {param_types, return_type} = peel_pi_types(Map.get(def_map, :type))
    body = Map.get(def_map, :body)

    %{
      arity: length(param_types),
      param_types: param_types,
      return_type: return_type,
      state_param_type: Enum.at(param_types, 1),
      body: opaque_to_nil(body),
      is_default: default_code_change_body?(body)
    }
  end

  defp extract_migrate_from_def(nil), do: nil

  defp extract_migrate_from_def(def_map) when is_map(def_map) do
    {param_types, return_type} = peel_pi_types(Map.get(def_map, :type))
    body = Map.get(def_map, :body)

    %{
      arity: length(param_types),
      param_types: param_types,
      old_state_type: Enum.at(param_types, 0),
      new_state_type: return_type,
      body: opaque_to_nil(body)
    }
  end

  defp opaque_to_nil({:hole, "__interface_opaque__"}), do: nil
  defp opaque_to_nil(other), do: other

  defp merge_handler_meta(nil, nil, _exports), do: nil
  defp merge_handler_meta(from_iface, nil, _exports), do: from_iface
  defp merge_handler_meta(nil, from_meta, _exports), do: from_meta

  defp merge_handler_meta(from_iface, from_meta, _exports)
       when is_map(from_iface) and is_map(from_meta) do
    Map.merge(from_iface, from_meta, fn _k, v1, v2 -> if is_nil(v2), do: v1, else: v2 end)
  end

  # -- Classification --------------------------------------------------------

  defp classify_module(behaviours, exports, iface_info) do
    cond do
      :supervisor in behaviours ->
        :supervisor

      :gen_statem in behaviours ->
        :fsm

      :gen_server in behaviours ->
        :actor

      :application in behaviours ->
        :application

      {:callback_mode, 0} in exports and {:init, 1} in exports ->
        :fsm

      {:init, 1} in exports and ({:handle_cast, 2} in exports or {:handle_call, 3} in exports) ->
        :actor

      {:start, 2} in exports and {:stop, 1} in exports ->
        :application

      iface_info.has_state_def? and (iface_info.code_change != nil or iface_info.migrate != nil) ->
        :actor

      true ->
        :module
    end
  end

  # -- Refinement extraction -------------------------------------------------

  @doc """
  Extract refinement predicates from a Core type term.

  Recognizes Cure's canonical refinement representation:
  `{:data, :"Std.Sigma#Sigma", [_, _, base_type, {:lam, _, _, {:data, :"Std.Proof.IntMath#IsTrue", [], [pred]}}], []}`
  as well as nested tuple/record fields carrying refinements.
  """
  @spec extract_refinements(term()) :: [map()]
  def extract_refinements(nil), do: []

  def extract_refinements(
        {:data, :"Std.Sigma#Sigma",
         [_lvl1, _lvl2, base_type, {:lam, _q, _dom, {:data, is_true, [], [predicate]}}], []}
      )
      when is_true in [:"Std.Proof.IntMath#IsTrue", :"Std.Proof.Math#IsTrue", :IsTrue] do
    [
      %{
        path: :self,
        base_type: base_type,
        predicate: predicate,
        description: format_predicate(predicate)
      }
    ]
  end

  def extract_refinements({:tuple_type, elems}) when is_list(elems) do
    elems
    |> Enum.with_index(1)
    |> Enum.flat_map(fn {elem_type, idx} ->
      elem_type
      |> extract_refinements()
      |> Enum.map(fn ref -> %{ref | path: {:tuple_elem, idx}} end)
    end)
  end

  def extract_refinements({:record_type, fields}) when is_list(fields) do
    Enum.flat_map(fields, fn {field_name, field_type} ->
      field_type
      |> extract_refinements()
      |> Enum.map(fn ref -> %{ref | path: {:field, field_name}} end)
    end)
  end

  def extract_refinements(_), do: []

  @doc "Unwrap a `{:pi, ...}` chain into `{param_types, return_type}`."
  @spec peel_pi_types(term()) :: {[term()], term()}
  def peel_pi_types(type), do: do_peel_pi(type, [])

  defp do_peel_pi({:pi, _q, dom, cod}, acc), do: do_peel_pi(cod, [dom | acc])
  defp do_peel_pi({:pi, _q, _plicity, dom, cod}, acc), do: do_peel_pi(cod, [dom | acc])
  defp do_peel_pi(other, acc), do: {Enum.reverse(acc), other}

  @doc "Format a Core type term into a readable string for diagnostics and reports."
  @spec format_type(term()) :: String.t() | nil
  def format_type(nil), do: nil
  def format_type(str) when is_binary(str), do: str
  def format_type({:data, :"Std.Int#Int", [], []}), do: "Int"
  def format_type({:data, :"Std.Bool#Bool", [], []}), do: "Bool"
  def format_type({:data, :"Std.String#String", [], []}), do: "String"
  def format_type({:data, :"Std.Nat#Nat", [], []}), do: "Nat"
  def format_type({:data, :"Std.Unit#Unit", [], []}), do: "Unit"
  def format_type({:int_type}), do: "Int"
  def format_type({:atom_type}), do: "Atom"
  def format_type({:float_type}), do: "Float"
  def format_type({:binary_type}), do: "Binary"

  def format_type(
        {:data, :"Std.Sigma#Sigma",
         [_l1, _l2, base, {:lam, _q, _dom, {:data, is_true, [], [pred]}}], []}
      )
      when is_true in [:"Std.Proof.IntMath#IsTrue", :"Std.Proof.Math#IsTrue", :IsTrue] do
    "{x: #{format_type(base)} | #{format_predicate(pred)}}"
  end

  def format_type({:data, name, args, indices}) do
    short = short_def_name(name) |> Atom.to_string()
    all_args = (args ++ indices) |> Enum.reject(&match?({:level_value, _}, &1))

    if all_args == [] do
      short
    else
      "#{short}(#{Enum.map_join(all_args, ", ", &format_type/1)})"
    end
  end

  def format_type({:tuple_type, elems}) when is_list(elems) do
    "Tuple(#{Enum.map_join(elems, ", ", &format_type/1)})"
  end

  def format_type({:record_type, fields}) when is_list(fields) do
    inner = Enum.map_join(fields, ", ", fn {k, t} -> "#{k}: #{format_type(t)}" end)
    "{#{inner}}"
  end

  def format_type(other), do: inspect(other)

  @doc "Format a Core predicate term into a readable string."
  @spec format_predicate(term()) :: String.t()
  def format_predicate({:app, {:app, {:global, op}, lhs}, rhs}) do
    sym =
      case op do
        :"Std.Builtin#int_ge" -> ">="
        :"Std.Builtin#int_gt" -> ">"
        :"Std.Builtin#int_le" -> "<="
        :"Std.Builtin#int_lt" -> "<"
        :"Std.Builtin#int_eq" -> "=="
        :"Std.Builtin#int_ne" -> "!="
        :"Std.Builtin#int_add" -> "+"
        :"Std.Builtin#int_sub" -> "-"
        :"Std.Builtin#int_mul" -> "*"
        :"Std.Bool#and" -> "and"
        :"Std.Bool#or" -> "or"
        other -> Atom.to_string(other)
      end

    "#{format_predicate(lhs)} #{sym} #{format_predicate(rhs)}"
  end

  def format_predicate({:app, {:global, :"Std.Bool#not"}, arg}), do: "not (#{format_predicate(arg)})"
  def format_predicate({:var, 0}), do: "x"
  def format_predicate({:var, n}), do: "v#{n}"
  def format_predicate({:int_lit, n}), do: Integer.to_string(n)
  def format_predicate({:ctor, :"Std.Bool#True", _, _}), do: "true"
  def format_predicate({:ctor, :"Std.Bool#False", _, _}), do: "false"
  def format_predicate(other), do: inspect(other)

  # Detect the default identity code_change body `%[:ok, state]` generated by Std.Actor.
  defp default_code_change_body?({:lam, _, _, {:lam, _, _, {:lam, _, _, body}}}),
    do: default_code_change_body?(body)

  defp default_code_change_body?({:tuple, [{:atom_lit, :ok}, {:var, 1}]}), do: true
  defp default_code_change_body?({:tuple, [{:lit, :ok}, {:var, 1}]}), do: true
  defp default_code_change_body?(:default_identity), do: true
  defp default_code_change_body?(_), do: false

  # -- Helpers ---------------------------------------------------------------

  defp find_single_rel(release_dir) do
    rels = Path.wildcard(Path.join([release_dir, "releases", "*", "*.rel"]))

    case rels do
      [rel_path] ->
        {:ok, rel_path}

      [] ->
        {:error,
         {:upgrade_relup_failed, %{message: "No `.rel` files found under `#{release_dir}/releases`."}}}

      many ->
        {:error,
         {:upgrade_relup_failed,
          %{
            message:
              "Multiple releases found under `#{release_dir}/releases`; pass an explicit version: #{Enum.map_join(many, ", ", &Path.basename(Path.dirname(&1)))}"
          }}}
    end
  end

  defp parse_rel_app_entry({app, vsn}), do: {app, to_str(vsn)}
  defp parse_rel_app_entry({app, vsn, _type}), do: {app, to_str(vsn)}
  defp parse_rel_app_entry({app, vsn, _type, _inc}), do: {app, to_str(vsn)}

  defp to_str(cl) when is_list(cl), do: List.to_string(cl)
  defp to_str(bin) when is_binary(bin), do: bin
  defp to_str(atom) when is_atom(atom), do: Atom.to_string(atom)

  defp safe_binary_to_term(bytes) do
    :erlang.binary_to_term(bytes, [:safe])
  rescue
    _ -> nil
  end
end
