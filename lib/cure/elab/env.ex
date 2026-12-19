defmodule Cure.Elab.Env do
  @moduledoc """
  The elaborator environment (`%Cure.Elab.Env{}`).

  Extends the minimal TCB signature (`Cure.Core.Env`) with elaborator-only
  metadata that the kernel never reads:

    * typeclass/interface descriptors (`interfaces`, `interface_methods`,
      `coherence`, `constrained`);
    * lexical and qualified visibility (`module_owner`, `import_modules`,
      `bare_modules`, `bare_bindings`, `qualified_modules`,
      `qualified_aliases`);
    * proof-search & equation indices (`lemmas`, `equations`);
    * surface `@total true` requirements (`totality_required`) and active
      declaration tracking (`current_def`).

  Cross into the TCB explicitly via `to_core/1` and merge kernel-produced
  signature updates back via `merge_core/2`.
  """

  alias Cure.Compiler.Context, as: CompilerContext
  alias Cure.Core.Env, as: CoreEnv
  alias Cure.Core.Inductive

  @visible_alias_index_slots 16

  defstruct families: %{},
            ctors: %{},
            ctor_to_family: %{},
            defs: %{},
            direct_call_summaries: %{},
            totality_components: %{},
            totality_component_of: %{},
            certified: nil,
            totality_certified: nil,
            builtins: %{},
            primitives: %{},
            interfaces: %{},
            interface_methods: %{},
            coherence: nil,
            constrained: %{},
            import_modules: MapSet.new(),
            bare_modules: nil,
            bare_bindings: nil,
            qualified_modules: nil,
            qualified_aliases: %{},
            lemmas: %{},
            equations: %{},
            totality_required: nil,
            module_owner: nil,
            current_def: nil

  @type t :: %__MODULE__{
          families: %{atom() => map()},
          ctors: %{atom() => map()},
          ctor_to_family: %{atom() => atom()},
          defs: %{atom() => map()},
          direct_call_summaries: %{atom() => map()},
          totality_components: %{binary() => map()},
          totality_component_of: %{atom() => binary()},
          certified: MapSet.t() | nil,
          totality_certified: MapSet.t() | nil,
          builtins: %{atom() => atom()},
          primitives: %{String.t() => tuple()},
          interfaces: %{atom() => map()},
          interface_methods: %{atom() => [map()]},
          coherence: term(),
          constrained: %{atom() => [map()]},
          import_modules: MapSet.t(String.t()),
          bare_modules: MapSet.t(String.t()) | nil,
          bare_bindings: MapSet.t(atom()) | nil,
          qualified_modules: MapSet.t(String.t()) | nil,
          qualified_aliases: %{{String.t(), atom(), :value | :type} => atom()},
          lemmas: %{atom() => [map()]},
          equations: %{atom() => [map()]},
          totality_required: MapSet.t(atom()) | nil,
          module_owner: String.t() | nil,
          current_def: atom() | nil
        }

  @type def_body :: CoreEnv.def_body()

  # -- Construction & TCB Projection -------------------------------------------

  @doc "An empty elaborator environment."
  @spec empty() :: t()
  def empty, do: %__MODULE__{certified: MapSet.new(), totality_certified: MapSet.new()}

  @doc "Project an elaborator environment down to the minimal TCB `Cure.Core.Env`."
  @spec to_core(t() | CoreEnv.t()) :: CoreEnv.t()
  @spec to_core(nil) :: nil
  def to_core(nil), do: nil
  def to_core(%CoreEnv{} = core), do: core

  def to_core(%__MODULE__{} = env) do
    %CoreEnv{
      families: env.families,
      ctors: env.ctors,
      ctor_to_family: env.ctor_to_family,
      defs: env.defs,
      direct_call_summaries: env.direct_call_summaries,
      totality_components: env.totality_components,
      totality_component_of: env.totality_component_of,
      certified: env.certified,
      totality_certified: env.totality_certified,
      builtins: env.builtins,
      primitives: env.primitives
    }
  end

  @doc "Lift a minimal TCB `Cure.Core.Env` into a fresh `Cure.Elab.Env`."
  @spec from_core(CoreEnv.t() | t()) :: t()
  def from_core(%__MODULE__{} = env), do: env

  def from_core(%CoreEnv{} = core) do
    %__MODULE__{
      families: core.families,
      ctors: core.ctors,
      ctor_to_family: core.ctor_to_family,
      defs: core.defs,
      direct_call_summaries: core.direct_call_summaries,
      totality_components: core.totality_components,
      totality_component_of: core.totality_component_of,
      certified: core.certified,
      totality_certified: core.totality_certified,
      builtins: core.builtins,
      primitives: core.primitives
    }
  end

  @doc "Copy updated TCB signature fields from `core` back onto `env`."
  @spec merge_core(t(), CoreEnv.t()) :: t()
  def merge_core(%__MODULE__{} = env, %CoreEnv{} = core) do
    %{
      env
      | families: core.families,
        ctors: core.ctors,
        ctor_to_family: core.ctor_to_family,
        defs: core.defs,
        direct_call_summaries: core.direct_call_summaries,
        totality_components: core.totality_components,
        totality_component_of: core.totality_component_of,
        certified: core.certified,
        totality_certified: core.totality_certified,
        builtins: core.builtins,
        primitives: core.primitives
    }
  end

  # -- Ownership & Lexical Visibility ------------------------------------------

  @doc "Attach the source-module owner used for canonical declaration identity."
  @spec with_owner(t(), String.t() | atom() | nil) :: t()
  def with_owner(%__MODULE__{} = env, nil), do: %{env | module_owner: nil}

  def with_owner(%__MODULE__{} = env, owner) when is_atom(owner),
    do: with_owner(env, Atom.to_string(owner))

  def with_owner(%__MODULE__{} = env, owner) when is_binary(owner) or is_nil(owner),
    do: %{env | module_owner: owner}

  @doc "Return the source-module owner for the current elaboration environment."
  @spec owner(t()) :: String.t() | nil
  def owner(%__MODULE__{module_owner: owner}), do: owner

  @doc "Install the lexical and qualified module visibility for this elaboration."
  @spec with_module_visibility(t(), MapSet.t(String.t()), MapSet.t(String.t())) :: t()
  def with_module_visibility(%__MODULE__{} = env, bare_modules, qualified_modules) do
    %{env | bare_modules: bare_modules, qualified_modules: qualified_modules}
  end

  @doc "Whether an owner may supply a bare spelling in this environment."
  @spec bare_module_available?(t(), String.t() | nil) :: boolean()
  def bare_module_available?(%__MODULE__{bare_modules: nil}, _owner), do: true

  def bare_module_available?(%__MODULE__{bare_modules: modules, module_owner: owner}, candidate),
    do: candidate == owner or MapSet.member?(modules, candidate)

  @doc "Whether one canonical declaration may supply a bare spelling."
  @spec bare_key_available?(t(), atom()) :: boolean()
  def bare_key_available?(%__MODULE__{bare_bindings: nil} = env, key),
    do: bare_module_available?(env, Cure.Elab.Name.owner(key))

  def bare_key_available?(%__MODULE__{bare_bindings: bindings, module_owner: owner}, key) do
    Cure.Elab.Name.owner(key) == owner or MapSet.member?(bindings, key)
  end

  @doc "Whether an owner may be named by a qualified surface path."
  @spec qualified_module_available?(t(), String.t() | nil) :: boolean()
  def qualified_module_available?(%__MODULE__{qualified_modules: nil}, _owner), do: true

  def qualified_module_available?(%__MODULE__{qualified_modules: modules, module_owner: owner}, candidate),
    do: candidate == owner or MapSet.member?(modules, candidate)

  @doc "Install canonical aliases for qualified public-reexport spellings."
  @spec with_qualified_aliases(t(), %{optional({String.t(), atom(), :value | :type}) => atom()}) :: t()
  def with_qualified_aliases(%__MODULE__{} = env, aliases), do: %{env | qualified_aliases: aliases}

  @doc "Resolve a qualified public-reexport spelling, if one was published."
  @spec qualified_alias(t(), String.t(), :value | :type) :: {:ok, atom()} | :error
  def qualified_alias(%__MODULE__{qualified_aliases: aliases}, dotted, namespace)
      when is_binary(dotted) and namespace in [:value, :type] do
    segments = String.split(dotted, ".")

    case Enum.split(segments, length(segments) - 1) do
      {owner_segments, [base]} when owner_segments != [] ->
        Map.fetch(aliases, {Enum.join(owner_segments, "."), String.to_atom(base), namespace})

      _ ->
        :error
    end
  end

  @doc "Attach the name of the def whose body is currently being elaborated."
  @spec with_current_def(t(), atom() | nil) :: t()
  def with_current_def(%__MODULE__{} = env, name), do: %{env | current_def: name}

  @doc "The name of the def currently being elaborated, or `nil` outside one."
  @spec current_def(t()) :: atom() | nil
  def current_def(%__MODULE__{current_def: name}), do: name

  @doc "Return the owner-qualified key for a declaration in the current module."
  @spec owned_name(t(), atom() | String.t()) :: atom()
  def owned_name(%__MODULE__{module_owner: owner}, name) when is_binary(name),
    do: owned_name(%__MODULE__{module_owner: owner}, String.to_atom(name))

  def owned_name(%__MODULE__{module_owner: nil}, name), do: name

  def owned_name(%__MODULE__{module_owner: owner}, name) when is_atom(name) do
    if Cure.Elab.Name.qualified?(name), do: name, else: Cure.Elab.Name.qualify(owner, name)
  end

  @doc "Resolve a bare key against the current module's canonical key and lexical visibility."
  @spec resolve_key(t() | CoreEnv.t(), map(), atom() | String.t()) :: atom()
  def resolve_key(%CoreEnv{} = core, table, name), do: CoreEnv.resolve_key(core, table, name)

  def resolve_key(%__MODULE__{} = env, table, name) when is_binary(name),
    do: resolve_key(env, table, String.to_atom(name))

  def resolve_key(%__MODULE__{} = env, table, name) when is_atom(name) do
    owned = owned_name(env, name)

    cond do
      Map.has_key?(table, owned) ->
        owned

      Map.has_key?(table, name) ->
        name

      true ->
        candidates =
          resolution_name_indexes(env, table).aliases
          |> Map.get(Atom.to_string(name), [])
          |> Enum.filter(&bare_key_available?(env, &1))

        case candidates do
          [key] -> key
          _ -> name
        end
    end
  end

  defp resolution_name_indexes(%__MODULE__{bare_bindings: %MapSet{} = bindings} = env, table) do
    namespace = table_namespace(env, table)
    owner = env.module_owner
    cache = CompilerContext.get(:inductive_visible_alias_index, [])

    case cached_visible_index(cache, bindings, namespace, owner) do
      nil ->
        visible =
          table
          |> Map.keys()
          |> Enum.filter(fn key ->
            MapSet.member?(bindings, key) or
              (is_binary(owner) and Cure.Elab.Name.owner(key) == owner)
          end)
          |> CoreEnv.build_name_indexes_from_keys()

        CompilerContext.put(
          :inductive_visible_alias_index,
          Enum.take([{bindings, namespace, owner, visible} | cache], @visible_alias_index_slots)
        )

        visible

      index ->
        index
    end
  end

  defp resolution_name_indexes(_env, table) do
    table |> Map.keys() |> CoreEnv.build_name_indexes_from_keys()
  end

  defp table_namespace(env, table) do
    cond do
      :erts_debug.same(table, env.defs) -> :defs
      :erts_debug.same(table, env.families) -> :families
      :erts_debug.same(table, env.ctors) -> :ctors
      :erts_debug.same(table, env.ctor_to_family) -> :ctor_to_family
      :erts_debug.same(table, env.constrained) -> :constrained
      true -> :other
    end
  end

  defp cached_visible_index([], _bindings, _namespace, _owner), do: nil

  defp cached_visible_index([{cached, namespace, owner, index} | rest], bindings, namespace, owner) do
    if :erts_debug.same(cached, bindings),
      do: index,
      else: cached_visible_index(rest, bindings, namespace, owner)
  end

  defp cached_visible_index([_other | rest], bindings, namespace, owner),
    do: cached_visible_index(rest, bindings, namespace, owner)

  # -- Elaborator-Only Metadata ------------------------------------------------

  @doc "Register a compile-time interface descriptor under its name atom."
  @spec put_interface(t(), atom(), map()) :: t()
  def put_interface(%__MODULE__{interfaces: ifaces} = env, name, desc),
    do: with_interfaces(env, Map.put(ifaces, name, desc))

  @doc false
  @spec with_interfaces(t(), %{atom() => map()}) :: t()
  def with_interfaces(%__MODULE__{} = env, interfaces) when is_map(interfaces) do
    methods =
      interfaces
      |> Enum.sort_by(&elem(&1, 0))
      |> Enum.reduce(%{}, fn {_name, descriptor}, index ->
        Enum.reduce(descriptor.methods, index, fn {method, _method_descriptor}, index ->
          Map.update(index, method, [descriptor], fn list -> list ++ [descriptor] end)
        end)
      end)

    %{env | interfaces: interfaces, interface_methods: methods}
  end

  @doc "The interface descriptor for `name`, or nil."
  @spec get_interface(t(), atom()) :: map() | nil
  def get_interface(%__MODULE__{interfaces: ifaces}, name), do: Map.get(ifaces, name)

  @doc "Register a `@lemma`-tagged theorem for auto proof-search."
  @spec put_lemma(t(), atom(), map()) :: t()
  def put_lemma(%__MODULE__{lemmas: ls} = env, head, entry) when is_atom(head),
    do: %{env | lemmas: Map.update(ls, head, [entry], &(&1 ++ [entry]))}

  @doc "The `@lemma` entries filed under conclusion head `head`, or `[]`."
  @spec lemmas(t(), atom()) :: [map()]
  def lemmas(%__MODULE__{lemmas: ls}, head) when is_atom(head), do: Map.get(ls, head, [])

  @doc "Register a certified defining-equation descriptor for its owner."
  @spec put_equation(t(), atom(), map()) :: t()
  def put_equation(%__MODULE__{equations: equations} = env, owner, descriptor),
    do: %{env | equations: Map.update(equations, owner, [descriptor], &(&1 ++ [descriptor]))}

  @doc "Return the defining equations registered for a function owner."
  @spec equations(t(), atom()) :: [map()]
  def equations(%__MODULE__{} = env, owner) do
    key = resolve_key(env, env.defs, owner)
    Map.get(env.equations, key, [])
  end

  @doc "Replace the coherence registry (instance table) carried in the env."
  @spec put_coherence(t(), term()) :: t()
  def put_coherence(%__MODULE__{} = env, registry), do: %{env | coherence: registry}

  @doc "The coherence registry (instance table), or nil if none set."
  @spec coherence(t()) :: term()
  def coherence(%__MODULE__{coherence: registry}), do: registry

  @doc "Record that global `name` carries interface constraints."
  @spec put_constrained(t(), atom(), [map()]) :: t()
  def put_constrained(%__MODULE__{constrained: c} = env, name, specs),
    do: %{env | constrained: Map.put(c, owned_name(env, name), specs)}

  @doc "The interface-constraint descriptors for global `name`, or nil."
  @spec constrained(t(), atom()) :: [map()] | nil
  def constrained(%__MODULE__{} = env, name),
    do: Map.get(env.constrained, resolve_key(env, env.constrained, name))

  @doc "Record that global `name` carries a surface `@total true` requirement."
  @spec require_total(t(), atom()) :: t()
  def require_total(%__MODULE__{totality_required: req} = env, name) do
    %{env | totality_required: MapSet.put(req || MapSet.new(), owned_name(env, name))}
  end

  @doc "Does global `name` carry a `@total true` requirement?"
  @spec total_required?(t(), atom()) :: boolean()
  def total_required?(%__MODULE__{} = env, name) do
    MapSet.member?(env.totality_required || MapSet.new(), resolve_key(env, env.defs, name))
  end

  @doc "Every owner-qualified global carrying a `@total true` requirement."
  @spec required_totals(t()) :: [atom()]
  def required_totals(%__MODULE__{totality_required: nil}), do: []
  def required_totals(%__MODULE__{totality_required: req}), do: req |> MapSet.to_list() |> Enum.sort()

  # -- Core Signature Operations (Delegating to Cure.Core.Env) -----------------

  @spec add_def(t(), atom(), Cure.Core.Term.t(), def_body()) :: t()
  def add_def(env, name, type_term, body_term), do: add_def(env, name, type_term, body_term, nil, nil)

  @spec add_def(t(), atom(), Cure.Core.Term.t(), def_body(), [atom()] | nil) :: t()
  def add_def(env, name, type_term, body_term, quantities),
    do: add_def(env, name, type_term, body_term, quantities, nil)

  @spec add_def(t(), atom() | String.t(), Cure.Core.Term.t(), def_body(), [atom()] | nil, [atom()] | nil) :: t()
  def add_def(%__MODULE__{} = env, name, type_term, body_term, quantities, plicities) do
    qualified = owned_name(env, name)
    merge_core(env, CoreEnv.add_def(to_core(env), qualified, type_term, body_term, quantities, plicities))
  end

  @spec get_def(t() | CoreEnv.t(), atom() | String.t()) :: map() | nil
  def get_def(%CoreEnv{} = core, name), do: CoreEnv.get_def(core, name)
  def get_def(%__MODULE__{} = env, name), do: Map.get(env.defs, resolve_key(env, env.defs, name))

  @spec put_direct_call_summary(t(), atom(), map()) :: t()
  def put_direct_call_summary(%__MODULE__{} = env, name, summary) when is_map(summary) do
    key = resolve_key(env, env.defs, name)
    merge_core(env, CoreEnv.put_direct_call_summary(to_core(env), key, summary))
  end

  @spec direct_call_summary(t() | CoreEnv.t(), atom()) :: map() | nil
  def direct_call_summary(%CoreEnv{} = core, name), do: CoreEnv.direct_call_summary(core, name)

  def direct_call_summary(%__MODULE__{} = env, name),
    do: Map.get(env.direct_call_summaries, resolve_key(env, env.defs, name))

  @spec certify_component(t(), [atom()], binary(), map()) :: t()
  def certify_component(%__MODULE__{} = env, members, digest, metadata \\ %{}) do
    merge_core(env, CoreEnv.certify_component(to_core(env), members, digest, metadata))
  end

  @spec put_unsafe(t(), atom(), boolean()) :: t()
  def put_unsafe(%__MODULE__{} = env, name, required \\ true) do
    key = resolve_key(env, env.defs, name)
    merge_core(env, CoreEnv.put_unsafe(to_core(env), key, required))
  end

  @spec put_reducible(t(), atom(), boolean()) :: t()
  def put_reducible(%__MODULE__{} = env, name, reducible \\ true) do
    key = resolve_key(env, env.defs, name)
    merge_core(env, CoreEnv.put_reducible(to_core(env), key, reducible))
  end

  @spec put_source_holes(t(), atom(), map()) :: t()
  def put_source_holes(%__MODULE__{} = env, name, source_holes) do
    key = resolve_key(env, env.defs, name)
    merge_core(env, CoreEnv.put_source_holes(to_core(env), key, source_holes))
  end

  @spec put_typealias(t(), atom()) :: t()
  def put_typealias(%__MODULE__{} = env, name) do
    key = resolve_key(env, env.defs, name)
    merge_core(env, CoreEnv.put_typealias(to_core(env), key))
  end

  @spec put_primitive(t(), String.t(), tuple()) :: t()
  def put_primitive(%__MODULE__{} = env, name, node) when is_binary(name),
    do: merge_core(env, CoreEnv.put_primitive(to_core(env), name, node))

  @spec primitive(t() | CoreEnv.t(), String.t()) :: tuple() | nil
  def primitive(%CoreEnv{} = core, name), do: CoreEnv.primitive(core, name)
  def primitive(%__MODULE__{primitives: p}, name) when is_binary(name), do: Map.get(p, name)

  @spec put_labels(t(), atom(), [String.t() | nil] | nil) :: t()
  def put_labels(%__MODULE__{} = env, _name, nil), do: env

  def put_labels(%__MODULE__{} = env, name, labels) do
    key = owned_name(env, name)
    merge_core(env, CoreEnv.put_labels(to_core(env), key, labels))
  end

  @spec labels(t() | CoreEnv.t(), atom()) :: [String.t() | nil] | nil
  def labels(%CoreEnv{} = core, name), do: CoreEnv.labels(core, name)

  def labels(%__MODULE__{} = env, name) do
    case get_def(env, name) do
      %{labels: ls} -> ls
      _ -> nil
    end
  end

  @spec certify(t(), atom()) :: t()
  def certify(%__MODULE__{} = env, name) do
    key = resolve_key(env, env.defs, name)
    merge_core(env, CoreEnv.certify(to_core(env), key))
  end

  @spec certified?(t() | CoreEnv.t(), atom()) :: boolean()
  def certified?(%CoreEnv{} = core, name), do: CoreEnv.certified?(core, name)

  def certified?(%__MODULE__{} = env, name),
    do: MapSet.member?(env.certified || MapSet.new(), resolve_key(env, env.defs, name))

  @spec total?(t() | CoreEnv.t(), atom()) :: boolean()
  def total?(%CoreEnv{} = core, name), do: CoreEnv.total?(core, name)

  def total?(%__MODULE__{} = env, name),
    do: MapSet.member?(env.totality_certified || MapSet.new(), resolve_key(env, env.defs, name))

  @spec register_builtin_op(t(), atom(), atom()) :: t()
  def register_builtin_op(%__MODULE__{} = env, name, op_key) do
    key = resolve_key(env, env.defs, name)
    merge_core(env, CoreEnv.register_builtin_op(to_core(env), key, op_key))
  end

  @spec builtin_op(t() | CoreEnv.t() | nil, atom()) :: atom() | nil
  def builtin_op(nil, _name), do: nil
  def builtin_op(%CoreEnv{} = core, name), do: CoreEnv.builtin_op(core, name)

  def builtin_op(%__MODULE__{} = env, name) do
    case get_def(env, name) do
      %{builtin_op: op} -> op
      _ -> nil
    end
  end

  @spec register_inline_hint(t(), atom(), atom()) :: t()
  def register_inline_hint(%__MODULE__{} = env, name, key) do
    resolved = resolve_key(env, env.defs, name)
    merge_core(env, CoreEnv.register_inline_hint(to_core(env), resolved, key))
  end

  @spec inline_hint(t() | CoreEnv.t() | nil, atom()) :: atom() | nil
  def inline_hint(nil, _name), do: nil
  def inline_hint(%CoreEnv{} = core, name), do: CoreEnv.inline_hint(core, name)

  def inline_hint(%__MODULE__{} = env, name) do
    case get_def(env, name) do
      %{inline_hint: key} -> key
      _ -> nil
    end
  end

  @doc false
  @spec put_table_entry(map(), term(), term()) :: map()
  def put_table_entry(table, key, value), do: CoreEnv.put_table_entry(table, key, value)

  @spec provider_keys(map(), atom() | String.t()) :: [atom()]
  def provider_keys(table, bare), do: CoreEnv.provider_keys(table, bare)

  # -- Inductive Family Operations (Respecting Elaborator Visibility) ----------

  @spec declare(t(), Inductive.family(), [Inductive.ctor()]) :: t()
  def declare(%__MODULE__{} = env, %{name: fname} = family, ctors) do
    qualified_family = %{family | name: owned_name(env, fname)}
    qualified_ctors = Enum.map(ctors, fn %{name: cname} = c -> %{c | name: owned_name(env, cname)} end)
    merge_core(env, Inductive.declare(to_core(env), qualified_family, qualified_ctors))
  end

  @spec register_builtin(t(), atom(), atom()) :: t()
  def register_builtin(%__MODULE__{} = env, key, family_id) do
    resolved = resolve_key(env, env.families, family_id)
    merge_core(env, Inductive.register_builtin(to_core(env), key, resolved))
  end

  @spec builtin(t() | CoreEnv.t(), atom()) :: atom() | nil
  def builtin(%CoreEnv{} = core, key), do: Inductive.builtin(core, key)
  def builtin(%__MODULE__{builtins: b}, key), do: Map.get(b, key)

  @spec family?(t() | CoreEnv.t(), atom()) :: boolean()
  def family?(%CoreEnv{} = core, name), do: Inductive.family?(core, name)
  def family?(%__MODULE__{} = env, name), do: Map.has_key?(env.families, resolve_key(env, env.families, name))

  @spec opaque?(t() | CoreEnv.t(), atom()) :: boolean()
  def opaque?(%CoreEnv{} = core, name), do: Inductive.opaque?(core, name)

  def opaque?(%__MODULE__{} = env, name) do
    Inductive.opaque?(to_core(env), resolve_key(env, env.families, name))
  end

  @spec get_family(t() | CoreEnv.t(), atom()) :: Inductive.family() | nil
  def get_family(%CoreEnv{} = core, name), do: Inductive.get_family(core, name)
  def get_family(%__MODULE__{} = env, name), do: Map.get(env.families, resolve_key(env, env.families, name))

  @spec get_ctor(t() | CoreEnv.t(), atom()) :: Inductive.ctor() | nil
  def get_ctor(%CoreEnv{} = core, name), do: Inductive.get_ctor(core, name)
  def get_ctor(%__MODULE__{} = env, name), do: Map.get(env.ctors, resolve_key(env, env.ctors, name))

  @spec ctor_family(t() | CoreEnv.t(), atom()) :: atom() | nil
  def ctor_family(%CoreEnv{} = core, cname), do: Inductive.ctor_family(core, cname)

  def ctor_family(%__MODULE__{} = env, cname),
    do: Map.get(env.ctor_to_family, resolve_key(env, env.ctor_to_family, cname))

  @spec ctors_of(t() | CoreEnv.t(), atom()) :: [Inductive.ctor()]
  def ctors_of(%CoreEnv{} = core, fname), do: Inductive.ctors_of(core, fname)

  def ctors_of(%__MODULE__{} = env, fname) do
    Inductive.ctors_of(to_core(env), resolve_key(env, env.families, fname))
  end

  @spec param_count(t() | CoreEnv.t(), atom()) :: non_neg_integer()
  def param_count(%CoreEnv{} = core, fname), do: Inductive.param_count(core, fname)

  def param_count(%__MODULE__{} = env, fname) do
    Inductive.param_count(to_core(env), resolve_key(env, env.families, fname))
  end

  @spec param_telescope(t() | CoreEnv.t(), atom()) :: Inductive.telescope() | nil
  def param_telescope(%CoreEnv{} = core, fname), do: Inductive.param_telescope(core, fname)

  def param_telescope(%__MODULE__{} = env, fname) do
    Inductive.param_telescope(to_core(env), resolve_key(env, env.families, fname))
  end

  @spec index_telescope(t() | CoreEnv.t(), atom()) :: Inductive.telescope() | nil
  def index_telescope(%CoreEnv{} = core, fname), do: Inductive.index_telescope(core, fname)

  def index_telescope(%__MODULE__{} = env, fname) do
    Inductive.index_telescope(to_core(env), resolve_key(env, env.families, fname))
  end

  @spec field_count(t() | CoreEnv.t(), atom()) :: non_neg_integer() | nil
  def field_count(%CoreEnv{} = core, cname), do: Inductive.field_count(core, cname)

  def field_count(%__MODULE__{} = env, cname) do
    Inductive.field_count(to_core(env), resolve_key(env, env.ctors, cname))
  end

  @spec ctor_quantities(t() | CoreEnv.t(), atom()) :: [Inductive.quantity()] | nil
  def ctor_quantities(%CoreEnv{} = core, cname), do: Inductive.ctor_quantities(core, cname)

  def ctor_quantities(%__MODULE__{} = env, cname) do
    Inductive.ctor_quantities(to_core(env), resolve_key(env, env.ctors, cname))
  end

  @spec ctor_application_quantities(t() | CoreEnv.t(), atom(), non_neg_integer()) :: [Inductive.quantity()] | nil
  def ctor_application_quantities(%CoreEnv{} = core, cname, arity),
    do: Inductive.ctor_application_quantities(core, cname, arity)

  def ctor_application_quantities(%__MODULE__{} = env, cname, arity) do
    Inductive.ctor_application_quantities(to_core(env), resolve_key(env, env.ctors, cname), arity)
  end

  @spec ctor_plicities(t() | CoreEnv.t(), atom()) :: [Inductive.plicity()] | nil
  def ctor_plicities(%CoreEnv{} = core, cname), do: Inductive.ctor_plicities(core, cname)

  def ctor_plicities(%__MODULE__{} = env, cname) do
    Inductive.ctor_plicities(to_core(env), resolve_key(env, env.ctors, cname))
  end

  @spec arg_telescope(t() | CoreEnv.t(), atom()) :: Inductive.telescope() | nil
  def arg_telescope(%CoreEnv{} = core, cname), do: Inductive.arg_telescope(core, cname)

  def arg_telescope(%__MODULE__{} = env, cname) do
    Inductive.arg_telescope(to_core(env), resolve_key(env, env.ctors, cname))
  end

  @spec ctor_result_indices(t() | CoreEnv.t(), atom()) :: [Cure.Core.Term.t()] | nil
  def ctor_result_indices(%CoreEnv{} = core, cname), do: Inductive.ctor_result_indices(core, cname)

  def ctor_result_indices(%__MODULE__{} = env, cname) do
    Inductive.ctor_result_indices(to_core(env), resolve_key(env, env.ctors, cname))
  end

  @spec ctor_result_params(t() | CoreEnv.t(), atom()) :: [Cure.Core.Term.t()] | nil
  def ctor_result_params(%CoreEnv{} = core, cname), do: Inductive.ctor_result_params(core, cname)

  def ctor_result_params(%__MODULE__{} = env, cname) do
    Inductive.ctor_result_params(to_core(env), resolve_key(env, env.ctors, cname))
  end

  @spec positive?(t() | CoreEnv.t(), Inductive.family()) :: :ok | {:error, {:non_strictly_positive, atom()}}
  def positive?(env, family), do: Inductive.positive?(to_core(env), family)
end
