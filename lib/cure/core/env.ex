defmodule Cure.Core.Env do
  @moduledoc """
  The minimal trusted-computing-base (TCB) global signature: indexed inductive
  families, their constructors, global function definitions, totality
  certificates, builtins, and primitive types.

  Elaborator-only metadata (interfaces, coherence registries, constrained call
  tables, lexical visibility, qualified aliases, lemmas, defining equations,
  `@total` requirements, module ownership, and active declaration tracking)
  lives exclusively in `Cure.Elab.Env`. The kernel never sees elaborator
  metadata: elaborators cross into the TCB via `Cure.Elab.Env.to_core/1`.

  This struct carries no PIDs or closures — only Core terms and TCB metadata —
  so it stays pure and serializable.
  """

  alias Cure.Compiler.Context, as: CompilerContext

  @alias_index_slots 8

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
            primitives: %{}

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
          primitives: %{String.t() => tuple()}
        }

  @typedoc """
  What a definition's body slot may actually hold.

  Three inhabitants, and only the first is a Core term:

    * a `Cure.Core.Term.t()` — an ordinary definition;
    * `nil` — a builtin, seeded with a type but no body (`Cure.Core.Builtins`);
    * `{:extern, {mod, fun, arity}}` — an `@extern` FFI binding, whose body lives
      on the BEAM, not in Core.
  """
  @type def_body :: Cure.Core.Term.t() | nil | {:extern, {module(), atom(), arity()}}

  @doc "An empty TCB signature."
  @spec empty() :: t()
  def empty, do: %__MODULE__{certified: MapSet.new(), totality_certified: MapSet.new()}

  @doc """
  Register a global function definition (declared type + Core body). The kernel
  must `check_def/2` it before it may be referenced; certification (M7.2) gates
  whether δ-reduction may unfold it.
  """
  @spec add_def(t(), atom(), Cure.Core.Term.t(), def_body()) :: t()
  def add_def(env, name, type_term, body_term), do: add_def(env, name, type_term, body_term, nil, nil)

  @doc """
  Register a global function definition with per-parameter {0,ω} quantities
  (`nil` = unspecified/all runtime-relevant). Erased parameters are dropped by
  erasure (M8.3 / M9).
  """
  @spec add_def(t(), atom(), Cure.Core.Term.t(), def_body(), [atom()] | nil) :: t()
  def add_def(env, name, type_term, body_term, quantities),
    do: add_def(env, name, type_term, body_term, quantities, nil)

  @spec add_def(t(), atom() | String.t(), Cure.Core.Term.t(), def_body(), [atom()] | nil, [atom()] | nil) :: t()
  def add_def(%__MODULE__{} = env, name, type_term, body_term, quantities, plicities) do
    name = if is_binary(name), do: String.to_atom(name), else: name

    preserve_sealed? =
      body_term == {:hole, "__pending__"} and total?(env, name)

    {certified, totality_certified, components, component_of} =
      if preserve_sealed? do
        {env.certified, env.totality_certified, env.totality_components, env.totality_component_of}
      else
        invalidate_totality_component(env, name)
      end

    summaries =
      if preserve_sealed?,
        do: env.direct_call_summaries,
        else: Map.delete(env.direct_call_summaries, name)

    %{
      env
      | defs:
          put_table_entry(env.defs, name, %{
            name: name,
            type: type_term,
            body: body_term,
            quantities: quantities,
            plicities: plicities
          }),
        direct_call_summaries: summaries,
        totality_components: components,
        totality_component_of: component_of,
        certified: certified,
        totality_certified: totality_certified
    }
  end

  defp invalidate_totality_component(env, name) do
    case Map.get(env.totality_component_of, name) do
      nil ->
        certified = if is_nil(env.certified), do: nil, else: MapSet.delete(env.certified, name)
        totality = if is_nil(env.totality_certified), do: nil, else: MapSet.delete(env.totality_certified, name)
        {certified, totality, env.totality_components, env.totality_component_of}

      digest ->
        invalid_digests = dependent_component_closure(env.totality_components, MapSet.new([digest]))

        members =
          invalid_digests
          |> Enum.flat_map(&(get_in(env.totality_components, [&1, :members]) || []))
          |> Enum.uniq()

        member_set = MapSet.new(members)
        certified = if is_nil(env.certified), do: nil, else: MapSet.difference(env.certified, member_set)

        totality =
          if is_nil(env.totality_certified), do: nil, else: MapSet.difference(env.totality_certified, member_set)

        Cure.Pipeline.Events.emit(
          :kernel,
          :totality_metric,
          %{
            operation: :component_certificate_invalidation,
            reason: :definition_changed,
            definition: name,
            invalidated_components: MapSet.size(invalid_digests),
            invalidated_members: members,
            elapsed_us: 0
          },
          %{}
        )

        {certified, totality, Map.drop(env.totality_components, MapSet.to_list(invalid_digests)),
         Map.drop(env.totality_component_of, members)}
    end
  end

  defp dependent_component_closure(components, invalid) do
    expanded =
      Enum.reduce(components, invalid, fn {digest, component}, acc ->
        dependencies = Map.get(component, :dependency_digests, [])

        if Enum.any?(dependencies, &MapSet.member?(acc, &1)),
          do: MapSet.put(acc, digest),
          else: acc
      end)

    if MapSet.size(expanded) == MapSet.size(invalid),
      do: expanded,
      else: dependent_component_closure(components, expanded)
  end

  @doc "Store the trusted direct-call summary for a checked definition."
  @spec put_direct_call_summary(t(), atom(), map()) :: t()
  def put_direct_call_summary(%__MODULE__{} = env, name, summary) when is_map(summary) do
    key = resolve_key(env, env.defs, name)
    %{env | direct_call_summaries: Map.put(env.direct_call_summaries, key, summary)}
  end

  @doc "Return the cached direct-call summary for a canonical definition, if any."
  @spec direct_call_summary(t(), atom()) :: map() | nil
  def direct_call_summary(%__MODULE__{} = env, name) do
    Map.get(env.direct_call_summaries, resolve_key(env, env.defs, name))
  end

  @doc "Atomically publish a kernel-verified totality result for an SCC."
  @spec certify_component(t(), [atom()], binary(), map()) :: t()
  def certify_component(%__MODULE__{} = env, members, digest, metadata \\ %{})
      when is_list(members) and is_binary(digest) and is_map(metadata) do
    members = Enum.sort(members)
    certified = Enum.reduce(members, env, &certify(&2, &1))

    %{
      certified
      | totality_components:
          Map.put(
            certified.totality_components,
            digest,
            Map.merge(metadata, %{members: members, digest: digest})
          ),
        totality_component_of: Enum.reduce(members, certified.totality_component_of, &Map.put(&2, &1, digest))
    }
  end

  @doc "Mark a registered definition as requiring the explicit `unsafe` call marker."
  @spec put_unsafe(t(), atom(), boolean()) :: t()
  def put_unsafe(%__MODULE__{} = env, name, required \\ true) when is_boolean(required) do
    key = resolve_key(env, env.defs, name)

    case Map.fetch(env.defs, key) do
      {:ok, definition} -> %{env | defs: put_table_entry(env.defs, key, Map.put(definition, :unsafe, required))}
      :error -> env
    end
  end

  @doc """
  Mark a registered definition as reducible across the module boundary — its body
  is published in the canonical interface so consumers may δ-unfold it.
  """
  @spec put_reducible(t(), atom(), boolean()) :: t()
  def put_reducible(%__MODULE__{} = env, name, reducible \\ true) when is_boolean(reducible) do
    key = resolve_key(env, env.defs, name)

    case Map.fetch(env.defs, key) do
      {:ok, definition} -> %{env | defs: put_table_entry(env.defs, key, Map.put(definition, :reducible, reducible))}
      :error -> env
    end
  end

  @doc "Attach inert authored-hole metadata to a definition for release-boundary diagnostics."
  @spec put_source_holes(t(), atom(), map()) :: t()
  def put_source_holes(%__MODULE__{} = env, name, source_holes) when is_map(source_holes) do
    key = resolve_key(env, env.defs, name)

    case Map.fetch(env.defs, key) do
      {:ok, definition} ->
        %{env | defs: put_table_entry(env.defs, key, Map.put(definition, :source_holes, source_holes))}

      :error ->
        env
    end
  end

  @doc "The global definition `%{name, type, body}` for `name`, or nil."
  @spec get_def(t(), atom() | String.t()) :: map() | nil
  def get_def(%__MODULE__{} = env, name), do: Map.get(env.defs, resolve_key(env, env.defs, name))

  @doc "Mark a definition as an authored transparent type alias."
  @spec put_typealias(t(), atom()) :: t()
  def put_typealias(%__MODULE__{} = env, name) do
    key = resolve_key(env, env.defs, name)

    case Map.fetch(env.defs, key) do
      {:ok, definition} -> %{env | defs: put_table_entry(env.defs, key, Map.put(definition, :typealias, true))}
      :error -> env
    end
  end

  @doc """
  Resolve a key against `table`: direct membership wins, else a unique
  owner-qualified alias (`Owner#base`) matching bare `name`.
  """
  @spec resolve_key(t(), map(), atom() | String.t()) :: atom()
  def resolve_key(%__MODULE__{} = env, table, name) when is_binary(name),
    do: resolve_key(env, table, String.to_atom(name))

  def resolve_key(%__MODULE__{}, table, name) when is_atom(name) do
    if Map.has_key?(table, name) do
      name
    else
      case Map.get(name_indexes(table).aliases, Atom.to_string(name), []) do
        [key] -> key
        _ -> name
      end
    end
  end

  @doc false
  @spec put_table_entry(map(), term(), term()) :: map()
  def put_table_entry(table, key, value) when is_map(table) do
    new_key? = not Map.has_key?(table, key)
    updated = Map.put(table, key, value)
    carry_name_index(table, updated, key, new_key?)
    updated
  end

  @doc "Return canonical and overload keys supplied by a bare spelling."
  @spec provider_keys(map(), atom() | String.t()) :: [atom()]
  def provider_keys(table, bare) when is_atom(bare), do: provider_keys(table, Atom.to_string(bare))

  def provider_keys(table, bare) when is_map(table) and is_binary(bare) do
    Map.get(name_indexes(table).providers, bare, [])
  end

  @doc false
  @spec build_name_indexes_from_keys([term()]) :: %{aliases: map(), providers: map()}
  def build_name_indexes_from_keys(keys) do
    Enum.reduce(keys, %{aliases: %{}, providers: %{}}, &index_key(&2, &1))
  end

  defp name_indexes(table) do
    cache = CompilerContext.get(:inductive_alias_index, [])

    case cached_index(cache, table) do
      nil ->
        index = table |> Map.keys() |> build_name_indexes_from_keys()
        CompilerContext.put(:inductive_alias_index, Enum.take([{table, index} | cache], @alias_index_slots))
        index

      index ->
        index
    end
  end

  defp cached_index([], _table), do: nil

  defp cached_index([{cached, index} | rest], table),
    do: if(:erts_debug.same(cached, table), do: index, else: cached_index(rest, table))

  defp carry_name_index(old_table, new_table, key, new_key?) do
    cache = CompilerContext.get(:inductive_alias_index, [])

    case take_cached_index(cache, old_table, []) do
      nil ->
        :ok

      {index, rest} ->
        updated = if new_key?, do: index_key(index, key), else: index
        CompilerContext.put(:inductive_alias_index, Enum.take([{new_table, updated} | rest], @alias_index_slots))
    end
  end

  defp take_cached_index([], _table, _acc), do: nil

  defp take_cached_index([{cached, index} | rest], table, acc) do
    if :erts_debug.same(cached, table) do
      {index, Enum.reverse(acc, rest)}
    else
      take_cached_index(rest, table, [{cached, index} | acc])
    end
  end

  defp index_key(indexes, key) when is_atom(key) do
    case split_canonical_key(Atom.to_string(key)) do
      {nil, base} ->
        put_provider_base(indexes, key, base)

      {_owner, base} ->
        indexes
        |> Map.update!(:aliases, &Map.update(&1, base, [key], fn keys -> [key | keys] end))
        |> put_provider_base(key, base)
    end
  end

  defp index_key(indexes, _key), do: indexes

  defp split_canonical_key(str) do
    case :binary.split(str, "#") do
      [owner, base] when owner != "" and base != "" -> {owner, base}
      _ -> {nil, str}
    end
  end

  defp put_provider_base(indexes, key, base) do
    provider_base =
      case :binary.split(base, "~") do
        [head, _ord] -> head
        [head] -> head
      end

    Map.update!(indexes, :providers, &Map.update(&1, provider_base, [key], fn keys -> [key | keys] end))
  end

  @doc "Register a primitive base type: surface name → its Core type node."
  @spec put_primitive(t(), String.t(), tuple()) :: t()
  def put_primitive(%__MODULE__{primitives: p} = env, name, node) when is_binary(name),
    do: %{env | primitives: Map.put(p, name, node)}

  @doc "The Core node a primitive surface name resolves to, or nil."
  @spec primitive(t(), String.t()) :: tuple() | nil
  def primitive(%__MODULE__{primitives: p}, name) when is_binary(name), do: Map.get(p, name)

  @doc "Attach a parameter-label vector to an already-registered global."
  @spec put_labels(t(), atom(), [String.t() | nil] | nil) :: t()
  def put_labels(%__MODULE__{} = env, _name, nil), do: env

  def put_labels(%__MODULE__{} = env, name, labels) do
    key = resolve_key(env, env.defs, name)

    case Map.get(env.defs, key) do
      nil -> env
      record -> %{env | defs: put_table_entry(env.defs, key, Map.put(record, :labels, labels))}
    end
  end

  @doc "The telescope-aligned parameter-label vector for global `name`, or nil."
  @spec labels(t(), atom()) :: [String.t() | nil] | nil
  def labels(%__MODULE__{} = env, name) do
    case get_def(env, name) do
      %{labels: ls} -> ls
      _ -> nil
    end
  end

  @doc """
  Mark a global as totality-certified (δ may unfold it). See M7.2.

  Refuses a def whose body is not closed: δ evaluates a certified body in the
  empty environment, so an open body's free variables would alias context
  variables (a capture). (A5)
  """
  @spec certify(t(), atom()) :: t()
  def certify(%__MODULE__{certified: c, totality_certified: t} = env, name) do
    name = resolve_key(env, env.defs, name)

    case get_def(env, name) do
      %{body: body} ->
        unless Cure.Core.Term.closed?(body) do
          raise ArgumentError,
                "cannot certify #{inspect(name)}: body has a free de Bruijn variable " <>
                  "(open body). Certification requires a closed, kernel-validated body (M7.2 / A5)."
        end

      _ ->
        :ok
    end

    %{
      env
      | certified: MapSet.put(c || MapSet.new(), name),
        totality_certified: MapSet.put(t || MapSet.new(), name)
    }
  end

  @doc "Is the global `name` certified total (δ-reducible)?"
  @spec certified?(t(), atom()) :: boolean()
  def certified?(%__MODULE__{} = env, name), do: MapSet.member?(env.certified, resolve_key(env, env.defs, name))

  @doc "Is `name` kernel-certified total, independently of whether its body is available for δ-unfolding?"
  @spec total?(t(), atom()) :: boolean()
  def total?(%__MODULE__{} = env, name) do
    MapSet.member?(env.totality_certified || MapSet.new(), resolve_key(env, env.defs, name))
  end

  @doc "Mark an already-registered global def as a builtin arithmetic/comparison op."
  @spec register_builtin_op(t(), atom(), atom()) :: t()
  def register_builtin_op(%__MODULE__{defs: defs} = env, name, op_key) do
    key = resolve_key(env, defs, name)
    %{env | defs: put_table_entry(defs, key, Map.put(Map.fetch!(defs, key), :builtin_op, op_key))}
  end

  @doc "The builtin-op key for `name` (`:add`, `:lt`, …), or nil."
  @spec builtin_op(t() | nil, atom()) :: atom() | nil
  def builtin_op(nil, _name), do: nil

  def builtin_op(%__MODULE__{} = env, name) do
    case get_def(env, name) do
      %{builtin_op: op} -> op
      _ -> nil
    end
  end

  @doc "Mark an already-registered global def as an emit-inline candidate."
  @spec register_inline_hint(t(), atom(), atom()) :: t()
  def register_inline_hint(%__MODULE__{defs: defs} = env, name, key) do
    resolved = resolve_key(env, defs, name)
    %{env | defs: put_table_entry(defs, resolved, Map.put(Map.fetch!(defs, resolved), :inline_hint, key))}
  end

  @doc "The emit-inline key for `name` (`:and`, `:sigma_first`, …), or nil."
  @spec inline_hint(t() | nil, atom()) :: atom() | nil
  def inline_hint(nil, _name), do: nil

  def inline_hint(%__MODULE__{} = env, name) do
    case get_def(env, name) do
      %{inline_hint: key} -> key
      _ -> nil
    end
  end
end
