defmodule Cure.Elab.TotalityClosure do
  @moduledoc """
  The **untrusted** type-level totality driver (design spec §5, §7).

  The kernel replays each externally generated SCC and size-change certificate;
  this module decides *which* functions must be certified — the half of §7 the
  kernel does not do. It computes the transitive closure of every global
  reachable from a **type position** (an index expression in a constructor
  signature, a telescope type) — these are the functions whose reduction the
  type-checker relies on, so they must be total — and submits each to the
  kernel. A member that fails certification surfaces as the §10
  `:totality_required` diagnostic, naming the offending function.

  Runtime-only partial functions (referenced in no type) are *not* required to
  be total. Being untrusted, a function this walk misses simply stays
  uncertified (opaque to δ) — never a soundness hole (§7). Surface `@total`
  flags and the whole-program wiring are added at integration time (M9.2).
  """

  alias Cure.Core.{Env, Kernel}
  alias Cure.Elab.Env, as: ElabEnv
  alias Cure.Elab.{TotalityCertificate, TotalityGraph}

  @type any_env :: Env.t() | ElabEnv.t()

  @doc "The set of global function names reachable from a type position (transitively)."
  @spec type_level_fns(any_env()) :: MapSet.t(atom())
  def type_level_fns(%ElabEnv{} = env), do: type_level_fns(ElabEnv.to_core(env))

  def type_level_fns(%Env{} = env) do
    seeds = seed_globals(env)
    close_unchecked(env, MapSet.to_list(seeds), seeds)
  end

  @doc """
  Submit every type-level function to the kernel for certification, threading the
  resulting (certification-augmented) signature. Returns `{:error,
  {:totality_required, name}}` for the first that cannot be certified.
  """
  @spec certify_type_level(ElabEnv.t()) :: {:ok, ElabEnv.t()} | {:error, {:totality_required, atom()}}
  @spec certify_type_level(Env.t()) :: {:ok, Env.t()} | {:error, {:totality_required, atom()}}
  def certify_type_level(%ElabEnv{} = env) do
    case certify_type_level(ElabEnv.to_core(env)) do
      {:ok, certified} -> {:ok, ElabEnv.merge_core(env, certified)}
      error -> error
    end
  end

  def certify_type_level(%Env{} = env) do
    case certify_type_level_detailed(env) do
      {:error, {:totality_required, name, _reason}} -> {:error, {:totality_required, name}}
      result -> result
    end
  end

  @doc false
  @spec certify_type_level_detailed(ElabEnv.t()) ::
          {:ok, ElabEnv.t()}
          | {:error, {:totality_required, atom(), term()}}
          | {:error, {:totality_closure_unresolved, map()}}
  @spec certify_type_level_detailed(Env.t()) ::
          {:ok, Env.t()}
          | {:error, {:totality_required, atom(), term()}}
          | {:error, {:totality_closure_unresolved, map()}}
  def certify_type_level_detailed(%ElabEnv{} = env) do
    case certify_type_level_detailed(ElabEnv.to_core(env)) do
      {:ok, certified} -> {:ok, ElabEnv.merge_core(env, certified)}
      error -> error
    end
  end

  def certify_type_level_detailed(%Env{} = env) do
    seeds = certification_seeds(env)

    with {:ok, closure} <- checked_closure(env, MapSet.to_list(seeds)) do
      names = certifiable_names(env, closure)

      case certify_partition(env, names) do
        {:ok, certified} ->
          {:ok, certified}

        {:error, {:not_total, members, bad_edge}} ->
          {:error,
           {:totality_required, first_required(members, names),
            %{reason: :not_decreasing, members: members, offending_edge: bad_edge}}}

        {:error, reason} ->
          {:error, {:totality_required, List.first(names), reason}}
      end
    end
  end

  @doc """
  Certify the ordinary total-function closure rooted at compile-time callbacks.

  `computed by` executes a normal Cure function, so its reducer may need to
  unfold imported helpers such as `Std.List.map` and source-level syntax
  builders. Those helpers are not necessarily reachable from a type position;
  certification therefore starts from the callback's elaborated Core globals
  and follows the same kernel-checked closure discipline. This expands
  reducibility for the untrusted compile-time evaluator without changing the
  trusted Core or making runtime functions globally transparent.
  """
  @spec certify_roots(ElabEnv.t(), [atom()]) :: {:ok, ElabEnv.t()} | {:error, term()}
  @spec certify_roots(Env.t(), [atom()]) :: {:ok, Env.t()} | {:error, term()}
  def certify_roots(%ElabEnv{} = env, roots) when is_list(roots) do
    case certify_roots(ElabEnv.to_core(env), roots) do
      {:ok, certified} -> {:ok, ElabEnv.merge_core(env, certified)}
      error -> error
    end
  end

  def certify_roots(%Env{} = env, roots) when is_list(roots) do
    with {:ok, closure} <- checked_closure(env, roots) do
      names = certifiable_names(env, closure)

      case certify_partition(env, names) do
        {:ok, certified} ->
          {:ok, certified}

        {:error, {:not_total, members, bad_edge}} ->
          {:error,
           {:compile_time_totality, first_required(members, names),
            %{reason: :not_decreasing, members: members, offending_edge: bad_edge}}}

        {:error, reason} ->
          {:error, {:compile_time_totality, List.first(names), reason}}
      end
    end
  end

  defp certify_partition(env, []), do: {:ok, env}

  defp certify_partition(env, names) do
    if Enum.any?(names, &pending_definition?(env, &1)) do
      # Agda's `termMutual` waits for the complete mutual block. A pending
      # skeleton has no trustworthy outgoing calls, so the only sound result is
      # deferral: retain opacity and retry after body checking completes.
      {:ok, env}
    else
      with {:ok, prepared} <- Kernel.prepare_direct_call_summaries(env, names) do
        partition = TotalityGraph.propose_partition(prepared, names)
        certificates = TotalityCertificate.propose_all(prepared, partition)
        Kernel.validate_scc_certificates(prepared, partition, certificates, names)
      end
    end
  end

  defp pending_definition?(env, name),
    do: match?(%{body: {:hole, _}}, Env.get_def(env, name))

  defp certifiable_names(env, names) do
    names
    |> Enum.filter(fn name ->
      if sealed_totality_boundary?(env, name) do
        false
      else
        case Env.get_def(env, name) do
          %{body: {:hole, _}} -> not Env.total?(env, name)
          %{body: body} when not is_nil(body) and not is_tuple(body) -> true
          %{body: {:extern, _}} -> false
          %{body: nil} -> false
          %{body: _body} -> true
          nil -> false
        end
      end
    end)
    |> Enum.uniq()
    |> Enum.sort()
  end

  defp first_required(members, names) do
    member_set = MapSet.new(members)
    Enum.find(names, List.first(members), &MapSet.member?(member_set, &1))
  end

  @doc """
  Attempt safe eager certification without discovering a global SCC.

  This is the declaration-time fast path. Like Agda before `termMutual`, it
  leaves a definition unchecked when an unsealed peer may still join its SCC.
  """
  @spec certify_available(ElabEnv.t(), atom()) :: ElabEnv.t()
  @spec certify_available(Env.t(), atom()) :: Env.t()
  def certify_available(%ElabEnv{} = env, name) do
    ElabEnv.merge_core(env, certify_available(ElabEnv.to_core(env), ElabEnv.resolve_key(env, env.defs, name)))
  end

  def certify_available(%Env{} = env, name) do
    name = Env.resolve_key(env, env.defs, name)

    with {:ok, prepared, names} <- prepare_available_slice(env, [name], MapSet.new()) do
      partition = TotalityGraph.propose_partition(prepared, names)
      certificates = TotalityCertificate.propose_all(prepared, partition)

      case Kernel.certify_sccs_lenient(prepared, partition, certificates) do
        {:ok, certified} -> certified
        {:error, _reason} -> env
      end
    else
      _ -> env
    end
  end

  @doc "Whether the component pipeline can certify `name` in the current environment."
  @spec provably_total?(any_env(), atom()) :: boolean()
  def provably_total?(%ElabEnv{} = env, name) do
    provably_total?(ElabEnv.to_core(env), ElabEnv.resolve_key(env, env.defs, name))
  end

  def provably_total?(%Env{} = env, name) do
    env |> certify_available(name) |> Env.total?(name)
  end

  defp prepare_available_slice(env, [], seen),
    do: {:ok, env, seen |> MapSet.to_list() |> Enum.sort()}

  defp prepare_available_slice(env, [name | rest], seen) do
    name = Env.resolve_key(env, env.defs, name)

    cond do
      MapSet.member?(seen, name) or sealed_totality_boundary?(env, name) ->
        prepare_available_slice(env, rest, seen)

      true ->
        case Env.get_def(env, name) do
          %{body: body} when is_tuple(body) and elem(body, 0) not in [:extern, :hole] ->
            with {:ok, prepared} <- Kernel.prepare_direct_call_summaries(env, [name]) do
              callees =
                prepared
                |> Env.direct_call_summary(name)
                |> Map.fetch!(:calls)
                |> Enum.map(& &1.callee)

              prepare_available_slice(
                prepared,
                rest ++ callees,
                MapSet.put(seen, name)
              )
            end

          %{body: {:extern, _}} ->
            prepare_available_slice(env, rest, seen)

          %{builtin_op: op} when not is_nil(op) ->
            prepare_available_slice(env, rest, seen)

          pending_or_missing ->
            {:error, {:incomplete_dependency_slice, name, pending_or_missing}}
        end
    end
  end

  defp sealed_totality_boundary?(env, name) do
    name = Env.resolve_key(env, env.defs, name)

    case Env.get_def(env, name) do
      %{builtin_op: op} when not is_nil(op) -> Env.total?(env, name)
      _definition -> Env.total?(env, name) and is_binary(Map.get(env.totality_component_of, name))
    end
  end

  @doc """
  Re-certify runtime defs that a *declaration-order* deferral left uncertified.

  The component pipeline deliberately defers a def with a still-
  `{:hole, "__pending__"}` callee, because that callee's onward calls are invisible
  and the SCC cannot be trusted (mutual-recursion soundness). The per-def
  `maybe_certify` in `Declarations` runs in declaration order, so a total function
  that calls a helper declared *below* it — `reverse` → `reverse_acc` — is certified
  while the helper is still pending and is deferred. `certify_type_level/1` only
  re-certifies functions reachable from a type position, so a runtime-only total
  function stays uncertified forever.

  This sweep runs once every body is present. It resubmits every uncertified,
  non-extern, non-builtin def with a real (non-pending) body to the kernel. It is a
  no-op for genuinely partial functions: the kernel replays their exact closure
  certificate and rejects them. One pass over the complete environment is exact.
  """
  @spec certify_deferred(ElabEnv.t()) :: ElabEnv.t()
  @spec certify_deferred(Env.t()) :: Env.t()
  def certify_deferred(%ElabEnv{} = env) do
    ElabEnv.merge_core(env, certify_deferred(ElabEnv.to_core(env)))
  end

  def certify_deferred(%Env{totality_certified: nil} = env), do: env

  def certify_deferred(%Env{defs: defs} = env) do
    names =
      defs
      |> Enum.flat_map(fn {name, def} ->
        cond do
          Env.total?(env, name) -> []
          is_nil(def.body) -> []
          match?(%{body: {:hole, _}}, def) -> []
          match?(%{body: {:extern, _}}, def) -> []
          not is_nil(Map.get(def, :builtin_op)) -> []
          true -> [name]
        end
      end)
      |> Enum.sort()

    case names do
      [] ->
        env

      _ ->
        with {:ok, prepared} <- Kernel.prepare_direct_call_summaries(env, names),
             safe_names = safe_certification_names(prepared, names) do
          case safe_names do
            [] ->
              env

            _ ->
              partition = TotalityGraph.propose_partition(prepared, safe_names)
              certificates = TotalityCertificate.propose_all(prepared, partition)

              case Kernel.certify_sccs_lenient(prepared, partition, certificates) do
                {:ok, certified} -> certified
                {:error, _} -> env
              end
          end
        else
          _ -> env
        end
    end
  end

  # Agda withholds a component whose call information is incomplete, but still
  # checks independent SCCs in the same mutual scheduling region. Compute the
  # reverse cone of every unsealed edge so one pending declaration does not
  # suppress unrelated certificates.
  defp safe_certification_names(env, names) do
    name_set = MapSet.new(names)

    calls =
      Map.new(names, fn name ->
        callees = env |> Env.direct_call_summary(name) |> Map.fetch!(:calls) |> Enum.map(& &1.callee)
        {name, callees}
      end)

    unsafe =
      Enum.reduce(calls, MapSet.new(), fn {caller, callees}, acc ->
        if Enum.any?(callees, fn callee ->
             not MapSet.member?(name_set, callee) and not sealed_boundary?(env, callee)
           end),
           do: MapSet.put(acc, caller),
           else: acc
      end)

    unsafe = close_unsafe_callers(calls, unsafe)
    Enum.reject(names, &MapSet.member?(unsafe, &1))
  end

  defp close_unsafe_callers(calls, unsafe) do
    expanded =
      Enum.reduce(calls, unsafe, fn {caller, callees}, acc ->
        if Enum.any?(callees, &MapSet.member?(unsafe, &1)),
          do: MapSet.put(acc, caller),
          else: acc
      end)

    if MapSet.equal?(expanded, unsafe), do: unsafe, else: close_unsafe_callers(calls, expanded)
  end

  defp sealed_boundary?(env, callee) do
    Env.total?(env, callee) or
      not is_nil(Env.builtin_op(env, callee)) or
      match?(%{body: {:extern, _}}, Env.get_def(env, callee))
  end

  # -- seeds: globals appearing in family/constructor type positions ----------

  defp seed_globals(%Env{} = env) do
    MapSet.new(family_ctor_seeds(env) ++ signature_seeds(env))
  end

  # Certification only seeds signature globals that resolve to a definition in `env`:
  # dangling type names in signatures (e.g. an undeclared `Widget` or `T`) are left for
  # `validate_owned_definitions` to report as `:unknown_global`, while `type_level_fns/1`
  # keeps the full structural reachability set.
  defp certification_seeds(%Env{} = env) do
    signature_defs =
      env
      |> signature_seeds()
      |> Enum.reject(&is_nil(Env.get_def(env, &1)))

    MapSet.new(family_ctor_seeds(env) ++ signature_defs)
  end

  defp family_ctor_seeds(%Env{families: families, ctors: ctors}) do
    from_families =
      families
      |> Map.values()
      |> Enum.flat_map(fn family ->
        tele_globals(family.params) ++ tele_globals(family.indices) ++ collect({:type, family.sort})
      end)

    from_ctors =
      ctors
      |> Map.values()
      |> Enum.flat_map(fn constructor ->
        tele_globals(constructor.args) ++
          Enum.flat_map(Map.get(constructor, :result_params, []), &collect/1) ++
          Enum.flat_map(constructor.result_indices, &collect/1)
      end)

    from_families ++ from_ctors
  end

  defp signature_seeds(%Env{defs: defs}) do
    Enum.flat_map(defs, fn {_name, definition} -> collect(definition.type) end)
  end

  defp tele_globals(tele), do: Enum.flat_map(tele, fn {_name, ty} -> collect(ty) end)

  # Transitive closure: a type-level function's callees are themselves type-level.
  defp close_unchecked(_env, [], acc), do: acc

  defp close_unchecked(env, [name | rest], acc) do
    case Env.get_def(env, name) do
      nil ->
        close_unchecked(env, rest, acc)

      %{body: body} ->
        fresh = body |> collect() |> Enum.reject(&MapSet.member?(acc, &1))
        close_unchecked(env, rest ++ fresh, Enum.reduce(fresh, acc, &MapSet.put(&2, &1)))
    end
  end

  # Certification is a proof obligation, so its dependency walk cannot use the
  # inspection helper's historical "missing means leaf" convention. Track the
  # first predecessor path while closing and fail before asking the kernel to
  # certify a caller whose body contains an unresolved global.
  defp checked_closure(%Env{} = env, roots) do
    roots = Enum.uniq(roots)
    queue = Enum.map(roots, &{&1, &1, [&1]})
    checked_closure(env, queue, MapSet.new(roots))
  end

  defp checked_closure(_env, [], seen), do: {:ok, seen}

  defp checked_closure(env, [{name, root, path} | rest], seen) do
    if sealed_totality_boundary?(env, name) do
      checked_closure(env, rest, seen)
    else
      case Env.get_def(env, name) do
        nil ->
          if legitimate_boundary?(env, name) do
            checked_closure(env, rest, seen)
          else
            {:error, {:totality_closure_unresolved, %{definition: name, root: root, closure_path: path}}}
          end

        %{body: body} ->
          fresh = body |> collect() |> Enum.reject(&MapSet.member?(seen, &1))
          next = Enum.map(fresh, &{&1, root, path ++ [&1]})
          checked_closure(env, rest ++ next, Enum.reduce(fresh, seen, &MapSet.put(&2, &1)))
      end
    end
  end

  defp legitimate_boundary?(env, name) do
    not is_nil(Env.builtin_op(env, name)) or not is_nil(Env.inline_hint(env, name))
  end

  # -- collect global names occurring in a Core term --------------------------

  defp collect({tag, _} = term) when tag in [:type, :level_value],
    do: Enum.flat_map(Cure.Core.Term.level_atoms(term), &collect/1)

  defp collect({:level_type}), do: []

  defp collect({:global, n}), do: [n]
  defp collect({:pi, _g, d, c}), do: collect(d) ++ collect(c)
  defp collect({:lam, _g, d, b}), do: collect(d) ++ collect(b)
  defp collect({:app, f, a}), do: collect(f) ++ collect(a)

  defp collect({:data, _n, ps, is}),
    do: Enum.flat_map(ps, &collect/1) ++ Enum.flat_map(is, &collect/1)

  defp collect({:ctor, _n, args}), do: Enum.flat_map(args, &collect/1)

  defp collect({:case, s, m, brs}),
    do: collect(s) ++ collect(m) ++ Enum.flat_map(brs, fn {_c, _ar, b} -> collect(b) end)

  defp collect({:let, _g, ty, value, body}),
    do: collect(ty) ++ collect(value) ++ collect(body)

  defp collect({:effect_type, inner}), do: collect(inner)
  defp collect({:effect_pure, value}), do: collect(value)
  defp collect({:effect_bind, effect, continuation}), do: collect(effect) ++ collect(continuation)

  # Fail closed, like `Validator.children/1` and `Certificate.walk_node/4`: descend into
  # every element of an unrecognized node that is itself a term-tuple or a list of them.
  # The catch-all used to answer `[]` — "no globals here" — for any shape this list does not
  # name, so a global reachable only through such a node never entered the closure and was
  # never submitted for certification. That is a totality hole, not a missed optimisation.
  # Genuine leaves (`{:var,_}`, `{:type,_}`, `{:int_lit,_}`) carry only atoms and integers
  # and yield nothing.
  defp collect(term) when is_tuple(term) do
    term
    |> Tuple.to_list()
    |> Enum.flat_map(fn
      child when is_tuple(child) -> collect(child)
      children when is_list(children) -> Enum.flat_map(children, &collect_child/1)
      _leaf -> []
    end)
  end

  defp collect(_), do: []

  defp collect_child(child) when is_tuple(child), do: collect(child)
  defp collect_child(_other), do: []
end
