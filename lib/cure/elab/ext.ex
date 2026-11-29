defmodule Cure.Elab.Ext do
  @moduledoc """
  Untrusted extensionality & structural constructor congruence solver (`by ext`).

  Every synthesized Core proof term is re-checked by `Cure.Core.Kernel` against
  the original expected goal (zero TCB changes).

  Resolution order for an equality goal `Equivalent(Carrier, lhs, rhs)`:
    1. Reflexivity (`Rewrite.mk_refl(lhs)`) when `lhs` and `rhs` are convertible.
    2. Structural constructor congruence when `lhs` and `rhs` share the same
       constructor `Ctor(a1, ..., an)` and `Ctor(b1, ..., bn)` — discharges
       each differing field pair from local equality hypotheses (forward or
       symmetric) or recursive `by ext`, transporting one field at a time via
       `Cure.Elab.Rewrite`.
    3. Registered `@ext` lemmas in `Env` whose conclusion head is `Equivalent`
       at `Carrier` — instantiates the leading `lhs`/`rhs` parameters and
       discharges each premise equality from local hypotheses, reflexivity, or
       recursive `by ext`.
  """

  alias Cure.Core.{Context, Env, Eval, Inductive, Kernel, Normalise, Quote}
  alias Cure.Elab.Rewrite

  @max_depth 6

  @doc "True when `meta` carries an `@ext` decorator."
  @spec ext_decorator?(keyword()) :: boolean()
  def ext_decorator?(meta) when is_list(meta) do
    case Keyword.get(meta, :decorator) do
      {:decorator, dm, _args} when is_list(dm) -> Keyword.get(dm, :name) == :ext
      _ -> false
    end
  end

  def ext_decorator?(_), do: false

  @doc "Validate an `@ext` declaration: no decorator arguments, conclusion must be `Equivalent`."
  @spec validate(keyword(), term(), Env.t()) :: :ok | {:error, term()}
  def validate(meta, type, env) do
    if ext_decorator?(meta) do
      with :ok <- validate_decorator_args(meta),
           :ok <- validate_conclusion(type, env) do
        :ok
      end
    else
      :ok
    end
  end

  defp validate_decorator_args(meta) do
    case Keyword.get(meta, :decorator) do
      {:decorator, _dm, []} -> :ok
      _ -> {:error, {:invalid_ext_lemma, Keyword.get(meta, :name), :unexpected_arguments}}
    end
  end

  defp validate_conclusion({:pi, _g, _dom, cod}, env), do: validate_conclusion(cod, env)

  defp validate_conclusion({:data, fam, _params, [_lhs, _rhs]}, env) do
    if fam == Inductive.builtin(env, :eq),
      do: :ok,
      else: {:error, {:invalid_ext_lemma, :not_equality}}
  end

  defp validate_conclusion(_other, _env), do: {:error, {:invalid_ext_lemma, :not_equality}}

  @doc "Attempt to close an equality goal `expected` by extensionality."
  @spec solve(term(), Context.t(), Env.t()) :: {:ok, term()} | {:error, term()}
  def solve(expected, ctx, env) do
    case do_solve(expected, ctx, env, @max_depth) do
      {:ok, proof} -> {:ok, proof}
      :unknown -> {:error, :ext_no_proof}
    end
  end

  defp do_solve(_expected, _ctx, _env, depth) when depth <= 0, do: :unknown

  defp do_solve(expected, ctx, env, depth) do
    norm_expected = Normalise.whnf(ctx, expected)

    with {:ok, _eq_fam, _level, carrier, lhs, rhs} <- split_eq(norm_expected, env) do
      local_eqs = collect_local_eqs(ctx, env)

      try_direct(lhs, rhs, expected, local_eqs, ctx) ||
        try_ctor_congruence(carrier, lhs, rhs, expected, local_eqs, ctx, env, depth) ||
        try_ext_lemmas(carrier, lhs, rhs, expected, local_eqs, ctx, env, depth) ||
        :unknown
    else
      _ -> :unknown
    end
  end

  # -- Strategy 1: reflexivity or direct local hypothesis ---------------------

  defp try_direct(lhs, rhs, expected, local_eqs, ctx) do
    refl = Rewrite.mk_refl(lhs)

    if checked?(refl, expected, ctx) do
      {:ok, refl}
    else
      find_local_eq(lhs, rhs, expected, local_eqs, ctx)
    end
  end

  defp find_local_eq(_lhs, _rhs, expected, local_eqs, ctx) do
    Enum.find_value(local_eqs, fn {proof, ty, a, _b} ->
      if checked?(proof, expected, ctx) do
        {:ok, proof}
      else
        {:ok, sym_proof} = Rewrite.symmetry_proof(proof, ty, a)
        if checked?(sym_proof, expected, ctx), do: {:ok, sym_proof}, else: nil
      end
    end)
  end

  # -- Strategy 2: structural constructor congruence --------------------------

  defp try_ctor_congruence(carrier, lhs, rhs, expected, local_eqs, ctx, env, depth) do
    norm_lhs = Normalise.whnf(ctx, lhs)
    norm_rhs = Normalise.whnf(ctx, rhs)

    case {norm_lhs, norm_rhs} do
      {{:ctor, c1, args1}, {:ctor, c2, args2}}
      when c1 == c2 and length(args1) == length(args2) ->
        ctor_congruence_step(c1, carrier, args1, args2, expected, local_eqs, ctx, env, depth)

      _ ->
        nil
    end
  end

  defp ctor_congruence_step(ctor_name, _carrier, args1, args2, expected, _local_eqs, ctx, env, depth) do
    # Build a chain of single-field transports from `Ctor(args1)` to `Ctor(args2)`.
    # Start with `current_goal = Equivalent(carrier, Ctor(args1), Ctor(args2))`
    # and rewrite each differing field on the LHS to match the RHS, ending at
    # `Equivalent(carrier, Ctor(args2), Ctor(args2))` which closes by `reflexive`.
    initial_goal = expected

    result =
      args1
      |> Enum.zip(args2)
      |> Enum.with_index()
      |> Enum.reduce_while({:ok, initial_goal, []}, fn {{a, b}, idx}, {:ok, cur_goal, builders} ->
        if a == b do
          {:cont, {:ok, cur_goal, builders}}
        else
          with {:ok, field_ty} <- infer_term_type(a, ctx),
               field_eq = Rewrite.mk_eq(field_ty, a, b),
               {:ok, field_proof} <- do_solve(field_eq, ctx, env, depth - 1),
               {:ok, build, next_goal} <-
                 transport_ctor_field(field_proof, field_ty, a, b, cur_goal, ctor_name, idx) do
            {:cont, {:ok, next_goal, [build | builders]}}
          else
            _ -> {:halt, :error}
          end
        end
      end)

    with {:ok, _final_goal, builders} <- result do
      base = Rewrite.mk_refl({:ctor, ctor_name, args2})
      proof = Enum.reduce(builders, base, fn build, acc -> build.(acc) end)
      if checked?(proof, expected, ctx), do: {:ok, proof}, else: nil
    else
      _ -> nil
    end
  end

  defp transport_ctor_field(field_proof, field_ty, a, b, cur_goal, _ctor_name, _idx) do
    case Rewrite.directed_plan(field_proof, field_ty, a, b, cur_goal, :forward, {:conv, :lhs}) do
      {:ok, build, next_goal, _occs} ->
        {:ok, build, next_goal}

      {:error, {:ambiguous_occurrence, [first | _]}} ->
        case Rewrite.directed_plan(field_proof, field_ty, a, b, cur_goal, :forward, first.number) do
          {:ok, build, next_goal, _occs} -> {:ok, build, next_goal}
          _ -> :error
        end

      _ ->
        :error
    end
  end

  # -- Strategy 3: registered `@ext` lemmas -----------------------------------

  defp try_ext_lemmas(carrier, lhs, rhs, expected, _local_eqs, ctx, env, depth) do
    eq_fam = Inductive.builtin(env, :eq)

    env
    |> Env.lemmas(eq_fam)
    |> Enum.filter(&Map.get(&1, :ext, false))
    |> Enum.find_value(fn entry ->
      try_apply_ext_lemma(entry, carrier, lhs, rhs, expected, ctx, env, depth)
    end)
  end

  defp try_apply_ext_lemma(entry, carrier, lhs, rhs, expected, ctx, env, depth) do
    with {:ok, {domains, codomain}} <- split_pi(entry.type),
         {:ok, _eq_fam, _level, lemma_carrier, _l, _r} <- split_eq(codomain, env),
         true <- same_carrier_head?(lemma_carrier, carrier) do
      # Match leading carrier-typed parameters to `lhs` and `rhs`, then solve
      # each remaining premise equality via recursive `do_solve`.
      case instantiate_ext_premises(domains, lhs, rhs, {:global, entry.name}, [], ctx, env, depth) do
        {:ok, app_term} ->
          if checked?(app_term, expected, ctx), do: {:ok, app_term}, else: nil

        :error ->
          nil
      end
    else
      _ -> nil
    end
  end

  defp instantiate_ext_premises([], _lhs, _rhs, acc, _subs, _ctx, _env, _depth), do: {:ok, acc}

  defp instantiate_ext_premises(
         [{_g, dom} | rest],
         lhs,
         rhs,
         acc,
         subs,
         ctx,
         env,
         depth
       ) do
    inst_dom = substitute_all(dom, subs, ctx)

    cond do
      length(subs) == 0 and checked?(lhs, inst_dom, ctx) ->
        instantiate_ext_premises(rest, lhs, rhs, {:app, acc, lhs}, [lhs | subs], ctx, env, depth)

      length(subs) == 1 and checked?(rhs, inst_dom, ctx) ->
        instantiate_ext_premises(rest, lhs, rhs, {:app, acc, rhs}, [rhs | subs], ctx, env, depth)

      true ->
        case do_solve(inst_dom, ctx, env, depth - 1) do
          {:ok, premise_proof} ->
            instantiate_ext_premises(
              rest,
              lhs,
              rhs,
              {:app, acc, premise_proof},
              [premise_proof | subs],
              ctx,
              env,
              depth
            )

          :unknown ->
            :error
        end
    end
  end

  defp substitute_all(term, [], _ctx), do: term

  defp substitute_all(term, subs, ctx) do
    ctx_env = Context.env(ctx)
    sub_vals = Enum.map(subs, &Eval.eval(&1, ctx_env))
    Quote.reify(Eval.eval(term, sub_vals), Context.length(ctx), Context.signature(ctx))
  end

  # -- Helpers ----------------------------------------------------------------

  defp split_eq({:data, fam, [level, carrier], [lhs, rhs]}, env) do
    if fam == Inductive.builtin(env, :eq),
      do: {:ok, fam, level, carrier, lhs, rhs},
      else: :error
  end

  defp split_eq({:data, fam, [carrier], [lhs, rhs]}, env) do
    if fam == Inductive.builtin(env, :eq),
      do: {:ok, fam, {:level_value, Cure.Core.UniverseLevel.zero()}, carrier, lhs, rhs},
      else: :error
  end

  defp split_eq(_, _), do: :error

  defp split_pi(type), do: do_split_pi(type, [])
  defp do_split_pi({:pi, g, dom, cod}, acc), do: do_split_pi(cod, [{g, dom} | acc])
  defp do_split_pi(cod, acc), do: {:ok, {Enum.reverse(acc), cod}}

  defp same_carrier_head?({:data, f1, _, _}, {:data, f2, _, _}), do: f1 == f2
  defp same_carrier_head?(t1, t2), do: t1 == t2

  defp collect_local_eqs(ctx, env) do
    depth = Context.length(ctx)
    sig = Context.signature(ctx)

    ctx.types
    |> Enum.with_index()
    |> Enum.flat_map(fn {type_val, idx} ->
      reified = Quote.reify(type_val, depth, sig)

      case split_eq(Normalise.whnf(ctx, reified), env) do
        {:ok, _fam, _level, ty, a, b} -> [{{:var, idx}, ty, a, b}]
        :error -> []
      end
    end)
  end

  defp infer_term_type(term, ctx) do
    case Kernel.infer(ctx, term) do
      {:ok, ty_val} ->
        {:ok, Quote.reify(ty_val, Context.length(ctx), Context.signature(ctx))}

      _ ->
        :error
    end
  end

  defp checked?(term, expected, ctx) do
    Kernel.check(ctx, term, Eval.eval(expected, Context.env(ctx))) == :ok
  end
end
