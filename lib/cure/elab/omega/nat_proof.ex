defmodule Cure.Elab.Omega.NatProof do
  @moduledoc """
  Bounded, kernel-checked reconstruction of `Std.Proof.Math` natural-number
  order goals (`IsLessThanOrEqual` and `IsLessThan`) for `by omega`.

  Supports:
    * direct local hypotheses;
    * closed and semi-closed `Nat` comparisons (`Z <= n`, `Z < S(n)`,
      `S(a) <= S(b)` / `S(a) < S(b)` peeling, concrete `Nat` literals);
    * reflexivity (`n <= n`);
    * transitive chains through local `IsLessThanOrEqual` hypotheses;
    * additive monotonicity (`plus(k, a) <= plus(k, b)` and
      `plus(k, a) < plus(k, b)`).

  Every reconstructed Core term is checked by `Cure.Core.Kernel` against the
  original goal; non-provable or out-of-fragment goals return `:unknown`.
  """

  alias Cure.Core.{Context, Eval, Kernel, Normalise, Quote}
  alias Cure.Elab.Env

  @nat_le :"Std.Proof.Math#IsLessThanOrEqual"
  @nat_lt :"Std.Proof.Math#IsLessThan"
  @zero_le :"Std.Proof.Math#ZeroIsLessThanOrEqual"
  @succ_le :"Std.Proof.Math#SuccessorsAreLessThanOrEqual"
  @zero_lt :"Std.Proof.Math#ZeroIsLessThanSuccessor"
  @succ_lt :"Std.Proof.Math#SuccessorsAreLessThan"

  @le_refl :"Std.Proof.Math#less_than_or_equal_is_reflexive"
  @le_trans :"Std.Proof.Math#less_than_or_equal_is_transitive"
  @le_add :"Std.Proof.Math#adding_the_same_number_preserves_less_than_or_equal"
  @lt_add :"Std.Proof.Math#adding_the_same_number_preserves_less_than"

  @zero :"Std.Nat#Z"
  @succ :"Std.Nat#S"
  @plus :"Std.Nat#plus"

  @depth 16
  @max_locals 128
  @budget 512

  @doc "True when `expected` normalizes to a `Std.Proof.Math` `Nat` order goal."
  @spec nat_order_goal?(term(), Context.t()) :: boolean()
  def nat_order_goal?(expected, ctx), do: match?({:ok, _, _, _}, comparison(expected, ctx))

  @doc "Attempt to reconstruct kernel-checked `Std.Proof.Math` order evidence."
  @spec solve(term(), Context.t(), Env.t()) :: {:ok, term()} | :unknown
  def solve(expected, ctx, env) do
    with {:ok, kind, left, right} <- comparison(expected, ctx) do
      facts = local_facts(ctx)
      {result, _remaining} = prove(kind, left, right, facts, ctx, env, @depth, @budget)

      case result do
        {:ok, evidence} -> checked(evidence, expected, ctx)
        :unknown -> :unknown
      end
    else
      _ -> :unknown
    end
  end

  # -- Goal & hypothesis extraction -------------------------------------------

  defp comparison(term, ctx) do
    case unwrap(term) do
      {:ok, _, _, _} = ok ->
        ok

      :error ->
        ctx
        |> Normalise.whnf(term, delta: :certified, fuel: 256)
        |> unwrap()
    end
  end

  defp unwrap({:data, @nat_le, [], [left, right]}), do: {:ok, :le, left, right}
  defp unwrap({:data, @nat_lt, [], [left, right]}), do: {:ok, :lt, left, right}
  defp unwrap(_), do: :error

  defp goal_term(:le, left, right), do: {:data, @nat_le, [], [left, right]}
  defp goal_term(:lt, left, right), do: {:data, @nat_lt, [], [left, right]}

  defp local_facts(ctx) do
    ctx.types
    |> Enum.with_index()
    |> Enum.take(@max_locals)
    |> Enum.flat_map(fn {type, index} ->
      reified = Quote.reify(type, Context.length(ctx), Context.signature(ctx))

      with {:ok, kind, left, right} <- comparison(reified, ctx),
           {:ok, evidence} <- checked({:var, index}, reified, ctx) do
        [{kind, left, right, evidence}]
      else
        _ -> []
      end
    end)
  end

  # -- Bounded proof search ---------------------------------------------------

  defp prove(_kind, _left, _right, _facts, _ctx, _env, depth, budget)
       when depth <= 0 or budget <= 0,
       do: {:unknown, budget}

  defp prove(kind, left, right, facts, ctx, env, depth, budget) do
    goal = goal_term(kind, left, right)

    case direct_fact(kind, left, right, facts, ctx) do
      {:ok, _} = ok ->
        {ok, budget - 1}

      :unknown ->
        case base_rule(kind, left, right, goal, ctx, env) do
          {:ok, _} = ok ->
            {ok, budget - 1}

          :unknown ->
            structural(kind, left, right, facts, ctx, env, depth, budget)
        end
    end
  end

  defp direct_fact(kind, left, right, facts, ctx) do
    goal = goal_term(kind, left, right)

    Enum.find_value(facts, :unknown, fn
      {^kind, _a, _b, evidence} ->
        case checked(evidence, goal, ctx) do
          {:ok, _} = ok -> ok
          :unknown -> nil
        end

      _ ->
        nil
    end)
  end

  defp base_rule(:le, left, right, goal, ctx, env) do
    cond do
      zero_term?(left) ->
        checked({:ctor, @zero_le, [right]}, goal, ctx)

      Map.has_key?(env.defs, @le_refl) ->
        checked({:app, {:global, @le_refl}, left}, goal, ctx)

      true ->
        :unknown
    end
  end

  defp base_rule(:lt, left, right, goal, ctx, _env) do
    with true <- zero_term?(left),
         {:ok, pred} <- succ_pred(right) do
      checked({:ctor, @zero_lt, [pred]}, goal, ctx)
    else
      _ -> :unknown
    end
  end

  defp structural(kind, left, right, facts, ctx, env, depth, budget) do
    with {:ok, l_pred} <- succ_pred(left),
         {:ok, r_pred} <- succ_pred(right),
         {{:ok, inner}, budget} <- prove(kind, l_pred, r_pred, facts, ctx, env, depth - 1, budget - 1) do
      ctor = if kind == :le, do: @succ_le, else: @succ_lt
      {checked({:ctor, ctor, [l_pred, r_pred, inner]}, goal_term(kind, left, right), ctx), budget}
    else
      {:unknown, budget} ->
        try_plus_or_path(kind, left, right, facts, ctx, env, depth, budget)

      _ ->
        try_plus_or_path(kind, left, right, facts, ctx, env, depth, budget)
    end
  end

  defp try_plus_or_path(kind, left, right, facts, ctx, env, depth, budget) do
    case {plus_parts(left), plus_parts(right)} do
      {{:ok, k, a}, {:ok, k, b}} ->
        lemma_key = if kind == :le, do: @le_add, else: @lt_add

        with true <- Map.has_key?(env.defs, lemma_key),
             {{:ok, inner}, budget} <- prove(kind, a, b, facts, ctx, env, depth - 1, budget - 1) do
          evidence = app_spine({:global, lemma_key}, [k, a, b, inner])
          {checked(evidence, goal_term(kind, left, right), ctx), budget}
        else
          {:unknown, budget} -> try_trans_path(kind, left, right, facts, ctx, env, depth, budget)
          _ -> try_trans_path(kind, left, right, facts, ctx, env, depth, budget)
        end

      _ ->
        try_trans_path(kind, left, right, facts, ctx, env, depth, budget)
    end
  end

  defp try_trans_path(:le, left, right, facts, ctx, env, depth, budget) do
    if Map.has_key?(env.defs, @le_trans) do
      path(left, right, facts, ctx, env, depth, budget, [])
    else
      {:unknown, budget}
    end
  end

  defp try_trans_path(:lt, _left, _right, _facts, _ctx, _env, _depth, budget), do: {:unknown, budget}

  defp path(_left, _right, _facts, _ctx, _env, depth, budget, _seen)
       when depth <= 0 or budget <= 0,
       do: {:unknown, budget}

  defp path(left, right, facts, ctx, env, depth, budget, seen) do
    if left in seen do
      {:unknown, budget}
    else
      Enum.reduce_while(facts, {:unknown, budget}, fn
        _, {_res, rem} when rem <= 0 ->
          {:halt, {:unknown, rem}}

        {:le, ^left, ^right, evidence}, {_res, rem} ->
          {:halt, {checked(evidence, goal_term(:le, left, right), ctx), rem - 1}}

        {:le, ^left, middle, first}, {_res, rem} ->
          case path(middle, right, facts, ctx, env, depth - 1, rem - 1, [left | seen]) do
            {{:ok, second}, rem} ->
              evidence = app_spine({:global, @le_trans}, [left, middle, right, first, second])

              case checked(evidence, goal_term(:le, left, right), ctx) do
                {:ok, _} = ok -> {:halt, {ok, rem - 1}}
                :unknown -> {:cont, {:unknown, rem - 1}}
              end

            other ->
              {:cont, other}
          end

        _, acc ->
          {:cont, acc}
      end)
    end
  end

  # -- Term helpers -----------------------------------------------------------

  defp zero_term?({:ctor, @zero, []}), do: true
  defp zero_term?({:nat_lit, 0}), do: true
  defp zero_term?(_), do: false

  defp succ_pred({:ctor, @succ, [pred]}), do: {:ok, pred}
  defp succ_pred({:nat_lit, n}) when is_integer(n) and n > 0, do: {:ok, {:nat_lit, n - 1}}
  defp succ_pred(_), do: :error

  defp plus_parts({:app, {:app, {:global, @plus}, a}, b}), do: {:ok, a, b}
  defp plus_parts(_), do: :error

  defp app_spine(head, args), do: Enum.reduce(args, head, fn arg, acc -> {:app, acc, arg} end)

  defp checked(evidence, expected, ctx) do
    case Kernel.check(ctx, evidence, Eval.eval(expected, Context.env(ctx))) do
      :ok -> {:ok, evidence}
      {:error, _} -> :unknown
    end
  end
end
