defmodule Cure.Core.M5aNormalizationPolicyTest do
  @moduledoc """
  Cross-checks `Cure.Core.Normalise` operational policy behaviors against the
  Agda M5a theorems proved in `proof/Core/NormalizationPolicy.agda`:
  `delta: :none` vs `:certified`, builtin op folding (`+`, `/ 0` stuck),
  and bounded fuel exhaustion.
  """
  use ExUnit.Case, async: true

  alias Cure.Core.{Builtins, Context, Env, Normalise}

  test "delta: :none refuses certified unfolding while :certified unfolds" do
    env =
      Env.empty()
      |> Env.add_def(:"M#c", {:int_type}, {:int_lit, 42})
      |> Env.certify(:"M#c")

    ctx = Context.empty(env)

    assert Normalise.nf(ctx, {:global, :"M#c"}, delta: :none) == {:global, :"M#c"}
    assert Normalise.nf(ctx, {:global, :"M#c"}, delta: :certified) == {:int_lit, 42}
  end

  test "saturated builtin op folds while division by zero stays stuck" do
    ctx = Context.empty(Builtins.seed(Env.empty()))

    add_term = {:app, {:app, {:global, :int_add}, {:int_lit, 2}}, {:int_lit, 3}}
    assert Normalise.nf(ctx, add_term, delta: :certified) == {:int_lit, 5}

    div_zero = {:app, {:app, {:global, :int_div}, {:int_lit, 5}}, {:int_lit, 0}}
    assert Normalise.nf(ctx, div_zero, delta: :certified) == div_zero
  end

  test "bounded delta fuel exhausts after spending its budget" do
    env =
      Env.empty()
      |> Env.add_def(:"M#c2", {:int_type}, {:int_lit, 42})
      |> Env.add_def(:"M#c1", {:int_type}, {:global, :"M#c2"})
      |> Env.certify(:"M#c2")
      |> Env.certify(:"M#c1")

    ctx = Context.empty(env)

    # fuel: 1 spends 1 on M#c1 -> M#c2, then exhausts before unfolding M#c2
    assert Normalise.nf(ctx, {:global, :"M#c1"}, delta: :certified, fuel: 1) == :fuel_exhausted

    # fuel: 2 unfolds both steps to 42
    assert Normalise.nf(ctx, {:global, :"M#c1"}, delta: :certified, fuel: 2) ==
             {:int_lit, 42}
  end
end
