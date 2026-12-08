defmodule Cure.Elab.FarkasSoundnessTest do
  use ExUnit.Case, async: false

  alias Cure.Core.Kernel
  alias Cure.Elab.Program

  test "Std.Proof.LinearArithmetic.Semantics certifies Farkas unsat and refutation-to-proof theorems" do
    source = """
    mod FarkasSoundnessCheck
      use Std.Nat
      use Std.Int
      use Std.List
      use Std.Decision
      use Std.Equivalent
      use Std.Proof.IntMath
      use Std.Proof.IntOrder
      use Std.Proof.LinearArithmetic
      use Std.Proof.LinearArithmetic.Semantics

      ## Demonstrate end-to-end Farkas unsatisfiability: any holding affine system
      ## whose nonnegative weighted fold yields all-zero coefficients and a
      ## negative constant is contradictory (`Empty`).
      @total true
      fn farkas_one_var_unsat(
        x: Int,
        h1: IsLessThanOrEqual(dot(Cons(int_one(), Nil()), Cons(x, Nil())), int_zero()),
        h2: IsLessThanOrEqual(dot(Cons(int_negative_one(), Nil()), Cons(x, Nil())), int_negative_one()),
        fold: WeightedAffineFold(
          Cons(Cons(int_one(), Nil()), Cons(Cons(int_negative_one(), Nil()), Nil())),
          Cons(int_zero(), Cons(int_negative_one(), Nil())),
          Cons(S(Z()), Cons(S(Z()), Nil())),
          Cons(int_zero(), Nil()),
          int_negative_one(),
          Cons(x, Nil())
        )
      ) -> Empty =
        have z0 : ZeroCoefficientsAt(Cons(int_zero(), Nil()), Cons(x, Nil())) =
          ZeroAtCons(ZeroAtEmpty())
        have holds : AllAffineFormsHold(
          Cons(Cons(int_one(), Nil()), Cons(Cons(int_negative_one(), Nil()), Nil())),
          Cons(int_zero(), Cons(int_negative_one(), Nil())),
          Cons(x, Nil())
        ) = AllAffineCons(h1, AllAffineCons(h2, AllAffineEmpty()))
        farkas_fold_unsat(
          Cons(int_zero(), Nil()), int_negative_one(), Cons(x, Nil()),
          fold, holds, z0,
          StrictlyBelow(Confirmed()))

      ## Use farkas_refute_to_le, farkas_refute_to_lt, and farkas_refute_to_eq
      ## to close integer order and equality goals from refutations.
      @total true
      fn impossible_one_le_zero(h: IsLessThanOrEqual(FromNat(S(Z())), FromNat(Z()))) -> Empty =
        match h
          AtMost(ev) -> true_is_not_false(ev)

      @total true
      fn refute_zero_lt_one() -> IsLessThan(FromNat(Z()), FromNat(S(Z()))) =
        farkas_refute_to_lt(FromNat(Z()), FromNat(S(Z())), impossible_one_le_zero)

      @total true
      fn antisym_example(
        a: Int, b: Int,
        ab: IsLessThanOrEqual(a, b),
        ba: IsLessThanOrEqual(b, a)
      ) -> Equivalent(Int, a, b) =
        le_int_antisymmetric(a, b, ab, ba)

      @total true
      fn strict_to_pred_example(
        a: Int, b: Int,
        ab: IsLessThan(a, b)
      ) -> IsLessThanOrEqual(a, pred_int(b)) =
        is_less_than_to_le_pred(a, b, ab)
    end
    """

    assert {:ok, env} = Program.elaborate(source)

    for name <- [
          :"Std.Proof.LinearArithmetic.Semantics#farkas_contradiction_is_empty",
          :"Std.Proof.LinearArithmetic.Semantics#farkas_fold_unsat",
          :"Std.Proof.LinearArithmetic.Semantics#farkas_refute_to_le",
          :"Std.Proof.LinearArithmetic.Semantics#farkas_refute_to_lt",
          :"Std.Proof.LinearArithmetic.Semantics#le_int_antisymmetric",
          :"Std.Proof.LinearArithmetic.Semantics#farkas_refute_to_eq",
          :"Std.Proof.LinearArithmetic.Semantics#is_less_than_to_le_pred",
          :"FarkasSoundnessCheck#farkas_one_var_unsat",
          :"FarkasSoundnessCheck#refute_zero_lt_one",
          :"FarkasSoundnessCheck#antisym_example",
          :"FarkasSoundnessCheck#strict_to_pred_example"
        ] do
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), name), "kernel check failed for #{inspect(name)}"
    end
  end
end
