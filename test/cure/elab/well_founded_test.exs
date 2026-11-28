defmodule Cure.Elab.WellFoundedTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler

  describe "Std.Proof.WellFounded (Acc & certified well-founded recursion)" do
    test "certifies non-structural recursion (halving / log-like step counter) as @total true" do
      source = """
      mod WellFoundedTest.Halve
        use Std.Nat
        use Std.Proof.Math
        use Std.Proof.WellFounded

        ## Structural predecessor-by-two step used to prove `halve(S(k)) < S(k)`.
        fn halve(n: Nat) -> Nat = match n
          Z() -> Z()
          S(Z()) -> Z()
          S(S(k)) -> S(halve(k))

        fn halve_le(n: Nat) -> IsLessThanOrEqual(halve(n), n) = match n
          Z() -> ZeroIsLessThanOrEqual()
          S(Z()) -> ZeroIsLessThanOrEqual()
          S(S(k)) -> SuccessorsAreLessThanOrEqual(le_weaken(halve_le(k)))

        fn le_weaken({a: Nat}, {b: Nat}, p: IsLessThanOrEqual(a, b)) -> IsLessThanOrEqual(a, S(b)) = match p
          ZeroIsLessThanOrEqual() -> ZeroIsLessThanOrEqual()
          SuccessorsAreLessThanOrEqual(inner) -> SuccessorsAreLessThanOrEqual(le_weaken(inner))

        fn le_implies_lt_succ({a: Nat}, {b: Nat}, p: IsLessThanOrEqual(a, b)) -> IsLessThan(a, S(b)) = match p
          ZeroIsLessThanOrEqual() -> ZeroIsLessThanSuccessor()
          SuccessorsAreLessThanOrEqual(inner) -> SuccessorsAreLessThan(le_implies_lt_succ(inner))

        fn halve_lt_succ(k: Nat) -> IsLessThan(halve(S(k)), S(k)) = match k
          Z() -> ZeroIsLessThanSuccessor()
          S(m) -> SuccessorsAreLessThan(le_implies_lt_succ(halve_le(m)))

        fn log2_zero(_recurse: (m: Nat) -> (IsLessThan(m, Z)) -> Nat) -> Nat = Z()

        fn log2_succ(k: Nat, recurse: (m: Nat) -> (IsLessThan(m, S(k))) -> Nat) -> Nat =
          S(recurse(halve(S(k)), halve_lt_succ(k)))

        fn log2_step(cur: Nat) -> ((m: Nat) -> (IsLessThan(m, cur)) -> Nat) -> Nat = match cur
          Z() -> log2_zero
          S(k) -> log2_succ(k)

        ## Certified non-structural function: counts halving steps to zero via `nat_wf_rec`.
        @total true
        fn log2_steps(n: Nat) -> Nat = nat_wf_rec(log2_step, n)
      end
      """

      assert {:ok, mod} = Compiler.compile_and_load(source)
      # log2_steps(0) = 0, log2_steps(1) = 1, log2_steps(2) = 2, log2_steps(4) = 3
      assert 0 == mod.log2_steps(0)
      assert 1 == mod.log2_steps(1)
      assert 2 == mod.log2_steps(2)
      assert 3 == mod.log2_steps(4)
    end
  end
end
