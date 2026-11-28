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

    test "certifies measure_wf_rec over a custom ADT measured into Nat" do
      source = """
      mod WellFoundedTest.MeasurePair
        use Std.Nat
        use Std.Proof.Math
        use Std.Proof.WellFounded

        type NatPair = Pair(Nat, Nat)

        @reducible
        fn pair_sum(p: NatPair) -> Nat = match p
          Pair(a, b) -> plus(a, b)

        fn le_refl_lt_succ(n: Nat) -> IsLessThan(n, S(n)) = match n
          Z() -> ZeroIsLessThanSuccessor()
          S(k) -> SuccessorsAreLessThan(le_refl_lt_succ(k))

        fn pair_step_left(
          a: Nat,
          b: Nat,
          recurse: (y: NatPair) -> (IsLessThan(pair_sum(y), pair_sum(Pair(S(a), b)))) -> Nat
        ) -> Nat =
          S(recurse(Pair(a, b), le_refl_lt_succ(plus(a, b))))

        fn pair_step_zero(
          b: Nat,
          _recurse: (y: NatPair) -> (IsLessThan(pair_sum(y), pair_sum(Pair(Z(), b)))) -> Nat
        ) -> Nat = b

        fn pair_step_first(a: Nat) -> (b: Nat) -> ((y: NatPair) -> (IsLessThan(pair_sum(y), pair_sum(Pair(a, b)))) -> Nat) -> Nat = match a
          Z() -> pair_step_zero
          S(k) -> pair_step_left(k)

        fn pair_step(p: NatPair) -> ((y: NatPair) -> (IsLessThan(pair_sum(y), pair_sum(p))) -> Nat) -> Nat = match p
          Pair(a, b) -> pair_step_first(a, b)

        ## Certified non-structural recursion on `NatPair` via `measure_wf_rec(pair_sum, ...)`.
        @total true
        fn sum_via_measure(p: NatPair) -> Nat = measure_wf_rec(pair_sum, pair_step, p)
      end
      """

      assert {:ok, mod} = Compiler.compile_and_load(source)
      assert 5 == mod.sum_via_measure({:Pair, 2, 3})
      assert 0 == mod.sum_via_measure({:Pair, 0, 0})
    end
  end

  describe "surface termination_by / decreasing_by sugar" do
    test "desugars termination_by n + decreasing_by lemma to certified @total true nat_wf_rec" do
      source = """
      mod WellFoundedTest.TerminationByNat
        use Std.Nat
        use Std.Proof.Math
        use Std.Proof.WellFounded

        fn halve(n: Nat) -> Nat = match n
          Z() -> Z()
          S(Z()) -> Z()
          S(S(k)) -> S(halve(k))

        fn le_weaken({a: Nat}, {b: Nat}, p: IsLessThanOrEqual(a, b)) -> IsLessThanOrEqual(a, S(b)) = match p
          ZeroIsLessThanOrEqual() -> ZeroIsLessThanOrEqual()
          SuccessorsAreLessThanOrEqual(inner) -> SuccessorsAreLessThanOrEqual(le_weaken(inner))

        fn halve_le(n: Nat) -> IsLessThanOrEqual(halve(n), n) = match n
          Z() -> ZeroIsLessThanOrEqual()
          S(Z()) -> ZeroIsLessThanOrEqual()
          S(S(k)) -> SuccessorsAreLessThanOrEqual(le_weaken(halve_le(k)))

        fn le_implies_lt_succ({a: Nat}, {b: Nat}, p: IsLessThanOrEqual(a, b)) -> IsLessThan(a, S(b)) = match p
          ZeroIsLessThanOrEqual() -> ZeroIsLessThanSuccessor()
          SuccessorsAreLessThanOrEqual(inner) -> SuccessorsAreLessThan(le_implies_lt_succ(inner))

        fn halve_lt_succ(k: Nat) -> IsLessThan(halve(S(k)), S(k)) = match k
          Z() -> ZeroIsLessThanSuccessor()
          S(m) -> SuccessorsAreLessThan(le_implies_lt_succ(halve_le(m)))

        @total true
        fn log2_steps(n: Nat) -> Nat = match n
          Z() -> Z()
          S(k) -> S(log2_steps(halve(S(k))))
        termination_by n
        decreasing_by halve_lt_succ(k)
      end
      """

      assert {:ok, mod} = Compiler.compile_and_load(source)
      assert 0 == mod.log2_steps(0)
      assert 1 == mod.log2_steps(1)
      assert 2 == mod.log2_steps(2)
      assert 3 == mod.log2_steps(4)
    end

    test "desugars termination_by n without decreasing_by using default by omega" do
      source = """
      mod WellFoundedTest.TerminationByDefaultOmega
        use Std.Nat
        use Std.Proof.Math
        use Std.Proof.WellFounded

        @total true
        fn collapse_to_one(n: Nat) -> Nat = match n
          Z() -> Z()
          S(_) -> S(collapse_to_one(Z()))
        termination_by n
      end
      """

      assert {:ok, mod} = Compiler.compile_and_load(source)
      assert 0 == mod.collapse_to_one(0)
      assert 1 == mod.collapse_to_one(1)
      assert 1 == mod.collapse_to_one(5)
    end

    test "desugars termination_by measure_fn(p) over a custom ADT" do
      source = """
      mod WellFoundedTest.TerminationByMeasure
        use Std.Nat
        use Std.Proof.Math
        use Std.Proof.WellFounded

        type NatPair = Pair(Nat, Nat)

        @reducible
        fn pair_sum(p: NatPair) -> Nat = match p
          Pair(a, b) -> plus(a, b)

        fn lt_succ_self(n: Nat) -> IsLessThan(n, S(n)) = match n
          Z() -> ZeroIsLessThanSuccessor()
          S(k) -> SuccessorsAreLessThan(lt_succ_self(k))

        @total true
        fn sum_pair(p: NatPair) -> Nat = match p
          Pair(a, b) -> match a
            Z() -> b
            S(k) -> S(sum_pair(Pair(k, b)))
        termination_by pair_sum(p)
        decreasing_by lt_succ_self(plus(k, b))
      end
      """

      assert {:ok, mod} = Compiler.compile_and_load(source)
      assert 5 == mod.sum_pair({:Pair, 2, 3})
      assert 0 == mod.sum_pair({:Pair, 0, 0})
    end

    test "rejects a bogus decreasing_by proof at the kernel boundary" do
      source = """
      mod WellFoundedTest.BogusDecrease
        use Std.Nat
        use Std.Proof.Math
        use Std.Proof.WellFounded

        @total true
        fn bad(n: Nat) -> Nat = match n
          Z() -> Z()
          S(k) -> S(bad(S(k)))
        termination_by n
      end
      """

      assert {:error, _} = Cure.Elab.Program.elaborate(source)
    end
  end
end
