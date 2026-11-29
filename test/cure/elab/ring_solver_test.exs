defmodule Cure.Elab.RingSolverTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler

  describe "by ring (commutative semiring automation for Nat)" do
    test "closes additive commutativity and associativity with Std.Proof alone" do
      source = """
      mod RingTest.Additive
        use Std.Equivalent
        use Std.Nat
        use Std.Proof

        fn add_rearrange(a: Nat, b: Nat, c: Nat) -> Equivalent(Nat, plus(plus(a, b), c), plus(c, plus(b, a))) =
          by ring

        fn add_zero(a: Nat) -> Equivalent(Nat, plus(a, Z), a) =
          by ring

        fn add_succ(a: Nat, b: Nat) -> Equivalent(Nat, plus(S(a), b), plus(b, S(a))) =
          by ring
      end
      """

      assert {:ok, _mod} = Compiler.compile_and_load(source)
    end

    test "closes full commutative semiring identities with Std.Proof.Math" do
      source = """
      mod RingTest.Semiring
        use Std.Equivalent
        use Std.Nat
        use Std.Proof
        use Std.Proof.Math

        fn mul_comm_law(a: Nat, b: Nat) -> Equivalent(Nat, multiply(a, b), multiply(b, a)) =
          by ring

        fn distrib(a: Nat, b: Nat, c: Nat) -> Equivalent(Nat, multiply(plus(a, b), c), plus(multiply(c, b), multiply(a, c))) =
          by ring

        fn square_sum(x: Nat, y: Nat) -> Equivalent(
          Nat,
          multiply(plus(x, y), plus(x, y)),
          plus(multiply(x, x), plus(multiply(S(S(Z)), multiply(x, y)), multiply(y, y)))
        ) = by ring

        fn zero_and_one(a: Nat, b: Nat) -> Equivalent(
          Nat,
          plus(multiply(a, Z), multiply(b, S(Z))),
          b
        ) = by ring
      end
      """

      assert {:ok, _mod} = Compiler.compile_and_load(source)
    end

    test "works inside proof chain because blocks" do
      source = """
      mod RingTest.ProofChain
        use Std.Equivalent
        use Std.Nat
        use Std.Proof
        use Std.Proof.Math

        fn factored(a: Nat, b: Nat) -> Equivalent(Nat, multiply(a, plus(b, S(Z))), plus(a, multiply(b, a))) =
          proof chain
            multiply(a, plus(b, S(Z))) == plus(a, multiply(b, a))
            because
              by ring
      end
      """

      assert {:ok, _mod} = Compiler.compile_and_load(source)
    end

    test "refuses non-equal ring goals fail-closed" do
      source = """
      mod RingTest.FalseGoal
        use Std.Equivalent
        use Std.Nat
        use Std.Proof
        use Std.Proof.Math

        fn wrong(a: Nat, b: Nat) -> Equivalent(Nat, plus(a, b), multiply(a, b)) =
          by ring
      end
      """

      assert {:error, _} = Compiler.compile_and_load(source)
    end

    test "refuses distinct constants fail-closed" do
      source = """
      mod RingTest.DistinctConstants
        use Std.Equivalent
        use Std.Nat
        use Std.Proof

        fn wrong() -> Equivalent(Nat, Z, S(Z)) =
          by ring
      end
      """

      assert {:error, _} = Compiler.compile_and_load(source)
    end

    test "callable from user-defined computed tactics via Std.Tactic.ring/1" do
      source = """
      mod RingTest.ComputedTactic
        use Std.Tactic
        use Std.Equivalent
        use Std.Syntax
        use Std.Bool
        use Std.Nat
        use Std.Proof

        macro RingMacros
          tactic auto_ring computed by run_ring

        fn run_ring(g: Goal) -> MacroResult = match is_equality(g)
          True() -> expand(Std.Tactic.ring(g))
          False() -> reject_goal("expected Nat equality")

        fn swap_add(a: Nat, b: Nat) -> Equivalent(Nat, plus(a, b), plus(b, a)) =
          proof chain
            plus(a, b) == plus(b, a)
            because
              auto_ring
      end
      """

      assert {:ok, _mod} = Compiler.compile_and_load(source)
    end
  end
end
