defmodule Cure.Elab.ConvAndObtainTest do
  use ExUnit.Case, async: true

  alias Cure.Core.Kernel
  alias Cure.Elab.Program

  describe "conv lhs / conv rhs targeted subterm rewriting (P2.1)" do
    test "rewrites only the LHS or RHS when the same subterm appears on both sides" do
      source = """
      mod ConvTest.Sides
        use Std.Nat
        use Std.Equivalent

        fn rewrite_only_lhs(
          x: Nat, y: Nat, h: Equivalent(Nat, x, y)
        ) -> Equivalent(Nat, plus(x, Z()), plus(y, Z())) =
          proof chain
            plus(x, Z()) == plus(y, Z())
            because
              conv lhs => rewrite using h
              simplify

        fn rewrite_only_rhs(
          x: Nat, y: Nat, h: Equivalent(Nat, x, y)
        ) -> Equivalent(Nat, plus(y, x), plus(x, x)) =
          proof chain
            plus(y, x) == plus(x, x)
            because
              conv rhs => rewrite using h all
              conv lhs => rewrite using h
              simplify
      end
      """

      assert {:ok, env} = Program.elaborate(source)
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"ConvTest.Sides#rewrite_only_lhs")
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"ConvTest.Sides#rewrite_only_rhs")
    end

    test "refuses conv lhs on a non-equality goal (fail-closed)" do
      source = """
      mod ConvTest.NotEq
        use Std.Nat
        use Std.Equivalent
        use Std.Proof.Math

        fn bad(x: Nat, y: Nat, h: Equivalent(Nat, x, y)) -> IsLessThanOrEqual(x, y) =
          conv lhs => rewrite using h
      end
      """

      assert {:error, _} = Program.elaborate(source)
    end
  end

  describe "obtain destructuring in proof blocks (P2.3)" do
    test "destructures an existential/pair hypothesis and uses extracted bindings in proof steps" do
      source = """
      mod ObtainTest.Basic
        use Std.Nat
        use Std.Equivalent

        type EqWitness = MkWitness(Nat, Nat)

        fn unpack_in_proof(p: EqWitness) -> Equivalent(Nat, Z(), Z()) =
          proof chain
            Z() == Z()
            because
              obtain MkWitness(x, _y) = p
              have _self = reflexive(x)
              exact reflexive(Z())
      end
      """

      assert {:ok, env} = Program.elaborate(source)
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"ObtainTest.Basic#unpack_in_proof")
    end

    test "rejects non-exhaustive obtain pattern on Option (fail-closed)" do
      source = """
      mod ObtainTest.NonExhaustive
        use Std.Nat
        use Std.Option
        use Std.Equivalent

        fn bad(o: Option(Nat)) -> Equivalent(Nat, Z(), Z()) =
          proof chain
            Z() == Z()
            because
              obtain Some(x) = o
              reflexive(Z())
      end
      """

      assert {:error, _} = Program.elaborate(source)
    end
  end
end
