defmodule Cure.Elab.OmegaNatTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler

  describe "by omega on Std.Proof.Math Nat order goals" do
    test "closes zero, reflexivity, successor peeling, transitivity, and addition monotonicity" do
      source = """
      mod OmegaNatTest.Positive
        use Std.Nat
        use Std.Proof.Math

        fn zero_le(n: Nat) -> IsLessThanOrEqual(Z, n) =
          by omega

        fn refl_le(n: Nat) -> IsLessThanOrEqual(n, n) =
          by omega

        fn concrete_le() -> IsLessThanOrEqual(S(S(Z)), S(S(S(Z)))) =
          by omega

        fn concrete_lt() -> IsLessThan(S(Z), S(S(S(Z)))) =
          by omega

        fn succ_le(a: Nat, b: Nat, h: IsLessThanOrEqual(a, b)) -> IsLessThanOrEqual(S(a), S(b)) =
          by omega

        fn trans_le(
          a: Nat,
          b: Nat,
          c: Nat,
          h1: IsLessThanOrEqual(a, b),
          h2: IsLessThanOrEqual(b, c)
        ) -> IsLessThanOrEqual(a, c) =
          by omega

        fn add_le(
          k: Nat,
          a: Nat,
          b: Nat,
          h: IsLessThanOrEqual(a, b)
        ) -> IsLessThanOrEqual(plus(k, a), plus(k, b)) =
          by omega

        fn add_lt(
          k: Nat,
          a: Nat,
          b: Nat,
          h: IsLessThan(a, b)
        ) -> IsLessThan(plus(k, a), plus(k, b)) =
          by omega
      end
      """

      assert {:ok, _mod} = Compiler.compile_and_load(source)
    end

    test "refuses false Nat order goals fail-closed" do
      source = """
      mod OmegaNatTest.FalseLe
        use Std.Nat
        use Std.Proof.Math

        fn wrong() -> IsLessThanOrEqual(S(Z), Z) =
          by omega
      end
      """

      assert {:error, _} = Compiler.compile_and_load(source)
    end

    test "refuses false strict Nat order goals fail-closed" do
      source = """
      mod OmegaNatTest.FalseLt
        use Std.Nat
        use Std.Proof.Math

        fn wrong(n: Nat) -> IsLessThan(n, n) =
          by omega
      end
      """

      assert {:error, _} = Compiler.compile_and_load(source)
    end
  end
end
