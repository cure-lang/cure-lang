defmodule Cure.Elab.ExtSolverTest do
  use ExUnit.Case, async: true

  alias Cure.Core.Kernel
  alias Cure.Elab.Program

  describe "by ext structural constructor congruence and @ext lemmas (P2.3)" do
    test "closes constructor congruence and nested constructor congruence from local equalities" do
      source = """
      mod ExtTest.CtorCong
        use Std.Nat
        use Std.Equivalent

        type NatPair = Pair(Nat, Nat)
        type Outer = Wrap(NatPair, Nat)

        fn pair_cong(
          a: Nat, b: Nat, c: Nat, d: Nat,
          h1: Equivalent(Nat, a, c),
          h2: Equivalent(Nat, b, d)
        ) -> Equivalent(NatPair, Pair(a, b), Pair(c, d)) = by ext

        fn pair_cong_sym(
          a: Nat, b: Nat, c: Nat, d: Nat,
          h1: Equivalent(Nat, c, a),
          h2: Equivalent(Nat, b, d)
        ) -> Equivalent(NatPair, Pair(a, b), Pair(c, d)) = by ext

        fn nested_cong(
          a: Nat, b: Nat, c: Nat, d: Nat, x: Nat, y: Nat,
          h1: Equivalent(Nat, a, c),
          h2: Equivalent(Nat, b, d),
          h3: Equivalent(Nat, x, y)
        ) -> Equivalent(Outer, Wrap(Pair(a, b), x), Wrap(Pair(c, d), y)) = by ext
      end
      """

      assert {:ok, env} = Program.elaborate(source)
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"ExtTest.CtorCong#pair_cong")
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"ExtTest.CtorCong#pair_cong_sym")
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"ExtTest.CtorCong#nested_cong")
    end

    test "applies a registered @ext lemma to discharge abstract structure equality" do
      source = """
      mod ExtTest.RegisteredExt
        use Std.Nat
        use Std.Equivalent

        type NatPair = Pair(Nat, Nat)

        fn fst(p: NatPair) -> Nat = match p
          Pair(a, _) -> a

        fn snd(p: NatPair) -> Nat = match p
          Pair(_, b) -> b

        @ext
        fn pair_ext(
          p1: NatPair, p2: NatPair,
          h1: Equivalent(Nat, fst(p1), fst(p2)),
          h2: Equivalent(Nat, snd(p1), snd(p2))
        ) -> Equivalent(NatPair, p1, p2) = match p1
          Pair(a1, b1) -> match p2
            Pair(a2, b2) -> by ext

        fn use_pair_ext(
          p1: NatPair, p2: NatPair,
          h1: Equivalent(Nat, fst(p1), fst(p2)),
          h2: Equivalent(Nat, snd(p1), snd(p2))
        ) -> Equivalent(NatPair, p1, p2) = by ext

        fn use_pair_ext_sym(
          p1: NatPair, p2: NatPair,
          h1: Equivalent(Nat, fst(p2), fst(p1)),
          h2: Equivalent(Nat, snd(p2), snd(p1))
        ) -> Equivalent(NatPair, p1, p2) = by ext
      end
      """

      assert {:ok, env} = Program.elaborate(source)
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"ExtTest.RegisteredExt#pair_ext")
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"ExtTest.RegisteredExt#use_pair_ext")
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"ExtTest.RegisteredExt#use_pair_ext_sym")
    end

    test "fails closed on unprovable goals, non-equality goals, and invalid @ext lemmas" do
      unprovable = """
      mod ExtTest.Unprovable
        use Std.Nat
        use Std.Equivalent
        type NatPair = Pair(Nat, Nat)
        fn bad(a: Nat, b: Nat) -> Equivalent(NatPair, Pair(a, b), Pair(b, a)) = by ext
      end
      """

      non_eq = """
      mod ExtTest.NonEq
        use Std.Nat
        use Std.Proof.Math
        fn bad(a: Nat) -> IsLessThanOrEqual(a, a) = by ext
      end
      """

      bad_ext_decorator = """
      mod ExtTest.BadDecorator
        use Std.Nat
        @ext
        fn not_an_eq(n: Nat) -> Nat = n
      end
      """

      assert {:error, _} = Program.elaborate(unprovable)
      assert {:error, _} = Program.elaborate(non_eq)
      assert {:error, _} = Program.elaborate(bad_ext_decorator)
    end
  end
end
