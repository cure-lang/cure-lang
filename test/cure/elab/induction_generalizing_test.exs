defmodule Cure.Elab.InductionGeneralizingTest do
  use ExUnit.Case, async: true

  alias Cure.Core.Kernel
  alias Cure.Elab.Program

  describe "induction ... generalizing" do
    test "proves tail-recursive accumulator addition equals plus using generalizing [acc]" do
      source = """
      mod InductionGenTest.AddAcc
        use Std.Nat
        use Std.Equivalent
        use Std.Proof

        fn add_acc(n: Nat, acc: Nat) -> Nat = match n
          Z() -> acc
          S(k) -> add_acc(k, S(acc))

        fn plus_succ_r(a: Nat, b: Nat) -> Equivalent(Nat, plus(a, S(b)), S(plus(a, b))) =
          induction a
            case Z => reflexive(S(b))
            case S(k, ih) =>
              proof chain
                plus(S(k), S(b)) == S(plus(k, S(b)))
                because simplify

                _ == S(S(plus(k, b)))
                because
                  rewrite using ih
                  simplify

                _ == S(plus(S(k), b))
                because simplify

        @total true
        fn add_acc_eq_plus(n: Nat, acc: Nat) -> Equivalent(Nat, add_acc(n, acc), plus(n, acc)) =
          induction n generalizing [acc]
            case Z => reflexive(acc)
            case S(k, ih) =>
              have step = ih(S(acc))
              have succ_r = plus_succ_r(k, acc)
              proof chain
                add_acc(S(k), acc) == add_acc(k, S(acc))
                because simplify

                _ == plus(k, S(acc))
                because step

                _ == S(plus(k, acc))
                because succ_r

                _ == plus(S(k), acc)
                because simplify
      end
      """

      assert {:ok, env} = Program.elaborate(source)
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"InductionGenTest.AddAcc#add_acc_eq_plus")
    end

    test "supports single-identifier generalizing form without brackets" do
      source = """
      mod InductionGenTest.Single
        use Std.Nat
        use Std.Equivalent

        fn add_acc(n: Nat, acc: Nat) -> Nat = match n
          Z() -> acc
          S(k) -> add_acc(k, S(acc))

        fn add_acc_refl(n: Nat, acc: Nat) -> Equivalent(Nat, add_acc(n, acc), add_acc(n, acc)) =
          induction n generalizing acc
            case Z => reflexive(acc)
            case S(k, ih) => ih(S(acc))
      end
      """

      assert {:ok, env} = Program.elaborate(source)
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), :"InductionGenTest.Single#add_acc_refl")
    end

    test "rejects generalizing unknown variable or the induction subject itself" do
      unknown_src = """
      mod InductionGenTest.BadUnknown
        use Std.Nat
        use Std.Equivalent

        fn bad(n: Nat) -> Equivalent(Nat, n, n) =
          induction n generalizing [ghost]
            case Z => reflexive(Z())
            case S(k, ih) => reflexive(S(k))
      end
      """

      subject_src = """
      mod InductionGenTest.BadSubject
        use Std.Nat
        use Std.Equivalent

        fn bad(n: Nat) -> Equivalent(Nat, n, n) =
          induction n generalizing [n]
            case Z => reflexive(Z())
            case S(k, ih) => reflexive(S(k))
      end
      """

      assert {:error, _} = Program.elaborate(unknown_src)
      assert {:error, _} = Program.elaborate(subject_src)
    end
  end
end
