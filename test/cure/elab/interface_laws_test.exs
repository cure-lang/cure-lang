defmodule Cure.Elab.InterfaceLawsTest do
  use ExUnit.Case, async: true

  alias Cure.Core.Grade
  alias Cure.Elab.{Env, Erase, Program, Resolve}

  describe "grade-0 law fields in interfaces" do
    test "lawful interface with @law field checks valid proof and records grade-0 quantity" do
      src = """
      mod LawfulSemigroup
        use Std.Nat
        use Std.Equivalent
        use Std.Proof

        interface LawfulSemi(a)
          fn op(x: a, y: a) -> a
          @law fn op_assoc(x: a, y: a, z: a) -> Equivalent(a, op(op(x, y), z), op(x, op(y, z)))

        implementation LawfulSemi for Nat
          fn op(x: Nat, y: Nat) -> Nat = plus(x, y)
          @law fn op_assoc(x: Nat, y: Nat, z: Nat) -> Equivalent(Nat, op(op(x, y), z), op(x, op(y, z))) =
            plus_assoc(x, y, z)

        fn triple(x: a, y: a, z: a) -> a requires LawfulSemi(a) =
          op(op(x, y), z)

        fn run(a: Nat, b: Nat, c: Nat) -> Nat = triple(a, b, c)
      end
      """

      assert {:ok, env} = Program.elaborate(src, file: "lawful_semigroup.cure")

      # Dictionary constructor has 2 fields: op (:unrestricted) and op_assoc (:erased).
      ctor_key = Env.resolve_key(env, env.ctors, :LawfulSemi)
      assert Env.ctor_quantities(env, ctor_key) == [Grade.unrestricted(), Grade.zero()]

      # When erased for BEAM emission, the grade-0 law field disappears completely.
      {:ok, ref} = Cure.Elab.Coherence.lookup_anon(Env.coherence(env), :LawfulSemi, :"Std.Nat#Nat")
      dict = Resolve.dict_term_from_ref(env, :LawfulSemi, ref)
      assert {:ctor, ^ctor_key, [_op_field, _law_field]} = dict

      erased_dict = Erase.erase(env, dict)
      assert {:ctor, ^ctor_key, [_only_op_field]} = erased_dict
    end

    test "omitting a required @law field is rejected as :missing_method" do
      src = """
      mod MissingLaw
        use Std.Nat
        use Std.Equivalent

        interface LawfulSemi(a)
          fn op(x: a, y: a) -> a
          @law fn op_assoc(x: a, y: a, z: a) -> Equivalent(a, op(op(x, y), z), op(x, op(y, z)))

        implementation LawfulSemi for Nat
          fn op(x: Nat, y: Nat) -> Nat = plus(x, y)
      end
      """

      assert {:error, error} = Program.elaborate(src, file: "missing_law.cure")
      assert {:missing_method, %{interface: :LawfulSemi, method: :op_assoc}} = Program.semantic_error(error)
    end

    test "an invalid @law proof is rejected by the kernel" do
      src = """
      mod BadLaw
        use Std.Nat
        use Std.Equivalent

        interface LawfulSemi(a)
          fn op(x: a, y: a) -> a
          @law fn op_assoc(x: a, y: a, z: a) -> Equivalent(a, op(op(x, y), z), op(x, op(y, z)))

        implementation LawfulSemi for Nat
          fn op(x: Nat, y: Nat) -> Nat = plus(x, y)
          @law fn op_assoc(x: Nat, y: Nat, z: Nat) -> Equivalent(Nat, op(op(x, y), z), op(x, op(y, z))) =
            reflexive(x)
      end
      """

      assert {:error, _error} = Program.elaborate(src, file: "bad_law.cure")
    end
  end
end
