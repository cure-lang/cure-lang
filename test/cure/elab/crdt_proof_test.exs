defmodule Cure.Elab.CRDTProofTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler

  describe "Std.CRDT.Proof (kernel-checked join-semilattice laws)" do
    test "consumer composes certified CRDT merge laws and executes gcounter2_merge on BEAM" do
      source = """
      mod CRDTProofTest.UseLaws
        use Std.Equivalent
        use Std.Nat
        use Std.CRDT.Proof

        @total true
        fn merge_idem_twice(c: GCounter2) -> Equivalent(GCounter2, gcounter2_merge(gcounter2_merge(c, c), c), c) =
          rewrite gcounter2_merge_idempotent(c) in gcounter2_merge_idempotent(c)

        fn sample_merge(a: GCounter2, b: GCounter2) -> GCounter2 =
          gcounter2_merge(a, b)
      end
      """

      assert {:ok, mod} = Compiler.compile_and_load(source)
      assert {:GCounter2, 5, 3} == mod.sample_merge({:GCounter2, 5, 1}, {:GCounter2, 2, 3})
      assert {:GCounter2, 5, 3} == mod.sample_merge({:GCounter2, 2, 3}, {:GCounter2, 5, 1})
    end
  end
end
