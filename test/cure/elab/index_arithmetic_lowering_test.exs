defmodule Cure.Elab.IndexArithmeticLoweringTest do
  @moduledoc """
  Arithmetic operators inside an index position — issue #98 item ①.

  Two changes were needed, and this file pins the second one.

  The **first** was a grammar change (`Cure.Compiler.Parser`'s `@type_prop_ops`):
  the type-argument grammar did not admit infix expressions, so
  `Equivalent(Int, h, h + 1)` was read as three type arguments and reported
  `Type arguments need a comma`. Pinned by
  `test/cure/compiler/comparison_type_arg_parse_test.exs`.

  The **second** is the one here. Once the parser admitted the operator, the
  index lowerer still rejected it:

      -- `+` IS NOT SUPPORTED DIRECTLY IN AN INDEX [E093] --

  because `index_binop_global/2` mapped only comparisons and `and`/`or` to
  builtin-op globals. `index_arith_global/2` now lowers `+ - * / %` and the
  bitwise spellings to the existing `Std.Builtin.int_*` (and `float_*` twins)
  ops, so an arithmetic proposition elaborates and the kernel judges it.

  The separation of the two tables is load-bearing and is pinned below:
  `reflect_boolean_proposition/1` probes `index_binop_global/2` to decide
  whether a refinement clause is a `Bool`-valued proposition that should be
  wrapped in `IsTrue(·)`. Arithmetic is a term, not a proposition, so it must
  NOT be reflected — `{n: Int | n + 1}` must stay ill-sorted rather than
  silently becoming `IsTrue(n + 1)`.
  """
  use ExUnit.Case, async: true
  alias Cure.Elab.Program

  for {expression, value} <- [
        {"8 - 3", "5"},
        {"4 * 5", "20"},
        {"2 * 3 * 4", "24"},
        {"7 / 2", "3"},
        {"7 % 3", "1"},
        {"-7 / 2", "-3"},
        {"-7 % 3", "-1"},
        {"-3 + 2", "-1"},
        {"2 + -3", "-1"},
        {"(2 + 3) * 4", "20"},
        {"7 band 3", "3"},
        {"4 bor 1", "5"},
        {"7 bxor 3", "4"},
        {"1 bsl 3", "8"},
        {"8 bsr 2", "2"}
      ] do
    test "closed index computes: #{expression}" do
      assert {:ok, _env} =
               Program.elaborate("""
               mod T
                 use Std.Equivalent
                 fn p() -> Equivalent(Int, #{unquote(expression)}, #{unquote(value)}) =
                   reflexive(#{unquote(value)})
               """)
    end
  end

  test "Float variables and nested expressions use Float arithmetic" do
    assert {:ok, _env} =
             Program.elaborate("""
             mod T
               use Std.Equivalent
               fn p(a: Float, b: Float) -> Equivalent(Float, (a + b) * a, (a + b) * a) =
                 reflexive((a + b) * a)
             """)
  end

  test "integer remainder does not accept Float operands" do
    assert {:error, _} =
             Program.elaborate("""
             mod T
               use Std.Equivalent
               fn p(a: Float, b: Float) -> Equivalent(Float, a % b, a % b) =
                 reflexive(a % b)
             """)
  end

  describe "infix arithmetic in a proposition argument" do
    test "an open arithmetic proposition elaborates" do
      # The shape every Z_q invariant has. Before the fix this was a parse
      # error; then an E093. It must now elaborate.
      src = """
      mod T
        use Std.Equivalent

        fn plus_one_self(h: Int) -> Equivalent(Int, h + 1, h + 1) = reflexive(h + 1)
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "a comparison refinement cannot be fabricated from an arbitrary integer" do
      assert {:error, _} =
               Program.elaborate("""
               mod T
                 use Std.Proof.IntMath
                 fn f(x: Int) -> {n: Int | n > 0} = x
               """)
    end

    test "a closed arithmetic proposition computes" do
      # Both endpoints fold through the audited `Eval.fold` table, so the
      # kernel sees `Equivalent(Int, 5, 5)` and `reflexive` closes it.
      src = """
      mod T
        use Std.Equivalent

        fn two_plus_three() -> Equivalent(Int, 2 + 3, 5) = reflexive(5)
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "the kernel still rejects a false arithmetic equality" do
      # Lowering arithmetic must not loosen the kernel: `h` is not
      # definitionally `h + 1`, so `reflexive(h)` cannot inhabit the goal.
      src = """
      mod T
        use Std.Equivalent

        fn wrong(h: Int) -> Equivalent(Int, h, h + 1) = reflexive(h)
      """

      assert {:error, _} = Program.elaborate(src)
    end

    test "multiplication and a nested precedence ladder lower" do
      src = """
      mod T
        use Std.Equivalent

        fn distributes(a: Int, b: Int) -> Equivalent(Int, a * b + 1, a * b + 1) =
          reflexive(a * b + 1)
      """

      assert {:ok, _env} = Program.elaborate(src)
    end
  end

  describe "arithmetic is lowered but NOT reflected into IsTrue" do
    test "a comparison inside a refinement is still reflected" do
      # The pre-existing behaviour that must not regress: a Bool-valued
      # clause becomes `IsTrue(·)`.
      src = """
      mod T
        use Std.Proof.IntMath
        fn f(x: {n: Int | n > 0}) -> {n: Int | n > 0} = x
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "a bare arithmetic clause is NOT wrapped in IsTrue" do
      # `n + 1` has type Int, so it is not a proposition. It must be rejected
      # as ill-sorted rather than silently reflected into `IsTrue(n + 1)`.
      src = """
      mod T
        use Std.Proof.BooleanReflection
        fn f(x: Int) -> {n: Int | n + 1} = x
      """

      assert {:error, _} = Program.elaborate(src)
    end
  end
end
