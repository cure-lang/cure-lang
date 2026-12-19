defmodule Cure.Elab.QualifiedMethodCallTest do
  use ExUnit.Case, async: true

  alias Cure.Elab.Program

  describe "qualified interface method calls" do
    test "two interfaces in the same module may share a method name and be called qualified" do
      src = """
      mod QualifiedBasic
        interface Measured(a)
          fn size(x: a) -> Int

        interface Flagged(a)
          fn size(x: a) -> Bool

        implementation Measured for Int
          fn size(x: Int) -> Int = x

        implementation Flagged for Int
          fn size(x: Int) -> Bool = int_eq(x, 0)

        fn measure_int(n: Int) -> Int = Measured.size(n)
        fn flag_int(n: Int) -> Bool = Flagged.size(n)
      end
      """

      assert {:ok, _env} = Program.elaborate(src, file: "qualified_basic.cure")
    end

    test "qualified method calls work inside polymorphic constrained functions" do
      src = """
      mod QualifiedPoly
        interface Alpha(a)
          fn tag(x: a) -> Int

        interface Beta(a)
          fn tag(x: a) -> Bool

        implementation Alpha for Int
          fn tag(x: Int) -> Int = x

        implementation Beta for Int
          fn tag(x: Int) -> Bool = true

        fn use_alpha(x: a) -> Int requires Alpha(a) = Alpha.tag(x)
        fn use_beta(x: a) -> Bool requires Beta(a) = Beta.tag(x)

        fn run_alpha() -> Int = use_alpha(42)
        fn run_beta() -> Bool = use_beta(42)
      end
      """

      assert {:ok, _env} = Program.elaborate(src, file: "qualified_poly.cure")
    end

    test "unqualified call to a shared interface method fails at the call site with E089" do
      src = """
      mod QualifiedAmbiguous
        interface Eqs(a)
          fn size(x: a) -> Int

        interface Ord(a)
          fn size(x: a) -> Bool

        implementation Eqs for Int
          fn size(x: Int) -> Int = x

        implementation Ord for Int
          fn size(x: Int) -> Bool = true

        fn bad(n: Int) -> Int = size(n)
      end
      """

      assert {:error, error} = Program.elaborate(src, file: "qualified_ambiguous.cure")
      assert {:ambiguous_method, :size, [:Eqs, :Ord]} = Program.semantic_error(error)
    end

    test "qualified method calls work for single-owner interfaces too" do
      src = """
      mod QualifiedSingle
        interface Metric(a)
          fn weight(x: a) -> Int

        implementation Metric for Int
          fn weight(x: Int) -> Int = x

        fn bare_call(n: Int) -> Int = weight(n)
        fn qual_call(n: Int) -> Int = Metric.weight(n)
      end
      """

      assert {:ok, _env} = Program.elaborate(src, file: "qualified_single.cure")
    end
  end
end
