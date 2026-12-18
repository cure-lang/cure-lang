defmodule Cure.Elab.AssociatedTypesAndMultiParamTest do
  use ExUnit.Case, async: true

  alias Cure.Elab.Program

  describe "associated types (Collection.Item(c))" do
    test "declares associated type, implements for concrete and parameterized types, and projects Collection.Item(c)" do
      src = """
      mod AssocBasic
        use Std.List

        interface Bag(c)
          type Item
          fn put(bag: c, item: Item) -> c

        implementation Bag for List(a)
          type Item = a
          fn put(bag: List(a), item: a) -> List(a) = [item | bag]

        fn ConcreteItem(x: Bag.Item(List(Int))) -> Int = x + 1

        fn put_twice(bag: c, x: Bag.Item(c), y: Bag.Item(c)) -> c requires Bag(c) =
          put(put(bag, x), y)

        fn run() -> List(Int) = put_twice([3], 2, 1)
      end
      """

      assert {:ok, module} = Cure.Compiler.compile_and_load(src, file: "assoc_basic.cure")
      assert module.run() == [1, 2, 3]
    end

    test "rejects implementation missing a required associated type" do
      src = """
      mod AssocMissing
        interface Bag(c)
          type Item
          fn put(bag: c, item: Item) -> c

        implementation Bag for List(a)
          fn put(bag: List(a), item: a) -> List(a) = [item | bag]
      end
      """

      assert {:error, error} = Program.elaborate(src, file: "assoc_missing.cure")
      assert {:missing_associated_type, %{interface: :Bag, assoc_type: :Item}} = Program.semantic_error(error)
    end
  end

  describe "multi-parameter interfaces" do
    test "supports multi-param interfaces with comma and tuple head syntax, static and polymorphic dispatch" do
      src = """
      mod MultiParamBasic
        interface Convert(from, to)
          fn convert(x: from) -> to

        implementation Convert for Int, Bool
          fn convert(x: Int) -> Bool = int_eq(x, 0)

        implementation Convert for %[Bool, Int]
          fn convert(x: Bool) -> Int =
            match x
              true -> 1
              false -> 0

        fn int_is_zero(n: Int) -> Bool = convert(n)
        fn bool_to_int(b: Bool) -> Int = convert(b)

        fn convert_via(x: a) -> b requires Convert(a, b) = convert(x)

        fn run_int() -> Bool = convert_via(0)
        fn run_bool() -> Int = convert_via(true)
      end
      """

      assert {:ok, module} = Cure.Compiler.compile_and_load(src, file: "multi_param_basic.cure")
      assert module.int_is_zero(0) == true
      assert module.int_is_zero(5) == false
      assert module.bool_to_int(true) == 1
      assert module.bool_to_int(false) == 0
      assert module.run_int() == true
      assert module.run_bool() == 1
    end

    test "supports multi-param method where both heads come from arguments" do
      src = """
      mod MultiParamBothArgs
        interface CombineWith(a, b)
          fn mix(x: a, y: b) -> Int

        implementation CombineWith for Int, Bool
          fn mix(x: Int, y: Bool) -> Int =
            match y
              true -> x + 10
              false -> x

        fn apply_mix(x: a, y: b) -> Int requires CombineWith(a, b) = mix(x, y)

        fn run() -> Int = apply_mix(5, true) + mix(3, false)
      end
      """

      assert {:ok, module} = Cure.Compiler.compile_and_load(src, file: "multi_param_both_args.cure")
      assert module.run() == 18
    end
  end
end
