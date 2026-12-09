defmodule Cure.Elab.PinPatternTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler
  alias Cure.Elab.Program

  describe "top-level pin patterns" do
    test "matches primitives (Int, Float, Bool, Atom, Char)" do
      src = """
      mod PinPrimitives
        fn match_int(x: Int, target: Int) -> Atom =
          match x
            ^target -> :hit
            _ -> :miss

        fn match_float(x: Float, target: Float) -> Atom =
          match x
            ^target -> :hit
            _ -> :miss

        fn match_bool(x: Bool, target: Bool) -> Atom =
          match x
            ^target -> :hit
            _ -> :miss

        fn match_atom(x: Atom, target: Atom) -> Atom =
          match x
            ^target -> :hit
            _ -> :miss

        fn match_char(x: Char, target: Char) -> Atom =
          match x
            ^target -> :hit
            _ -> :miss
      """

      assert {:ok, _} = Compiler.compile_and_load(src)
      assert apply(:"Cure.PinPrimitives", :match_int, [42, 42]) == :hit
      assert apply(:"Cure.PinPrimitives", :match_int, [41, 42]) == :miss
      assert apply(:"Cure.PinPrimitives", :match_float, [3.5, 3.5]) == :hit
      assert apply(:"Cure.PinPrimitives", :match_float, [2.5, 3.5]) == :miss
      assert apply(:"Cure.PinPrimitives", :match_bool, [true, true]) == :hit
      assert apply(:"Cure.PinPrimitives", :match_bool, [false, true]) == :miss
      assert apply(:"Cure.PinPrimitives", :match_atom, [:ok, :ok]) == :hit
      assert apply(:"Cure.PinPrimitives", :match_atom, [:err, :ok]) == :miss
      assert apply(:"Cure.PinPrimitives", :match_char, [?a, ?a]) == :hit
      assert apply(:"Cure.PinPrimitives", :match_char, [?b, ?a]) == :miss
    end

    test "matches String and general Equatable types (Option, List, struct)" do
      src = """
      mod PinGeneral
        use Std.Option
        use Std.List
        use Std.String

        type Color = Red | Green | Blue deriving Equatable

        fn match_str(s: String, expected: String) -> Atom =
          match s
            ^expected -> :same
            "special" -> :special
            _ -> :other

        fn match_opt(o: Option(Int), expected: Option(Int)) -> Atom =
          match o
            ^expected -> :same
            Some(_) -> :other_some
            None() -> :none

        fn match_list(xs: List(Int), expected: List(Int)) -> Atom =
          match xs
            ^expected -> :same
            [] -> :empty
            _ -> :other

        fn match_color(c: Color, favorite: Color) -> Atom =
          match c
            ^favorite -> :favorite
            _ -> :other

        fn mk_red() -> Color = Red()
        fn mk_blue() -> Color = Blue()
      """

      assert {:ok, _} = Compiler.compile_and_load(src)
      assert apply(:"Cure.PinGeneral", :match_str, [{:String, ~c"hi"}, {:String, ~c"hi"}]) == :same
      assert apply(:"Cure.PinGeneral", :match_str, [{:String, ~c"special"}, {:String, ~c"hi"}]) == :special
      assert apply(:"Cure.PinGeneral", :match_str, [{:String, ~c"other"}, {:String, ~c"hi"}]) == :other

      assert apply(:"Cure.PinGeneral", :match_opt, [{:some, 5}, {:some, 5}]) == :same
      assert apply(:"Cure.PinGeneral", :match_opt, [{:some, 6}, {:some, 5}]) == :other_some
      assert apply(:"Cure.PinGeneral", :match_opt, [:none, {:some, 5}]) == :none

      assert apply(:"Cure.PinGeneral", :match_list, [[1, 2], [1, 2]]) == :same
      assert apply(:"Cure.PinGeneral", :match_list, [[], [1, 2]]) == :empty
      assert apply(:"Cure.PinGeneral", :match_list, [[1, 3], [1, 2]]) == :other

      red = apply(:"Cure.PinGeneral", :mk_red, [])
      blue = apply(:"Cure.PinGeneral", :mk_blue, [])
      assert apply(:"Cure.PinGeneral", :match_color, [red, red]) == :favorite
      assert apply(:"Cure.PinGeneral", :match_color, [blue, red]) == :other
    end

    test "mixes top-level pins with literals and constructors in any order" do
      src = """
      mod PinOrdering
        use Std.Option

        fn pin_before_lit(x: Int, target: Int) -> Atom =
          match x
            ^target -> :target
            0 -> :zero
            _ -> :other

        fn lit_before_pin(x: Int, target: Int) -> Atom =
          match x
            0 -> :zero
            ^target -> :target
            _ -> :other

        fn ctor_pin_then_whole_pin(o: Option(Int), a: Int, expected: Option(Int)) -> Atom =
          match o
            Some(^a) -> :hit_inner
            ^expected -> :hit_whole
            _ -> :miss
      """

      assert {:ok, _} = Compiler.compile_and_load(src)
      assert apply(:"Cure.PinOrdering", :pin_before_lit, [0, 0]) == :target
      assert apply(:"Cure.PinOrdering", :pin_before_lit, [0, 5]) == :zero
      assert apply(:"Cure.PinOrdering", :pin_before_lit, [5, 5]) == :target
      assert apply(:"Cure.PinOrdering", :pin_before_lit, [9, 5]) == :other

      assert apply(:"Cure.PinOrdering", :lit_before_pin, [0, 0]) == :zero
      assert apply(:"Cure.PinOrdering", :lit_before_pin, [5, 5]) == :target
      assert apply(:"Cure.PinOrdering", :lit_before_pin, [9, 5]) == :other

      assert apply(:"Cure.PinOrdering", :ctor_pin_then_whole_pin, [{:some, 1}, 1, {:some, 2}]) == :hit_inner
      assert apply(:"Cure.PinOrdering", :ctor_pin_then_whole_pin, [{:some, 2}, 1, {:some, 2}]) == :hit_whole
      assert apply(:"Cure.PinOrdering", :ctor_pin_then_whole_pin, [{:some, 3}, 1, {:some, 2}]) == :miss
      assert apply(:"Cure.PinOrdering", :ctor_pin_then_whole_pin, [:none, 1, :none]) == :hit_whole
    end
  end

  describe "nested pin patterns" do
    test "pins inside tuples (variable scrutinee and simultaneous tuple scrutinee)" do
      src = """
      mod PinTuples
        fn match_pair_var(p: %[Int, Int], expected: Int) -> Int =
          match p
            %[^expected, b] -> b
            %[a, ^expected] -> a
            _ -> -1

        fn match_pair_both(p: %[Int, Int], expected: Int) -> Atom =
          match p
            %[^expected, ^expected] -> :both
            _ -> :not_both

        fn match_simultaneous(x: Int, y: Int, target: Int) -> Atom =
          match %[x, y]
            %[^target, ^target] -> :both
            %[^target, _] -> :first
            %[_, ^target] -> :second
            _ -> :neither
      """

      assert {:ok, _} = Compiler.compile_and_load(src)
      assert apply(:"Cure.PinTuples", :match_pair_var, [{10, 99}, 10]) == 99
      assert apply(:"Cure.PinTuples", :match_pair_var, [{77, 10}, 10]) == 77
      assert apply(:"Cure.PinTuples", :match_pair_var, [{1, 2}, 10]) == -1

      assert apply(:"Cure.PinTuples", :match_pair_both, [{5, 5}, 5]) == :both
      assert apply(:"Cure.PinTuples", :match_pair_both, [{5, 6}, 5]) == :not_both

      assert apply(:"Cure.PinTuples", :match_simultaneous, [3, 3, 3]) == :both
      assert apply(:"Cure.PinTuples", :match_simultaneous, [3, 9, 3]) == :first
      assert apply(:"Cure.PinTuples", :match_simultaneous, [9, 3, 3]) == :second
      assert apply(:"Cure.PinTuples", :match_simultaneous, [8, 9, 3]) == :neither
    end

    test "pins inside ADTs, deeply nested ADTs, lists, and records" do
      src = """
      mod PinNested
        use Std.Option
        use Std.List

        rec Point
          x: Int
          y: Int

        fn match_some(o: Option(Int), expected: Int) -> Atom =
          match o
            Some(^expected) -> :hit
            Some(_) -> :other
            None() -> :none

        fn match_nested_some(o: Option(Option(Int)), expected: Int) -> Atom =
          match o
            Some(Some(^expected)) -> :deep_hit
            _ -> :miss

        fn match_list_head(xs: List(Int), expected: Int) -> Atom =
          match xs
            [^expected | _] -> :head_hit
            _ -> :miss

        fn match_list_pair(xs: List(Int), a: Int, b: Int) -> Atom =
          match xs
            [^a, ^b] -> :exact_pair
            _ -> :miss

        fn mk_point(x: Int, y: Int) -> Point = Point{x: x, y: y}

        fn match_record(p: Point, px: Int, py: Int) -> Atom =
          match p
            Point{x: ^px, y: ^py} -> :both
            Point{x: ^px, y: _} -> :x_only
            _ -> :neither

        fn match_ctor_tuple(o: Option(%[Int, Int]), expected: Int) -> Int =
          match o
            Some(%[^expected, v]) -> v
            _ -> -1
      """

      assert {:ok, _} = Compiler.compile_and_load(src)
      assert apply(:"Cure.PinNested", :match_some, [{:some, 7}, 7]) == :hit
      assert apply(:"Cure.PinNested", :match_some, [{:some, 8}, 7]) == :other
      assert apply(:"Cure.PinNested", :match_some, [:none, 7]) == :none

      assert apply(:"Cure.PinNested", :match_nested_some, [{:some, {:some, 7}}, 7]) == :deep_hit
      assert apply(:"Cure.PinNested", :match_nested_some, [{:some, {:some, 8}}, 7]) == :miss
      assert apply(:"Cure.PinNested", :match_nested_some, [{:some, :none}, 7]) == :miss

      assert apply(:"Cure.PinNested", :match_list_head, [[5, 6, 7], 5]) == :head_hit
      assert apply(:"Cure.PinNested", :match_list_head, [[4, 5], 5]) == :miss
      assert apply(:"Cure.PinNested", :match_list_head, [[], 5]) == :miss

      assert apply(:"Cure.PinNested", :match_list_pair, [[1, 2], 1, 2]) == :exact_pair
      assert apply(:"Cure.PinNested", :match_list_pair, [[1, 3], 1, 2]) == :miss
      assert apply(:"Cure.PinNested", :match_list_pair, [[1, 2, 3], 1, 2]) == :miss

      p34 = apply(:"Cure.PinNested", :mk_point, [3, 4])
      p39 = apply(:"Cure.PinNested", :mk_point, [3, 9])
      p14 = apply(:"Cure.PinNested", :mk_point, [1, 4])
      assert apply(:"Cure.PinNested", :match_record, [p34, 3, 4]) == :both
      assert apply(:"Cure.PinNested", :match_record, [p39, 3, 4]) == :x_only
      assert apply(:"Cure.PinNested", :match_record, [p14, 3, 4]) == :neither

      assert apply(:"Cure.PinNested", :match_ctor_tuple, [{:some, {4, 42}}, 4]) == 42
      assert apply(:"Cure.PinNested", :match_ctor_tuple, [{:some, {5, 42}}, 4]) == -1
      assert apply(:"Cure.PinNested", :match_ctor_tuple, [:none, 4]) == -1
    end
  end

  describe "pins with guards, outer let/destructuring, and complex scrutinees" do
    test "combines pin patterns with when guards" do
      src = """
      mod PinGuards
        use Std.Option

        fn pin_with_guard(x: Int, target: Int) -> Atom =
          match x
            ^target when target > 0 -> :positive_hit
            ^target -> :nonpositive_hit
            _ -> :miss

        fn ctor_pin_with_guard(o: Option(Int), expected: Int, enabled: Bool) -> Atom =
          match o
            Some(^expected) when enabled -> :enabled_hit
            Some(^expected) -> :disabled_hit
            _ -> :miss

        fn tuple_pin_with_guard(p: %[Int, Int], expected: Int) -> Atom =
          match p
            %[^expected, b] when b > 10 -> :big_hit
            %[^expected, _] -> :small_hit
            _ -> :miss
      """

      assert {:ok, _} = Compiler.compile_and_load(src)
      assert apply(:"Cure.PinGuards", :pin_with_guard, [5, 5]) == :positive_hit
      assert apply(:"Cure.PinGuards", :pin_with_guard, [-2, -2]) == :nonpositive_hit
      assert apply(:"Cure.PinGuards", :pin_with_guard, [5, 6]) == :miss

      assert apply(:"Cure.PinGuards", :ctor_pin_with_guard, [{:some, 3}, 3, true]) == :enabled_hit
      assert apply(:"Cure.PinGuards", :ctor_pin_with_guard, [{:some, 3}, 3, false]) == :disabled_hit
      assert apply(:"Cure.PinGuards", :ctor_pin_with_guard, [{:some, 4}, 3, true]) == :miss

      assert apply(:"Cure.PinGuards", :tuple_pin_with_guard, [{1, 20}, 1]) == :big_hit
      assert apply(:"Cure.PinGuards", :tuple_pin_with_guard, [{1, 5}, 1]) == :small_hit
      assert apply(:"Cure.PinGuards", :tuple_pin_with_guard, [{2, 20}, 1]) == :miss
    end

    test "pins work with let-bound variables, outer destructuring, and complex scrutinees" do
      src = """
      mod PinScoping
        fn with_let(x: Int, y: Int) -> Atom =
          let target = x + 1
          match y
            ^target -> :hit
            _ -> :miss

        fn inside_tuple_match(pair: %[Int, Int]) -> Atom =
          match pair
            %[a, b] ->
              match b
                ^a -> :equal
                _ -> :different

        fn complex_scrutinee(x: Int, target: Int) -> Int =
          match x + 1
            ^target -> 0
            other -> other
      """

      assert {:ok, _} = Compiler.compile_and_load(src)
      assert apply(:"Cure.PinScoping", :with_let, [10, 11]) == :hit
      assert apply(:"Cure.PinScoping", :with_let, [10, 12]) == :miss

      assert apply(:"Cure.PinScoping", :inside_tuple_match, [{7, 7}]) == :equal
      assert apply(:"Cure.PinScoping", :inside_tuple_match, [{7, 8}]) == :different

      assert apply(:"Cure.PinScoping", :complex_scrutinee, [9, 10]) == 0
      assert apply(:"Cure.PinScoping", :complex_scrutinee, [9, 20]) == 10
    end
  end

  describe "pin pattern diagnostics" do
    test "rejects unbound pinned variable" do
      src = """
      mod PinUnbound
        fn bad(x: Int) -> Atom =
          match x
            ^missing -> :hit
            _ -> :miss
      """

      assert {:error, _} = Program.elaborate(src)
    end

    test "rejects type mismatch between scrutinee and pinned variable" do
      src = """
      mod PinTypeMismatch
        fn bad(x: Int, s: String) -> Atom =
          match x
            ^s -> :hit
            _ -> :miss
      """

      assert {:error, _} = Program.elaborate(src)
    end

    test "rejects non-exhaustive pin match without catch-all" do
      src = """
      mod PinNonExhaustive
        fn bad(x: Int, target: Int) -> Atom =
          match x
            ^target -> :hit
      """

      assert {:error, _} = Program.elaborate(src)
    end

    test "rejects non-exhaustive constructor pin match without fallback" do
      src = """
      mod PinCtorNonExhaustive
        use Std.Option

        fn bad(o: Option(Int), target: Int) -> Atom =
          match o
            Some(^target) -> :hit
            None() -> :none
      """

      assert {:error, _} = Program.elaborate(src)
    end
  end
end
