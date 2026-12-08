defmodule Cure.Elab.ErgonomicsSugarTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler
  alias Cure.Compiler.Tips
  alias Cure.Elab.Program

  test "Std.Map and Std.Set container-first piping + fetch/update/put_new" do
    src = """
    mod ErgoMapSet
      use Std.Map
      use Std.Option

      fn run_map() -> Int =
        new()
        |> put(:a, 10)
        |> put_new(:a, 99)
        |> update(:a, 0, fn(v) -> v + 5)
        |> fetch(:a)
        |> unwrap(0)

      fn run_set() -> Bool =
        Std.Set.new()
        |> Std.Set.add(1)
        |> Std.Set.add(2)
        |> Std.Set.remove(1)
        |> Std.Set.member(2)
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoMapSet", :run_map, []) == 15
    assert apply(:"Cure.ErgoMapSet", :run_set, []) == true
  end

  test "Trusted.Beam.memory, Trusted.Time.measure_us, and Trusted.File.read_or" do
    src = """
    mod ErgoTrusted
      use Trusted.Beam
      use Trusted.Time
      use Trusted.File

      fn total_mem() -> Int = memory_total()
      fn proc_mem() -> Int = memory(Processes())

      fn timed_answer() -> Int =
        let t = measure_us(fn(_u) -> 21 + 21)
        t.value

      fn missing_file_fallback() -> String =
        read_or("/nonexistent/cure/ergonomics/file.txt", "fallback")
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoTrusted", :total_mem, []) > 0
    assert apply(:"Cure.ErgoTrusted", :proc_mem, []) > 0
    assert apply(:"Cure.ErgoTrusted", :timed_answer, []) == 42
    assert apply(:"Cure.ErgoTrusted", :missing_file_fallback, []) == {:String, ~c"fallback"}
  end

  test "pipe-into-match works in both block and inline forms" do
    src = """
    mod ErgoPipeMatch
      use Std.Option

      fn unwrap_block(o: Option(Int)) -> Int =
        o
        |> map(fn(x) -> x * 2)
        |> match
          Some(v) -> v + 1
          None()  -> 0

      fn unwrap_inline(o: Option(Int)) -> Int =
        o |> match { Some(v) -> v, None() -> -1 }
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoPipeMatch", :unwrap_block, [{:some, 20}]) == 41
    assert apply(:"Cure.ErgoPipeMatch", :unwrap_block, [:none]) == 0
    assert apply(:"Cure.ErgoPipeMatch", :unwrap_inline, [{:some, 7}]) == 7
    assert apply(:"Cure.ErgoPipeMatch", :unwrap_inline, [:none]) == -1
  end

  test "bare Unit expression statements in blocks eliminate let _: Unit =" do
    src = """
    mod ErgoUnitBlock
      use Std.Test

      fn run_assertions(x: Int) -> Atom =
        assert_eq(x + 1, 42)
        assert_eq(x * 2, 82)
        :ok
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoUnitBlock", :run_assertions, [41]) == :ok
  end

  test "non-Unit bare expression statements in blocks are still rejected" do
    src = """
    mod ErgoNonUnitBlock
      fn bad() -> Int =
        1 + 2
        3
    """

    assert {:error, _} = Program.elaborate(src)
  end

  test "matches(expr, Pattern) predicate sugar" do
    src = """
    mod ErgoMatches
      use Std.Option

      fn is_some_val(o: Option(Int)) -> Bool = matches(o, Some(_))
      fn is_zero_some(o: Option(Int)) -> Bool = matches(o, Some(0))
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoMatches", :is_some_val, [{:some, 5}]) == true
    assert apply(:"Cure.ErgoMatches", :is_some_val, [:none]) == false
    assert apply(:"Cure.ErgoMatches", :is_zero_some, [{:some, 0}]) == true
    assert apply(:"Cure.ErgoMatches", :is_zero_some, [{:some, 1}]) == false
  end

  test "module-level const and local const declarations" do
    src = """
    mod ErgoConst
      const ring_size: Int = 6
      local const offset: Int = 2

      fn total() -> Int = ring_size + offset
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoConst", :total, []) == 8
  end

  test "inline proof declaration checks equality in the kernel" do
    ok_src = """
    mod ErgoProofOk
      use Std.Bool
      use Std.Proof.IntMath

      proof seven_by_seven : 91 + 105 == 196
    """

    assert {:ok, _} = Program.elaborate(ok_src)

    bad_src = """
    mod ErgoProofBad
      use Std.Bool
      use Std.Proof.IntMath

      proof wrong_sum : 91 + 105 == 197
    """

    assert {:error, _} = Program.elaborate(bad_src)
  end

  test "tuple pattern destructuring in function parameters" do
    src = """
    mod ErgoParamDestructure
      fn add_pair(%[a, b]: Tuple(Int, Int)) -> Int = a + b
      fn dot(%[x1, y1]: Tuple(Int, Int), %[x2, y2]: Tuple(Int, Int)) -> Int =
        x1 * x2 + y1 * y2
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoParamDestructure", :add_pair, [{10, 32}]) == 42
    assert apply(:"Cure.ErgoParamDestructure", :dot, [{2, 3}, {4, 5}]) == 23
  end

  test "Compiler Tip detects nested curried lambda fn(x) -> fn(acc) -> ..." do
    src = """
    mod M
      fn sum(xs: List(Int)) -> Int = foldl(xs, 0, fn(x) -> fn(acc) -> x + acc)
    """

    tips = Tips.analyze_source(src)
    assert Enum.any?(tips, &(&1.payload.rule == :nested_lambda_to_multi_param))
  end

  test "Compiler Tip detects eta-wrapper lambda fn(x) -> trim(x)" do
    src = """
    mod M
      fn clean(xs: List(String)) -> List(String) = map(xs, fn(x) -> trim(x))
    """

    tips = Tips.analyze_source(src)
    assert Enum.any?(tips, &(&1.payload.rule == :eta_wrapper_to_bare_fn))
  end

  test "multi-line list literals parse and elaborate cleanly" do
    src = """
    mod ErgoMultilineList
      fn items() -> List(Int) = [
        10,
        20,
        30
      ]
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoMultilineList", :items, []) == [10, 20, 30]
  end

  test "new Std.String, Std.List, and Std.Math ergonomics helpers" do
    src = """
    mod ErgoStdHelpers
      use Std.String
      use Std.List
      use Std.Math

      fn hex(n: Int) -> String = from_int_base(n, 16)
      fn joined() -> String = join(["a", "b", "c"], "-")
      fn padded() -> String = pad_trailing("hi", 5, ".")
      fn reps() -> List(Int) = replicate(3, 7)
      fn indexed() -> List(Tuple(Int, Int)) = with_index([10, 20])
      fn sorted() -> List(Int) = sort_by([3, 1, 2], fn(a, b) -> a <= b)
      fn math_check() -> Tuple(Int, Int, Int) =
        %[gcd(48, 18), rem_euclid(-1, 6), isqrt(50)]
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoStdHelpers", :hex, [255]) == {:String, ~c"FF"}
    assert apply(:"Cure.ErgoStdHelpers", :joined, []) == {:String, ~c"a-b-c"}
    assert apply(:"Cure.ErgoStdHelpers", :padded, []) == {:String, ~c"hi..."}
    assert apply(:"Cure.ErgoStdHelpers", :reps, []) == [7, 7, 7]
    assert apply(:"Cure.ErgoStdHelpers", :indexed, []) == [{10, 0}, {20, 1}]
    assert apply(:"Cure.ErgoStdHelpers", :sorted, []) == [1, 2, 3]
    assert apply(:"Cure.ErgoStdHelpers", :math_check, []) == {6, 5, 7}
  end

  test "Std.Map.entries/frequencies, Std.String.split_once, Std.Math.digits/undigits" do
    src = """
    mod ErgoStdMore
      use Std.Map
      use Std.String
      use Std.Math
      use Std.Option

      fn entry_count() -> Int =
        new() |> put(:a, 1) |> put(:b, 2) |> entries |> Std.List.length

      fn freq_a() -> Int =
        frequencies([:a, :b, :a, :c, :a]) |> get_or(:a, 0)

      fn split_left(s: String) -> String =
        split_once(s, "->")
        |> match
          Some(%[l, _r]) -> l
          None()         -> ""

      fn round_trip_digits(n: Int) -> Int =
        n |> digits |> undigits
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoStdMore", :entry_count, []) == 2
    assert apply(:"Cure.ErgoStdMore", :freq_a, []) == 3
    assert apply(:"Cure.ErgoStdMore", :split_left, [{:String, ~c"foo->bar"}]) == {:String, ~c"foo"}
    assert apply(:"Cure.ErgoStdMore", :split_left, [{:String, ~c"nope"}]) == {:String, ~c""}
    assert apply(:"Cure.ErgoStdMore", :round_trip_digits, [12_345]) == 12_345
    assert apply(:"Cure.ErgoStdMore", :round_trip_digits, [0]) == 0
  end

  test "operator placeholder lambdas (_ != \"\", _ * 2, _ + _)" do
    src = """
    mod ErgoOpPlaceholder
      use Std.List

      fn non_empty(xs: List(String)) -> List(String) = filter(xs, _ != "")
      fn doubled(xs: List(Int)) -> List(Int) = map(xs, _ * 2)
      fn total(xs: List(Int)) -> Int = foldl(xs, 0, _ + _)
    """

    assert {:ok, _} = Compiler.compile_and_load(src)

    assert apply(:"Cure.ErgoOpPlaceholder", :non_empty, [
             [{:String, ~c"a"}, {:String, ~c""}, {:String, ~c"b"}]
           ]) == [{:String, ~c"a"}, {:String, ~c"b"}]

    assert apply(:"Cure.ErgoOpPlaceholder", :doubled, [[1, 2, 3]]) == [2, 4, 6]
    assert apply(:"Cure.ErgoOpPlaceholder", :total, [[10, 20, 12]]) == 42
  end

  test "single-constructor ADT parameter destructuring" do
    src = """
    mod ErgoAdtParam
      type Box = Box(Int, Int)

      fn sum_box(Box(a, b): Box) -> Int = a + b
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoAdtParam", :sum_box, [{:Box, 19, 23}]) == 42
  end

  test "tuple literal patterns including negative integers" do
    src = """
    mod ErgoTupleLitPat
      fn classify(p: Tuple(Int, Int)) -> Int =
        match p
          %[-1, -1] -> 1
          %[0, y]   -> y
          _         -> 99
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoTupleLitPat", :classify, [{-1, -1}]) == 1
    assert apply(:"Cure.ErgoTupleLitPat", :classify, [{0, 42}]) == 42
    assert apply(:"Cure.ErgoTupleLitPat", :classify, [{3, 4}]) == 99
  end

  test "grouped multi-module use Std.{List, Map, Option, String}" do
    src = """
    mod ErgoMultiUse
      use Std.{List, Map, Option, String}

      fn run() -> Int =
        new()
        |> put(:a, length("hello"))
        |> fetch(:a)
        |> unwrap(0)
    """

    assert {:ok, _} = Compiler.compile_and_load(src)
    assert apply(:"Cure.ErgoMultiUse", :run, []) == 5
  end
end
