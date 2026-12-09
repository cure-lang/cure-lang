defmodule Cure.Compiler.TipsTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler.Tips
  alias Cure.Diagnostic.Registry

  defp tip_rules(src), do: src |> Tips.analyze_source() |> Enum.map(& &1.payload.rule)

  test "H001 is registered and explainable in Diagnostic.Registry" do
    assert {:ok, entry} = Registry.fetch("H001")
    assert entry.severity == :hint
    assert entry.producers == [:tips]
    assert entry.converter == Cure.Compiler.Tips
    assert {:ok, explanation} = Registry.explain("H001")
    assert explanation =~ "Compiler Tip"
  end

  test "nested match on Option suggests binder pipe |x|>" do
    src = """
    mod M
      use Std.Option
      fn f(a: Option(Int), b: Int -> Option(Int)) -> Option(Int) =
        match a
          Some(x) ->
            match b(x)
              Some(y) -> Some(y + 1)
              None()  -> None()
          None() -> None()
    """

    tips = Tips.analyze_source(src)
    assert Enum.any?(tips, &(&1.payload.rule == :nested_match_to_bind_pipe))
    tip = Enum.find(tips, &(&1.payload.rule == :nested_match_to_bind_pipe))
    assert Cure.Diagnostic.message(tip) =~ "You have"
    assert Cure.Diagnostic.message(tip) =~ "|x|>"
  end

  test "deeply nested calls and linear let chains suggest |>" do
    nested = """
    mod M
      fn f(x: String) -> Int = length(reverse(characters(x)))
    """

    assert :nested_calls_to_pipe in tip_rules(nested)

    chained = """
    mod M
      fn parse(raw: String) -> List(Int) =
        let a = split_on(raw, '\\n')
        let b = map(a, trim)
        let c = filter(b, non_empty)
        map(c, to_int)
    """

    assert :nested_calls_to_pipe in tip_rules(chained)
  end

  test "match on true/false suggests pickup" do
    src = """
    mod M
      fn f(b: Bool) -> Int =
        match b
          true  -> 1
          false -> 0
    """

    assert :bool_match_to_pickup in tip_rules(src)
  end

  test "pickup returning false/true suggests and/or" do
    src = """
    mod M
      fn both(a: Bool, b: Bool) -> Bool =
        pickup
          a    -> b
          else -> false

      fn either(a: Bool, b: Bool) -> Bool =
        pickup
          a    -> true
          else -> b
    """

    tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :bool_pickup_to_logical_op))
    assert length(tips) == 2
    assert Enum.any?(tips, &(Cure.Diagnostic.message(&1) =~ "a and b"))
    assert Enum.any?(tips, &(Cure.Diagnostic.message(&1) =~ "a or b"))
  end

  test "nested boolean pickup chain collapses into a single a and b and c tip" do
    src = """
    mod M
      fn all_four(a: Bool, b: Bool, c: Bool, d: Bool) -> Bool =
        pickup
          a ->
            pickup
              b ->
                pickup
                  c -> d
                  else -> false
              else -> false
          else -> false
    """

    tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :bool_pickup_to_logical_op))
    assert length(tips) == 1
    assert hd(tips).payload.rewrite == "`a and b and c and d`"
  end

  test "boolean pickup inside match arm emits bool_pickup_to_logical_op without duplicate match_arm_pickup_to_guard" do
    src = """
    mod M
      fn has_char(xs: List(Char), c: Char) -> Bool =
        match xs
          [] -> false
          [h | t] ->
            pickup
              h == c -> true
              else -> has_char(t, c)
    """

    rules = tip_rules(src)
    assert :bool_pickup_to_logical_op in rules
    refute :match_arm_pickup_to_guard in rules
  end

  test "single-field tuple unpack suggests .1 / .2 projection" do
    src = """
    mod M
      fn fst(p: Tuple(Int, Int)) -> Int =
        let %[x, _y] = p
        x
    """

    tips = Tips.analyze_source(src)
    tip = Enum.find(tips, &(&1.payload.rule == :tuple_unpack_to_projection))
    assert tip
    assert Cure.Diagnostic.message(tip) =~ "p.1"
  end

  test "Option match for is_some and unwrap suggests Std.Option helpers" do
    src = """
    mod M
      use Std.Option
      fn has(o: Option(Int)) -> Bool =
        match o
          Some(_) -> true
          None()  -> false

      fn get_or_zero(o: Option(Int)) -> Int =
        match o
          Some(v) -> v
          None()  -> 0
    """

    tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :option_match_to_helper))
    assert length(tips) == 2
    assert Enum.any?(tips, &(Cure.Diagnostic.message(&1) =~ "Std.Option.is_some"))
    assert Enum.any?(tips, &(Cure.Diagnostic.message(&1) =~ "Std.Option.unwrap"))
  end

  test "pickup inside match arm suggests when guard" do
    src = """
    mod M
      fn nth_char(cs: List(Char), n: Int) -> Char =
        match cs
          [] -> '?'
          [c | rest] ->
            pickup
              n <= 1 -> c
              else   -> nth_char(rest, n - 1)
    """

    assert :match_arm_pickup_to_guard in tip_rules(src)
  end

  test "whole-body match on single param suggests multi-clause fn" do
    src = """
    mod M
      fn is_nil(xs: List(Int)) -> Bool =
        match xs
          [] -> true
          _  -> false
    """

    assert :body_match_to_multi_clause in tip_rules(src)
  end

  test "single-constructor multi-field type suggests rec" do
    src = """
    mod M
      type Params = Params(String, Int, Int)
    """

    assert :single_ctor_type_to_record in tip_rules(src)
  end

  test "0 - x suggests unary -x" do
    src = """
    mod M
      fn neg(x: Int) -> Int = 0 - x
    """

    tips = Tips.analyze_source(src)
    tip = Enum.find(tips, &(&1.payload.rule == :zero_minus_to_negation))
    assert tip
    assert Cure.Diagnostic.message(tip) =~ "`-x`"
  end

  test "nested cons [a | [b | rest]] suggests [a, b | rest]" do
    src = """
    mod M
      fn two(xs: List(Int)) -> Int =
        match xs
          [a | [b | _rest]] -> a + b
          _ -> 0
    """

    assert :nested_cons_to_multi_head in tip_rules(src)
  end

  test "already-written multi-head cons [a, b | rest] and [a, b, c, d | rest] do not re-trigger nested_cons_to_multi_head" do
    src = """
    mod M
      fn head_sum(xs: List(Int)) -> Int =
        match xs
          [a, b, c, d | _rest] -> a + b + c + d
          [a, b | _rest] -> a + b
          _ -> 0

      fn prepend_two(a: Int, b: Int, rest: List(Int)) -> List(Int) =
        [a, b | rest]
    """

    refute :nested_cons_to_multi_head in tip_rules(src)
  end

  test "deeply nested cons [a | [b | [c | rest]]] emits a single tip for the full chain" do
    src = """
    mod M
      fn three(xs: List(Int)) -> Int =
        match xs
          [a | [b | [c | _rest]]] -> a + b + c
          _ -> 0
    """

    tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :nested_cons_to_multi_head))
    assert length(tips) == 1
    assert hd(tips).payload.rewrite == "`[a, b, c | _rest]`"
  end

  test "eta_wrapper_to_bare_fn skips qualified and polymorphic callees that cannot be passed bare" do
    src = """
    mod M
      use Std.List
      fn my_id({T: Type}, x: T) -> T = x
      fn inc(x: Int) -> Int = x + 1

      fn widths(grid: List(List(Int))) -> List(Int) = map(grid, fn(row) -> Std.List.length(row))
      fn mirror(grid: List(List(Int))) -> List(List(Int)) = map(grid, fn(row) -> reverse(row))
      fn same(xs: List(Int)) -> List(Int) = map(xs, fn(x) -> my_id(x))
      fn bumped(xs: List(Int)) -> List(Int) = map(xs, fn(x) -> inc(x))
    """

    eta_tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :eta_wrapper_to_bare_fn))
    assert length(eta_tips) == 1
    assert hd(eta_tips).payload.rewrite == "`inc`"
  end

  test "raw @extern(:file, :read_file, 1) suggests Trusted.File.read/1" do
    src = """
    mod Day1
      @extern(:file, :read_file, 1)
      fn raw_read_file(path: List(Char)) -> Tuple
    """

    assert :raw_file_extern_to_trusted in tip_rules(src)
  end

  test "stdlib idioms and map(filter(...)) tips fire" do
    src = """
    mod M
      fn c(xs: List(Int), p: Int -> Bool) -> Int = length(filter(xs, p))
      fn r(s: String) -> String = from_characters(reverse(characters(s)))
      fn m(xs: List(Int), p: Int -> Bool, f: Int -> Int) -> List(Int) = map(filter(xs, p), f)
      fn t(a: Int, b: Int) -> Unit = assert_eq(a == b, false)
    """

    rules = tip_rules(src)
    assert :stdlib_idiom in rules
    assert :list_pipeline_to_comprehension in rules
  end

  test "@allow(:rule) and @allow(:tips) suppress compiler tips" do
    src = """
    mod M
      @allow(:zero_minus_to_negation)
      fn keep_zero_minus(x: Int) -> Int = 0 - x

      @allow(:tips)
      fn quiet(b: Bool) -> Int =
        match b
          true  -> 1
          false -> 0
    """

    assert Tips.analyze_source(src) == []
  end

  test "Cure.LSP.Server publishes compiler tips as severity 4 hints" do
    src = """
    mod LspTipsDemo
      fn neg(x: Int) -> Int = 0 - x
    """

    diags = Cure.LSP.Server.compute_diagnostics("file:///tmp/lsp_tips_demo.cure", src)
    assert Enum.any?(diags, &(&1["code"] == "H001" and &1["severity"] == 4))
  end

  test "consecutive use Std.* imports suggest grouped use Std.{...}" do
    src = """
    mod M
      use Std.Io
      use Std.String
      use Std.List

      fn f(x: Int) -> Int = x
    """

    tips = Tips.analyze_source(src)
    tip = Enum.find(tips, &(&1.payload.rule == :consecutive_uses_to_group))
    assert tip
    assert Cure.Diagnostic.message(tip) =~ "use Std.{Io, String, List}"
  end

  test "compiler tip terminal rendering uses dark blue header, aqua pointers, and a single pointer line" do
    src = """
    mod M
      fn nth_char(cs: List(Char), n: Int) -> Char =
        match cs
          [] -> '?'
          [c | rest] ->
            pickup
              n <= 1 -> c
              else   -> nth_char(rest, n - 1)
    """

    path = "day1_2.cure"
    tips = Tips.analyze_source(src, file: path)
    tip = Enum.find(tips, &(&1.payload.rule == :match_arm_pickup_to_guard))
    assert tip

    registry =
      Cure.Diagnostic.SourceRegistry.new()
      |> Cure.Diagnostic.SourceRegistry.register(path, src, path)

    plain = Cure.Diagnostic.Renderer.plain(tip, registry, width: 120)
    ansi = Cure.Diagnostic.Renderer.terminal(tip, registry, width: 120, color: :always)

    assert ansi =~ IO.ANSI.blue() <> "-- COMPILER TIP"
    assert ansi =~ IO.ANSI.cyan() <> ">" <> IO.ANSI.reset()
    assert ansi =~ IO.ANSI.cyan() <> "^^^"
    refute ansi =~ IO.ANSI.red()

    pointer_lines = plain |> String.split("\n") |> Enum.filter(&String.contains?(&1, "^"))
    assert length(pointer_lines) == 1
  end
end
