defmodule Cure.Compiler.TipsTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler.Tips
  alias Cure.Diagnostic.Registry

  defp tip_rules(src), do: src |> Tips.analyze_source() |> Enum.map(& &1.payload.rule)

  test "every compiler tip rule has a distinct registered and explainable H-code" do
    codes = Tips.rule_codes()
    assert map_size(codes) == 21
    assert codes |> Map.values() |> Enum.uniq() |> length() == 21

    for {rule, code} <- codes do
      assert {:ok, entry} = Registry.fetch(code)
      assert entry.severity == :hint
      assert entry.key == rule
      assert entry.producers == [:tips]
      assert entry.converter == Cure.Compiler.Tips
      assert {:ok, explanation} = Registry.explain(code)
      assert explanation =~ "Compiler Tip"
    end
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

  test "@allow(:rule), @allow(:H0xx), and @allow(:tips) suppress compiler tips" do
    src = """
    mod M
      @allow(:zero_minus_to_negation)
      fn keep_zero_minus(x: Int) -> Int = 0 - x

      @allow(:H012)
      fn keep_zero_minus_by_code(x: Int) -> Int = 0 - x

      @allow(:tips)
      fn quiet(b: Bool) -> Int =
        match b
          true  -> 1
          false -> 0
    """

    assert Tips.analyze_source(src) == []
  end

  test "Cure.LSP.Server publishes compiler tips as severity 4 hints with distinct codes" do
    src = """
    mod LspTipsDemo
      fn neg(x: Int) -> Int = 0 - x
    """

    diags = Cure.LSP.Server.compute_diagnostics("file:///tmp/lsp_tips_demo.cure", src)
    assert Enum.any?(diags, &(&1["code"] == "H012" and &1["severity"] == 4))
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

  test "nested pickup in else branch suggests flattening into a single multi-clause pickup" do
    src = """
    mod M
      fn initial_mask(ch: Char) -> Int = pickup
        ch == '#' -> 0
        else -> pickup
          is_trace(ch) -> tile_mask(ch)
          else         -> 15
    """

    tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :nested_pickup_to_flat))
    assert length(tips) == 1
    msg = Cure.Diagnostic.message(hd(tips))
    assert msg =~ "nested `pickup` in the `else` branch"
    assert msg =~ "single flat `pickup` with 3 clauses"
    assert msg =~ "ch == '#'"
    assert msg =~ "is_trace(ch)"
    assert msg =~ "else -> ..."
  end

  test "deeply nested else -> pickup chains collapse into a single nested_pickup_to_flat tip" do
    src = """
    mod M
      fn classify(n: Int) -> Atom =
        pickup
          n < 0 -> :neg
          else -> pickup
            n == 0 -> :zero
            else -> pickup
              n < 10 -> :small
              else   -> :large
    """

    tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :nested_pickup_to_flat))
    assert length(tips) == 1
    assert Cure.Diagnostic.message(hd(tips)) =~ "single flat `pickup` with 4 clauses"
  end

  test "already-flat multi-clause pickup does not emit nested_pickup_to_flat" do
    src = """
    mod M
      fn initial_mask(ch: Char) -> Int = pickup
        ch == '#'    -> 0
        is_trace(ch) -> tile_mask(ch)
        else         -> 15
    """

    refute :nested_pickup_to_flat in tip_rules(src)
  end

  test "nested pickup inside match arm emits nested_pickup_to_flat without duplicate match_arm_pickup_to_guard" do
    src = """
    mod M
      fn f(x: Option(Int)) -> Int =
        match x
          None() -> 0
          Some(n) ->
            pickup
              n < 0 -> -1
              else -> pickup
                n == 0 -> 0
                else   -> 1
    """

    rules = tip_rules(src)
    assert :nested_pickup_to_flat in rules
    refute :match_arm_pickup_to_guard in rules
  end

  test "pickup dispatching on equality suggests match with pattern arms" do
    src = """
    mod M
      fn score(ch: Char) -> Int = pickup
        ch == '#' -> 0
        ch == '.' -> 1
        else      -> 2
    """

    tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :pickup_to_match))
    assert length(tips) == 1
    msg = Cure.Diagnostic.message(hd(tips))
    assert msg =~ "`pickup` dispatching on `ch`"
    assert msg =~ "`match ch` with pattern arms"
  end

  test "pickup dispatching on comparisons or compound guards suggests match with when guards" do
    src = """
    mod M
      fn classify(n: Int) -> Atom = pickup
        n < 0             -> :neg
        n >= 0 and n < 10 -> :small
        else              -> :large
    """

    tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :pickup_to_match))
    assert length(tips) == 1
    msg = Cure.Diagnostic.message(hd(tips))
    assert msg =~ "`pickup` dispatching on `n`"
    assert msg =~ "`match n` (with `when` guards)"
  end

  test "pickup dispatching on is_some / is_empty suggests match" do
    src = """
    mod M
      fn f(xs: List(Int)) -> Int = pickup
        is_empty(xs) -> 0
        else         -> 1

      fn g(o: Option(Int)) -> Int = pickup
        is_some(o) -> 1
        else       -> 0
    """

    tips = Tips.analyze_source(src) |> Enum.filter(&(&1.payload.rule == :pickup_to_match))
    assert length(tips) == 2
    assert Enum.any?(tips, &(Cure.Diagnostic.message(&1) =~ "`match xs` with pattern arms"))
    assert Enum.any?(tips, &(Cure.Diagnostic.message(&1) =~ "`match o` with pattern arms"))
  end

  test "bare Bool pickup and unrelated-predicate pickup do not emit pickup_to_match" do
    src = """
    mod M
      fn bare(flag: Bool) -> Int = pickup
        flag -> 1
        else -> 0

      fn unrelated(a: Int, b: Int) -> Int = pickup
        a == 0 -> 1
        b == 0 -> 2
        else   -> 3
    """

    refute :pickup_to_match in tip_rules(src)
  end

  test "pickup inside match arm emits match_arm_pickup_to_guard without duplicate pickup_to_match" do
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

    rules = tip_rules(src)
    assert :match_arm_pickup_to_guard in rules
    refute :pickup_to_match in rules
  end

  test "bool_pickup_to_logical_op skips multi-statement block branches and non-boolean nested pickups" do
    src = """
    mod M
      fn block_and(ok: Bool, x: Int) -> Bool =
        pickup
          ok ->
            let y = x + 1
            y > 0
          else -> false

      fn nested_else_pickup(i: Int, n: Int, a: Bool, b: Bool) -> Bool =
        pickup
          i >= n -> true
          else -> pickup
            a -> pickup
              b -> true
              else -> false
            else -> false
    """

    tips = Tips.analyze_source(src)
    refute Enum.any?(tips, &(&1.payload.rule == :bool_pickup_to_logical_op and &1.primary.span.start_line == 3))
    refute Enum.any?(tips, &(&1.payload.rule == :bool_pickup_to_logical_op and &1.primary.span.start_line == 10))
    assert Enum.any?(tips, &(&1.payload.rule == :nested_pickup_to_flat and &1.primary.span.start_line == 10))
  end

  test "pickup_to_match skips simple two-branch comparison/equality pickups" do
    src = """
    mod M
      fn min_int(a: Int, b: Int) -> Int = pickup
        a < b -> a
        else  -> b

      fn zero_or(v: Int, d: Int) -> Int = pickup
        v == 0 -> d
        else   -> v * 10 + d
    """

    refute :pickup_to_match in tip_rules(src)
  end

  test "match_arm_pickup_to_guard skips literal patterns because literal arms cannot carry when guards" do
    src = """
    mod M
      fn f(a: Int, b: Int) -> Int =
        match a
          1 ->
            pickup
              b == 0 -> 1
              else   -> -1
          _ -> 0
    """

    refute :match_arm_pickup_to_guard in tip_rules(src)
  end

  test "linear let chain tip requires contiguous single-use bindings" do
    src = """
    mod M
      fn reused(x: Int) -> Int =
        let a = f(x)
        let b = g(a)
        let c = h(b)
        k(c, a)
    """

    refute :nested_calls_to_pipe in tip_rules(src)
  end

  test "H020 suggests fenced ### doc block for 3+ line ## doc comments and points at the opening ## line" do
    src = """
    ## Module summary.
    ## More details about M.
    ## Even more details.
    mod M
      ## Function summary.
      ## Explains parameter x.
      ## Explains return value.
      fn id(x: Int) -> Int = x
    """

    tips = Tips.analyze_source(src)
    doc_tips = Enum.filter(tips, &(&1.payload.rule == :multiline_doc_to_fenced))
    assert length(doc_tips) == 2

    [mod_tip, fn_tip] = doc_tips
    assert mod_tip.code == "H020"
    assert mod_tip.primary.span.start_line == 1
    assert Cure.Diagnostic.message(mod_tip) =~ "a 3-line `##` doc block"
    assert Cure.Diagnostic.message(mod_tip) =~ "a fenced `### ... ###` doc block"

    assert fn_tip.code == "H020"
    assert fn_tip.primary.span.start_line == 5
  end

  test "H020 skips 1-line and 2-line ## doc comments and already-fenced ### blocks" do
    src = """
    ## One-line module doc.
    mod M
      ## Line 1.
      ## Line 2.
      fn two_lines(x: Int) -> Int = x

      ###
      Already fenced line 1.
      Already fenced line 2.
      Already fenced line 3.
      ###
      fn fenced(x: Int) -> Int = x
    """

    refute :multiline_doc_to_fenced in tip_rules(src)
  end

  test "H020 skips ## blocks whose body contains a ### line that would close the fence" do
    src = """
    mod M
      ## Overview.
      ## ### Details
      ## More details here.
      fn id(x: Int) -> Int = x
    """

    refute :multiline_doc_to_fenced in tip_rules(src)
  end

  test "H020 respects @allow(:H020) and @allow(:multiline_doc_to_fenced)" do
    src = """
    mod M
      ## Line 1.
      ## Line 2.
      ## Line 3.
      @allow(:H020)
      fn f(x: Int) -> Int = x

      ## Line 1.
      ## Line 2.
      ## Line 3.
      @allow(:multiline_doc_to_fenced)
      fn g(x: Int) -> Int = x
    """

    refute :multiline_doc_to_fenced in tip_rules(src)
  end

  test "H021 suggests bare Unit statement for non-final `let _: Unit = expr` in blocks" do
    src = """
    mod M
      fn main() -> Atom =
        let result: Int = 42
        let _: Unit = Std.Io.println("hello")
        let _: Unit = Std.Io.print_int(result)
        :ok
    """

    tips = Tips.analyze_source(src)
    unit_tips = Enum.filter(tips, &(&1.payload.rule == :unit_let_to_bare_stmt))
    assert length(unit_tips) == 2

    [t1, t2] = unit_tips
    assert t1.code == "H021"
    assert t1.primary.span.start_line == 4
    assert Cure.Diagnostic.message(t1) =~ "let _: Unit = Std.Io.println(\"hello\")"
    assert Cure.Diagnostic.message(t1) =~ "bare `Unit` statement"

    assert t2.code == "H021"
    assert t2.primary.span.start_line == 5
  end

  test "H021 skips unannotated `let _ =`, graded lets, let-in, do blocks, and checking-only RHS forms" do
    src = """
    mod M
      fn unannotated_discard(x: Int) -> Int =
        let _ = x + 1
        x

      fn graded_unit() -> Atom =
        let %0 _: Unit = Std.Io.println("erased")
        :ok

      fn let_in_expr() -> Atom =
        let _: Unit = Std.Io.println("inline") in :ok

      fn match_rhs(flag: Bool) -> Atom =
        let _: Unit =
          match flag
            true  -> Std.Io.println("yes")
            false -> Std.Io.println("no")
        :ok

      fn bare_already() -> Atom =
        Std.Io.println("clean")
        :ok
    """

    refute :unit_let_to_bare_stmt in tip_rules(src)
  end

  test "H021 respects @allow(:H021) and @allow(:unit_let_to_bare_stmt)" do
    src = """
    mod M
      @allow(:H021)
      fn f() -> Atom =
        let _: Unit = Std.Io.println("a")
        :ok

      @allow(:unit_let_to_bare_stmt)
      fn g() -> Atom =
        let _: Unit = Std.Io.println("b")
        :ok
    """

    refute :unit_let_to_bare_stmt in tip_rules(src)
  end
end
