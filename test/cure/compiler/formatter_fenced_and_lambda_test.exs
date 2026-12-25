defmodule Cure.Compiler.FormatterFencedAndLambdaTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler.Formatter

  test "multi-line lambda with multi-statement block body round-trips cleanly" do
    src = """
    mod LambdaBlockFmt
      use Std.List

      fn ids(pairs: List(Tuple(Int, Int))) -> List(Int) =
        let id_of = fn(pair) ->
          let %[id, _count] = pair
          id
        map(pairs, id_of)
    """

    assert {:ok, formatted} = Formatter.format_algebra(src)
    assert formatted =~ "let id_of = fn(pair) ->\n      let %[id, _count] = pair\n      id"
    assert {:ok, ^formatted} = Formatter.format_algebra(formatted)
  end

  test "fenced ### module doc before use preserves ### fence and round-trips" do
    src = """
    mod FencedLead
      ###
      Module title.

      Second paragraph.
      ###

      use Std.List

      ## Function doc.
      fn f(x: Int) -> Int = x + 1
    """

    assert {:ok, formatted} = Formatter.format_algebra(src)
    assert formatted =~ "###\n  Module title.\n\n  Second paragraph.\n  ###"
    assert formatted =~ "## Function doc."
    assert {:ok, ^formatted} = Formatter.format_algebra(formatted)
  end

  test "fenced ### block after use and before # banner never fuses into function ## doc" do
    src = """
    mod FencedAfterUse
      use Std.List

      ###
      Advent of Code header.

      Second paragraph.
      ###

      # Section banner
      ## Function doc.
      fn f(x: Int) -> Int = x + 1
    """

    assert {:ok, formatted} = Formatter.format_algebra(src)
    assert formatted =~ "###\n  Advent of Code header.\n\n  Second paragraph.\n  ###"
    assert formatted =~ "# Section banner\n  ## Function doc.\n  fn f"
    assert {:ok, ^formatted} = Formatter.format_algebra(formatted)
  end

  test "consecutive use imports stay grouped as a tight block without blank lines" do
    src = """
    mod TightUses
      use Std.Io
      use Std.String
      use Std.List
      use Std.Map

      fn f(x: Int) -> Int = x + 1
    """

    assert {:ok, formatted} = Formatter.format_algebra(src)
    assert formatted =~ "  use Std.Io\n  use Std.String\n  use Std.List\n  use Std.Map\n\n  fn f"
    assert {:ok, ^formatted} = Formatter.format_algebra(formatted)
  end

  test "grouped use Std.{Io, String, List, Map} round-trips cleanly" do
    src = """
    mod GroupedUse
      use Std.{Io, String, List, Map}

      fn f(x: Int) -> Int = x + 1
    """

    assert {:ok, formatted} = Formatter.format_algebra(src)
    assert formatted =~ "use Std.{Io, String, List, Map}"
    assert {:ok, ^formatted} = Formatter.format_algebra(formatted)
  end

  test "a multi-element cons pattern keeps its surface form and round-trips" do
    # Regression: `[a, b | rest]` parses as nested conses (`[a | [b | rest]]`).
    # The printer used to render the nesting verbatim, producing a structurally
    # different AST and failing round-trip verification with `:ast_mismatch`.
    src = """
    mod ConsPattern
      fn f(xs: List(Int)) -> Int =
        match xs
          [] -> 0
          [a, b | rest] -> a + b
    """

    assert {:ok, formatted} = Formatter.format_algebra(src)
    assert formatted =~ "[a, b | rest]"
    refute formatted =~ "[a | [b | rest]]"
    assert {:ok, ^formatted} = Formatter.format_algebra(formatted)
  end

  test "a three-element cons pattern flattens too" do
    src = """
    mod ConsPattern3
      fn f(xs: List(Int)) -> Int =
        match xs
          [] -> 0
          [a, b, c | rest] -> a + b + c
    """

    assert {:ok, formatted} = Formatter.format_algebra(src)
    assert formatted =~ "[a, b, c | rest]"
    assert {:ok, ^formatted} = Formatter.format_algebra(formatted)
  end

  test "a fenced doc block in a proof container survives formatting" do
    src = """
    proof P
      ###
      A doc block.
      ###

      fn refl_int(x: Int) -> Equivalent(Int, x, x) = reflexive(x)
    """

    assert {:ok, formatted} = Formatter.format_algebra(src)
    assert formatted =~ "###\n  A doc block.\n  ###"
    assert {:ok, ^formatted} = Formatter.format_algebra(formatted)
  end
end
