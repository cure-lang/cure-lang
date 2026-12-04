defmodule Cure.Compiler.ComparisonTypeArgParseTest do
  use ExUnit.Case, async: true
  alias Cure.Compiler.{Lexer, Parser}
  alias Cure.MetaAST.Metadata

  # A decidable-boolean reflection type like `IsTrue(claim: Bool)` is applied to
  # a *comparison* in ordinary type positions: `-> IsTrue(5 > 0)`. Comparison and
  # boolean-connective operators must therefore parse inside a type-application
  # argument, producing the same `{:binary_op, ...}` node the expression parser
  # yields — so the index elaborator can route it through the term elaborator.

  defp parse_decl(src) do
    {:ok, toks} = Lexer.tokenize(src, emit_events: false)

    with {:ok, ast} <- Parser.parse(toks, emit_events: false),
         do: {:ok, Metadata.strip_diagnostics(ast)}
  end

  defp collect(node, acc) do
    acc = if is_tuple(node) and tuple_size(node) == 3, do: [node | acc], else: acc

    cond do
      is_tuple(node) -> Enum.reduce(Tuple.to_list(node), acc, &collect/2)
      is_list(node) -> Enum.reduce(node, acc, &collect/2)
      true -> acc
    end
  end

  defp type_app_arg(ast, name) do
    collect(ast, [])
    |> Enum.find_value(fn
      {:function_call, [name: ^name], [arg]} -> arg
      _ -> nil
    end)
  end

  defp type_app_args(ast, name) do
    collect(ast, [])
    |> Enum.find_value(fn
      {:function_call, [name: ^name], args} when length(args) > 1 -> args
      _ -> nil
    end)
  end

  test "a comparison parses as a type-application argument" do
    src = """
    mod M
      fn five_is_positive() -> IsTrue(5 > 0) = Confirmed()
    """

    {:ok, ast} = parse_decl(src)
    arg = type_app_arg(ast, "IsTrue")

    assert {:binary_op, meta, [left, right]} = arg
    assert Keyword.get(meta, :category) == :comparison
    assert Keyword.get(meta, :operator) == :>
    assert {:literal, _, 5} = left
    assert {:literal, _, 0} = right
  end

  test "a variable comparison parses as a type-application argument" do
    src = """
    mod M
      fn is_pos(n: Int) -> IsTrue(n > 0) = Confirmed()
    """

    {:ok, ast} = parse_decl(src)
    arg = type_app_arg(ast, "IsTrue")

    assert {:binary_op, meta, [{:variable, _, "n"}, {:literal, _, 0}]} = arg
    assert Keyword.get(meta, :operator) == :>
  end

  test "a boolean conjunction of comparisons parses as a type-application argument" do
    src = """
    mod M
      fn in_range(p: Int) -> IsTrue(0 <= p and p <= 100) = Confirmed()
    """

    {:ok, ast} = parse_decl(src)
    arg = type_app_arg(ast, "IsTrue")

    assert {:binary_op, and_meta, [lhs, rhs]} = arg
    assert Keyword.get(and_meta, :category) == :boolean
    assert Keyword.get(and_meta, :operator) == :and
    assert {:binary_op, l_meta, _} = lhs
    assert Keyword.get(l_meta, :operator) == :<=
    assert {:binary_op, r_meta, _} = rhs
    assert Keyword.get(r_meta, :operator) == :<=
  end

  test "an ordinary type application is unchanged (no comparison)" do
    src = """
    mod M
      type Vector(a: Type) indices (n: Nat)
        empty : Vector(a, Z)
    """

    {:ok, ast} = parse_decl(src)
    # `Vector(a, Z)` still parses as a plain type application with variable args.
    node =
      collect(ast, [])
      |> Enum.find(fn
        {:function_call, [name: "Vector"], [_, _]} -> true
        _ -> false
      end)

    assert {:function_call, [name: "Vector"], [{:variable, _, "a"}, {:variable, _, "Z"}]} = node
  end

  # Arithmetic inside a proposition's arguments.
  #
  # A proposition over `Z_q` — or any integer invariant — necessarily mentions
  # arithmetic. Before the trigger set admitted the term arithmetic operators,
  # the type grammar read `Equivalent(Int, h, h + 1)` as THREE type arguments
  # (stopping the third at `h`) and reported `Type arguments need a comma`, so
  # no such proposition could be written at all. These tests pin the parse: the
  # argument must come back as the same `{:binary_op, ...}` node the expression
  # parser produces, so the index lowerer sees a term rather than a type.
  test "an arithmetic expression parses as a type-application argument" do
    src = """
    mod M
      fn bad(h: Int) -> Equivalent(Int, h, h + 1) = reflexive(h)
    """

    {:ok, ast} = parse_decl(src)
    [_carrier, _left, right] = type_app_args(ast, "Equivalent")

    assert {:binary_op, meta, [{:variable, _, "h"}, {:literal, _, 1}]} = right
    assert Keyword.get(meta, :operator) == :+
  end

  test "a nested arithmetic expression parses as a type-application argument" do
    src = """
    mod M
      fn f(a: Int, b: Int) -> Equivalent(Int, a * b + 1, b * a + 1) = reflexive(a * b + 1)
    """

    {:ok, ast} = parse_decl(src)
    [_carrier, left, right] = type_app_args(ast, "Equivalent")

    # `a * b + 1` is `(a * b) + 1` — the term precedence ladder applies inside a
    # type-application argument exactly as it does in an expression.
    assert {:binary_op, plus_meta, [{:binary_op, mul_meta, _}, {:literal, _, 1}]} = left
    assert Keyword.get(plus_meta, :operator) == :+
    assert Keyword.get(mul_meta, :operator) == :*
    assert {:binary_op, _, _} = right
  end

  test "a term-level application parses as a type-application argument" do
    src = """
    mod M
      fn f(h: Int) -> Equivalent(Int, add(h, 1), add(h, 1)) = reflexive(add(h, 1))
    """

    {:ok, ast} = parse_decl(src)
    [_carrier, left, _right] = type_app_args(ast, "Equivalent")

    # The argument is reparsed by the expression parser, so `1` arrives as a
    # scoped variable node rather than a type-position literal — the index
    # lowerer's numeric path handles it.
    assert {:function_call, [name: "add"], [{:variable, _, "h"}, {:variable, _, "1"}]} = left
  end

  test "an arithmetic proposition in a refinement type still parses" do
    src = """
    mod M
      fn f(x: Int) -> {n: Int | n + 1 > 0} = x
    """

    {:ok, ast} = parse_decl(src)

    assert {:refinement_type, _, [_base, {:binary_op, meta, _}]} =
             collect(ast, [])
             |> Enum.find(fn
               {:refinement_type, _, _} -> true
               _ -> false
             end)

    assert Keyword.get(meta, :operator) == :>
  end
end
