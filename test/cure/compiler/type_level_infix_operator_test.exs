defmodule Cure.Compiler.TypeLevelInfixOperatorTest do
  @moduledoc """
  Tests for parsing and elaborating custom and built-in infix operators
  (e.g. `++`, `<>`, `|>`, user precedence groups) in type-level argument
  positions (issue #89).
  """
  use ExUnit.Case, async: true

  alias Cure.Compiler.{Lexer, Parser}
  alias Cure.Elab.Program

  defp parse(src, opts \\ []) do
    {:ok, tokens} = Lexer.tokenize(src, emit_events: false)
    Parser.parse(tokens, [emit_events: false] ++ opts)
  end

  defp collect_nodes(node, acc \\ []) do
    acc = if is_tuple(node) and tuple_size(node) == 3, do: [node | acc], else: acc

    cond do
      is_tuple(node) -> Enum.reduce(Tuple.to_list(node), acc, &collect_nodes/2)
      is_list(node) -> Enum.reduce(node, acc, &collect_nodes/2)
      true -> acc
    end
  end

  describe "parser: custom and built-in infix operators in type-level arguments" do
    test "parses a custom infix operator `++` inside type-application arguments" do
      src = """
      mod M
        infix `++` : Concat
        fn f(xs: List(Int), ys: List(Int)) -> Equivalent(List(Int), xs ++ ys, ys ++ xs) =
          reflexive(xs ++ ys)
      """

      assert {:ok, ast} = parse(src)

      binops =
        ast
        |> collect_nodes()
        |> Enum.filter(fn
          {:binary_op, meta, _} -> Keyword.get(meta, :operator) == :++
          _ -> false
        end)

      assert length(binops) == 3
    end

    test "parses parenthesized chains of custom infix operators in type arguments" do
      src = """
      mod M
        infix `++` : Concat
        fn assoc(xs: List(Int), ys: List(Int), zs: List(Int)) -> Equivalent(List(Int), (xs ++ ys) ++ zs, xs ++ (ys ++ zs)) =
          reflexive((xs ++ ys) ++ zs)
      """

      assert {:ok, _ast} = parse(src)
    end

    test "parses list literals with custom infix operator in type arguments" do
      src = """
      mod M
        infix `++` : Concat
        fn id_left(xs: List(Int)) -> Equivalent(List(Int), [] ++ xs, xs) =
          reflexive(xs)
        fn lit_eq() -> Equivalent(List(Int), [1, 2] ++ [3], [1, 2, 3]) =
          reflexive([1, 2, 3])
      """

      assert {:ok, _ast} = parse(src)
    end

    test "parses custom infix operator inside indexed ADT constructor result arguments" do
      src = """
      mod M
        infix `++` : Concat
        type Tagged indices (xs: List(Int))
          tag : (a: List(Int)) -> (b: List(Int)) -> Tagged(a ++ b)
      """

      assert {:ok, _ast} = parse(src)
    end

    test "rejects undeclared custom infix operators in type arguments" do
      src = """
      mod M
        fn f(xs: List(Int), ys: List(Int)) -> Equivalent(List(Int), xs ++ ys, xs) =
          reflexive(xs)
      """

      assert {:error, _errors} = parse(src)
    end

    test "preserves ordinary type syntax (arrows, unions, dot projections)" do
      src = """
      mod M
        infix `++` : Concat
        fn f(a: Option(Int -> Bool), b: Option(Int | String)) -> Std.Option(Int) =
          None()
      """

      assert {:ok, _ast} = parse(src)
    end
  end

  describe "elaborator: end-to-end dependent types with infix operators" do
    test "elaborates custom `++` in Equivalent return type and parameter type" do
      src = """
      mod M
        use Std.List
        infix `++` : Concat
        fn `++`(xs: List(a), ys: List(a)) -> List(a) = Std.List.append(xs, ys)

        fn eq_refl(xs: List(Int), ys: List(Int)) -> Equivalent(List(Int), xs ++ ys, xs ++ ys) =
          reflexive(xs ++ ys)

        fn eq_param(
          xs: List(Int),
          ys: List(Int),
          p: Equivalent(List(Int), xs ++ ys, ys ++ xs)
        ) -> Equivalent(List(Int), xs ++ ys, ys ++ xs) =
          p
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "proves list append associativity by induction using custom `++`" do
      src = """
      mod M
        use Std.List
        use Std.Equivalent
        infix `++` : Concat
        fn `++`(xs: List(a), ys: List(a)) -> List(a) = Std.List.append(xs, ys)

        fn append_assoc(
          xs: List(Int),
          ys: List(Int),
          zs: List(Int)
        ) -> Equivalent(List(Int), (xs ++ ys) ++ zs, xs ++ (ys ++ zs)) =
          induction xs
            case Nil() => reflexive(ys ++ zs)
            case Cons(h, t, ih) => cong(fn(r) -> Cons(h, r), ih)
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "elaborates list literals and empty list with `++` in Equivalent" do
      src = """
      mod M
        use Std.List
        infix `++` : Concat
        fn `++`(xs: List(a), ys: List(a)) -> List(a) = Std.List.append(xs, ys)

        fn left_id(xs: List(Int)) -> Equivalent(List(Int), [] ++ xs, xs) =
          reflexive(xs)

        fn concrete_eq() -> Equivalent(List(Int), [1, 2] ++ [3], [1, 2, 3]) =
          reflexive([1, 2, 3])
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "elaborates custom `++` inside indexed ADT constructor result and typealias" do
      src = """
      mod M
        use Std.List
        infix `++` : Concat
        fn `++`(xs: List(Int), ys: List(Int)) -> List(Int) = Std.List.append(xs, ys)

        type Tagged indices (xs: List(Int))
          tag : (a: List(Int)) -> (b: List(Int)) -> Tagged(a ++ b)

        typealias AppendEq(xs: List(Int), ys: List(Int)) = Equivalent(List(Int), xs ++ ys, ys ++ xs)
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "elaborates custom `++` nested inside a function call in Equivalent" do
      src = """
      mod M
        use Std.List
        infix `++` : Concat
        fn `++`(xs: List(a), ys: List(a)) -> List(a) = Std.List.append(xs, ys)

        fn len_eq(xs: List(Int), ys: List(Int)) -> Equivalent(Int, Std.List.length(xs ++ ys), Std.List.length(xs ++ ys)) =
          reflexive(Std.List.length(xs ++ ys))
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "elaborates custom infix operator with custom precedencegroup" do
      src = """
      mod M
        precedencegroup CustomAdd
          associativity: left
          higher_than: Concat
        infix `<+>` : CustomAdd
        fn `<+>`(x: Int, y: Int) -> Int = x + y

        fn eq_custom(x: Int, y: Int) -> Equivalent(Int, x <+> y, x + y) =
          reflexive(x + y)
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "elaborates built-in `<>` and `|>` in Equivalent" do
      src = """
      mod M
        use Std.List

        fn inc(x: Int) -> Int = x + 1

        fn str_concat(a: String, b: String) -> Equivalent(String, a <> b, a <> b) =
          reflexive(a <> b)

        fn list_concat(xs: List(Int), ys: List(Int)) -> Equivalent(List(Int), xs <> ys, xs <> ys) =
          reflexive(xs <> ys)

        fn pipe_eq(x: Int) -> Equivalent(Int, x |> inc, inc(x)) =
          reflexive(inc(x))
      """

      assert {:ok, _env} = Program.elaborate(src)
    end
  end
end
