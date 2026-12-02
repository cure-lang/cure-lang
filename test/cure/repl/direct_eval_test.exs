defmodule Cure.REPL.DirectEvalTest do
  use ExUnit.Case, async: false

  alias Cure.REPL
  alias Cure.REPL.{DirectEval, Session}

  setup do
    Session.clear()
    on_exit(&Session.clear/0)
    :ok
  end

  describe "literals" do
    test "evaluates primitive literals directly" do
      state = REPL.__new_state__()

      assert {:ok, 42} = DirectEval.eval("42", state)
      assert {:ok, -5} = DirectEval.eval("-5", state)
      assert {:ok, 3.14} = DirectEval.eval("3.14", state)
      assert {:ok, "hello"} = DirectEval.eval("\"hello\"", state)
      assert {:ok, true} = DirectEval.eval("true", state)
      assert {:ok, false} = DirectEval.eval("false", state)
      assert {:ok, :ok} = DirectEval.eval(":ok", state)
      assert {:ok, nil} = DirectEval.eval("nil", state)
    end

    test "evaluates list literals directly" do
      state = REPL.__new_state__()

      assert {:ok, [1, 2, 3]} = DirectEval.eval("[1, 2, 3]", state)
      assert {:ok, [1, ["a", true]]} = DirectEval.eval("[1, [\"a\", true]]", state)
    end
  end

  describe "direct module calls" do
    test "evaluates qualified calls to loaded stdlib modules" do
      state = REPL.__new_state__()

      assert {:ok, 3} = DirectEval.eval("Std.List.length([1, 2, 3])", state)
      assert {:ok, 3} = DirectEval.eval("Cure.Std.List.length([1, 2, 3])", state)
      assert {:ok, [3, 2, 1]} = DirectEval.eval("Std.List.reverse([1, 2, 3])", state)
    end

    test "evaluates unqualified calls to imported modules" do
      state = REPL.__new_state__(uses: ["Std.List"])

      assert {:ok, 3} = DirectEval.eval("length([1, 2, 3])", state)
    end

    test "evaluates unqualified calls to compiled session definitions" do
      state = REPL.__new_state__()

      {:ok, _mod} =
        Session.compile([
          %{key: {:fn, "triple", 1, :public}, kind: :fn, label: "triple/1", source: "fn triple(x: Int) -> Int = x * 3"}
        ])

      state = %{
        state
        | defs: [
            %{
              key: {:fn, "triple", 1, :public},
              kind: :fn,
              label: "triple/1",
              source: "fn triple(x: Int) -> Int = x * 3"
            }
          ]
      }

      assert {:ok, 21} = DirectEval.eval("triple(7)", state)
    end
  end

  describe "fallback cases" do
    test "returns :fallback for expressions requiring compilation" do
      state = REPL.__new_state__()

      assert :fallback = DirectEval.eval("1 + 2", state)
      assert :fallback = DirectEval.eval("let x = 1\nx", state)
      assert :fallback = DirectEval.eval("missing_name", state)
      assert :fallback = DirectEval.eval("NoSuchMod.foo()", state)
      assert :fallback = DirectEval.eval("Std.List.no_such_fn(1)", state)
    end
  end
end
