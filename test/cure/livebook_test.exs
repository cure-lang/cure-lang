defmodule Cure.LivebookTest do
  # async: false -- evaluates Cure cells via `Cure.REPL.__submit__/2` which
  # loads the process-global `:"Cure.Repl.Session"` BEAM module.
  use ExUnit.Case, async: false

  use Cure.Livebook

  alias Cure.Livebook
  alias Cure.Livebook.Result

  setup do
    session = :"livebook_test_#{System.unique_integer([:positive])}"
    :ok = Livebook.reset(session)
    %{session: session}
  end

  describe "eval/2 and eval!/2" do
    test "evaluates expressions and captures both output and BEAM value", %{session: session} do
      res = Livebook.eval("1 + 2", session: session)

      assert %Result{status: :ok, kind: :expression, value: 3} = res
      assert res.output =~ "3"
      assert Result.ok?(res)
      assert is_integer(res.duration_us)
    end

    test "persists definitions across cells in the same session", %{session: session} do
      def_res = Livebook.eval("fn add(a: Int, b: Int) -> Int = a + b", session: session)
      assert %Result{status: :ok, kind: :definitions} = def_res
      assert def_res.output =~ "defined add/2"
      assert "add/2" in Livebook.defs(session)

      assert 42 == Livebook.eval!("add(20, 22)", session: session)
    end

    test "reset/1 clears session definitions", %{session: session} do
      _ = Livebook.eval("fn temp(x: Int) -> Int = x", session: session)
      assert "temp/1" in Livebook.defs(session)

      :ok = Livebook.reset(session)
      assert Livebook.defs(session) == []
    end

    test "honours silent, skip, and expected error tags", %{session: session} do
      silent = Livebook.eval("fn dbl(x: Int) -> Int = x * 2", session: session, tags: ["silent"])
      assert silent.status == :ok
      assert silent.output == ""
      assert Result.silent?(silent)
      assert 10 == Livebook.eval!("dbl(5)", session: session)

      skipped = Livebook.eval("nope()", session: session, tags: ["skip"])
      assert skipped.status == :skipped
      assert skipped.kind == :skipped

      expected = Livebook.eval("nope()", session: session, tags: ["E091"])
      assert expected.status == :ok
      assert expected.error_code == "E091"
    end

    test "eval!/2 raises on evaluation error", %{session: session} do
      assert_raise RuntimeError, ~r/Cure error/, fn ->
        Livebook.eval!("unknown_symbol()", session: session)
      end
    end
  end

  describe "~CURE sigil" do
    test "supports default, raw value (v), silent (s), and skip (k) modifiers" do
      Livebook.reset(:default)

      def_res = ~CURE"""
      fn triple(x: Int) -> Int = x * 3
      """s

      assert def_res.status == :ok
      assert def_res.output == ""

      val = ~CURE"""
      triple(14)
      """v

      assert val == 42

      res = ~CURE"""
      triple(3)
      """

      assert %Result{status: :ok, value: 9} = res

      skipped = ~CURE"""
      nope()
      """k

      assert skipped.status == :skipped
    end
  end

  describe "Inspect and Kino.Render" do
    test "Inspect formats expression, definition, skipped, and error results" do
      assert inspect(%Result{status: :ok, kind: :expression, value: 42}) ==
               "#Cure.Livebook.Result<42>"

      assert inspect(%Result{status: :skipped, kind: :skipped}) ==
               "#Cure.Livebook.Result<skipped>"

      assert inspect(%Result{status: :error, error_code: "E091"}) ==
               "#Cure.Livebook.Result<error E091>"
    end

    if Code.ensure_loaded?(Kino.Render) do
      test "Kino.Render produces valid Livebook output maps" do
        expr = %Result{status: :ok, kind: :expression, value: 42, output: "=> 42\n"}
        assert %{type: :tabs} = Kino.Render.to_livebook(expr)

        defs = %Result{status: :ok, kind: :definitions, output: "defined add/2\n"}
        assert %{type: :terminal_text} = Kino.Render.to_livebook(defs)

        skipped = %Result{status: :skipped, kind: :skipped}
        assert %{type: :markdown} = Kino.Render.to_livebook(skipped)

        err = %Result{status: :error, error_code: "E091", output: "unknown symbol"}
        assert %{type: :grid} = Kino.Render.to_livebook(err)

        silent = %Result{status: :ok, kind: :definitions, tags: MapSet.new(["silent"])}
        assert %{type: :ignored} = Kino.Render.to_livebook(silent)
      end
    end
  end

  if Code.ensure_loaded?(Cure.Livebook.SmartCell) do
    describe "Cure.Livebook.SmartCell" do
      alias Cure.Livebook.SmartCell

      test "generates Cure.Livebook.eval source for normal, silent, skip, and expect_error modes" do
        assert SmartCell.to_source(%{"source" => "1 + 1"}) == ~s|Cure.Livebook.eval("1 + 1")|

        assert SmartCell.to_source(%{"source" => "1 + 1", "mode" => "silent"}) ==
                 ~s|Cure.Livebook.eval("1 + 1", [tags: ["silent"]])|

        assert SmartCell.to_source(%{"source" => "nope()", "mode" => "skip"}) ==
                 ~s|Cure.Livebook.eval("nope()", [tags: ["skip"]])|

        assert SmartCell.to_source(%{
                 "source" => "nope()",
                 "mode" => "expect_error",
                 "expect_error" => "E091"
               }) == ~s|Cure.Livebook.eval("nope()", [tags: ["E091"]])|
      end

      test "binds raw BEAM value when assign_to is a valid variable name" do
        src = SmartCell.to_source(%{"source" => "20 + 22", "assign_to" => "answer"})
        assert src == ~s|answer = Cure.Livebook.eval!("20 + 22")|
      end

      test "includes non-default session option" do
        src = SmartCell.to_source(%{"source" => "1 + 1", "session" => "lab"})
        assert src == ~s|Cure.Livebook.eval("1 + 1", [session: "lab"])|
      end
    end
  end
end
