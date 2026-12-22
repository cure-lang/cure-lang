defmodule CureSiteWeb.EvalTest do
  use ExUnit.Case, async: false

  alias CureSiteWeb.Eval

  # The sandbox's default 2 s kill timer and 16M-word heap cap are the right
  # budget for the public playground, but these tests compile through the
  # full dependent pipeline, which needs more of both. A heap-cap kill
  # arrives as exit reason `:killed` -- indistinguishable from a timeout
  # kill -- so both limits are raised here. Neither limit is what the tests
  # are testing.
  @timeout_ms 60_000
  @max_heap_words 200_000_000

  test "compiles, loads, and runs main through the current compiler pipeline" do
    source = """
    mod SiteEvalCurrentCompiler
      fn main() -> Int = 40 + 2
    """

    assert {:ok, "", "42"} =
             Eval.eval(source, timeout_ms: @timeout_ms, max_heap_words: @max_heap_words)
  end

  test "renders a dependent compiler diagnostic" do
    source = """
    mod SiteEvalCurrentDiagnostic
      fn main() -> Int = missing_value
    """

    assert {:error, message} =
             Eval.eval(source, timeout_ms: @timeout_ms, max_heap_words: @max_heap_words)

    assert message =~ "UNKNOWN VALUE"
    assert message =~ "missing_value"
  end
end
