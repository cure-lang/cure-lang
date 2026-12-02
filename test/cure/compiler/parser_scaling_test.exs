defmodule Cure.Compiler.ParserScalingTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler.{Lexer, Parser}

  # Token lookup must be O(1). When it is not (e.g. `length/1` per peek plus
  # `Enum.at/2` into a list), parsing is O(n^2) and per-token work grows with
  # file size — which is what this test pins down.
  #
  # We measure BEAM process reductions rather than wall-clock `:timer.tc` so the
  # assertion separates O(n) from O(n^2) deterministically, independent of CI VM
  # scheduler jitter or GC heap-resizing differences between Linux and macOS.
  #
  # Ratios for a 4x larger input: linear ~4x, quadratic ~16x. The 8x bound sits
  # between the two so the test separates the algorithms rather than the machine.
  @growth_factor 4
  @max_ratio 8

  defp source(fn_count) do
    body =
      for i <- 1..fn_count do
        "  fn f#{i}(a: Int, b: Int) -> Int = a + b * #{i}"
      end
      |> Enum.join("\n")

    "mod ScalingProbe\n" <> body <> "\n"
  end

  defp parse_reductions(fn_count) do
    {:ok, toks} = Lexer.tokenize(source(fn_count))
    # Warm up so any first-call table initialization is not counted.
    {:ok, _} = Parser.parse(toks, emit_events: false)

    {:reductions, before_reds} = Process.info(self(), :reductions)
    {:ok, _ast} = Parser.parse(toks, emit_events: false)
    {:reductions, after_reds} = Process.info(self(), :reductions)

    {after_reds - before_reds, length(toks)}
  end

  test "parse work grows about linearly with token count" do
    small = 150
    large = small * @growth_factor

    {small_reds, small_tokens} = parse_reductions(small)
    {large_reds, large_tokens} = parse_reductions(large)

    # Guard the premise: the big input really is ~@growth_factor bigger.
    token_ratio = large_tokens / small_tokens
    assert_in_delta token_ratio, @growth_factor, 0.5

    work_ratio = large_reds / max(small_reds, 1)

    assert work_ratio < @max_ratio, """
    Parse reductions scale super-linearly with input size.

      #{small_tokens} tokens: #{small_reds} reductions \
    (#{Float.round(small_reds / small_tokens, 2)} reds/token)
      #{large_tokens} tokens: #{large_reds} reductions \
    (#{Float.round(large_reds / large_tokens, 2)} reds/token)

    work ratio #{Float.round(work_ratio, 1)}x for a #{Float.round(token_ratio, 1)}x \
    bigger input (linear ~#{@growth_factor}x, quadratic ~#{@growth_factor * @growth_factor}x).
    """
  end
end
