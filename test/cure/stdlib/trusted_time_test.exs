defmodule Cure.Stdlib.TrustedTimeTest do
  @moduledoc """
  `Trusted.Time`: the monotonic clock and sleeping.

  The property that matters is the one `Std.Time` cannot offer: a reading that
  never goes backwards, so `elapsed_us/1` cannot underflow. These tests assert
  monotonicity, that sleeping actually takes time, and that the degenerate
  inputs (negative durations) are clamped rather than raising.
  """
  use ExUnit.Case, async: true

  defp time_module do
    module = :"Cure.Trusted.Time"
    {:module, ^module} = :code.ensure_loaded(module)
    module
  end

  describe "monotonic_us/0 and monotonic_ms/0" do
    test "return integers" do
      assert is_integer(time_module().monotonic_us())
      assert is_integer(time_module().monotonic_ms())
    end

    test "never go backwards across successive readings" do
      readings = for _ <- 1..50, do: time_module().monotonic_us()

      assert readings == Enum.sort(readings),
             "monotonic clock went backwards: #{inspect(readings)}"
    end

    test "milliseconds and microseconds agree in magnitude" do
      us = time_module().monotonic_us()
      ms = time_module().monotonic_ms()

      # Both read the same clock, so their ratio is ~1000. Allow a wide band for
      # the time between the two calls.
      assert div(us, 1000) >= ms - 1000
      assert div(us, 1000) <= ms + 1000
    end
  end

  describe "elapsed_us/1 and elapsed_ms/1" do
    test "elapsed_us is non-negative immediately after the reading" do
      start = time_module().monotonic_us()
      elapsed = time_module().elapsed_us(start)

      assert elapsed >= 0
    end

    test "elapsed_us measures a real sleep" do
      start = time_module().monotonic_us()
      time_module().sleep_ms(20)
      elapsed = time_module().elapsed_us(start)

      # A 20ms sleep must measure at least 20ms. The upper bound is generous
      # because a loaded CI machine can overshoot.
      assert elapsed >= 20_000
      assert elapsed < 5_000_000
    end

    test "elapsed_ms measures a real sleep" do
      start = time_module().monotonic_ms()
      time_module().sleep_ms(20)
      elapsed = time_module().elapsed_ms(start)

      assert elapsed >= 20
      assert elapsed < 5_000
    end

    test "elapsed_ms of a start in the future is negative, not an error" do
      # The function is a plain subtraction; a caller that passes a bogus start
      # gets a bogus answer rather than a crash. Documented behaviour.
      future = time_module().monotonic_ms() + 1_000_000

      assert time_module().elapsed_ms(future) < 0
    end
  end

  describe "sleep_ms/1" do
    test "returns unit" do
      assert time_module().sleep_ms(0) == :unit
    end

    test "actually blocks for at least the requested time" do
      start = time_module().monotonic_ms()
      time_module().sleep_ms(30)
      elapsed = time_module().elapsed_ms(start)

      assert elapsed >= 30
    end

    test "a negative duration is clamped to zero rather than raising" do
      start = time_module().monotonic_ms()
      assert time_module().sleep_ms(-1000) == :unit
      elapsed = time_module().elapsed_ms(start)

      # Clamped to 0, so it returns immediately.
      assert elapsed < 1000
    end
  end

  describe "sleep_us/1" do
    test "returns unit" do
      assert time_module().sleep_us(0) == :unit
    end

    test "a sub-millisecond request rounds up to 1ms rather than not sleeping" do
      start = time_module().monotonic_us()
      time_module().sleep_us(500)
      elapsed = time_module().elapsed_us(start)

      # `:timer.sleep/1` takes milliseconds; 500us rounds UP to 1ms. Truncating
      # to 0 would make the call a no-op, which is the more surprising answer.
      assert elapsed >= 1_000
    end

    test "a negative duration is clamped to zero rather than raising" do
      assert time_module().sleep_us(-500) == :unit
    end

    test "a whole number of milliseconds sleeps that long" do
      start = time_module().monotonic_ms()
      time_module().sleep_us(20_000)
      elapsed = time_module().elapsed_ms(start)

      assert elapsed >= 20
    end
  end
end
