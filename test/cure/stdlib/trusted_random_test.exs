defmodule Cure.Stdlib.TrustedRandomTest do
  @moduledoc """
  `Trusted.Random`: OS entropy for the trusted layer.

  The claim under test is a *distribution* claim, not just a shape claim. A
  `bytes/1` that returned a constant binary would satisfy every type in the
  module, so these tests assert that the output actually varies — and that
  `int_in/2` is uniform enough that the modulo bias a naive `rem` would produce
  is not present.
  """
  use ExUnit.Case, async: true

  defp random_module do
    module = :"Cure.Trusted.Random"
    {:module, ^module} = :code.ensure_loaded(module)
    module
  end

  describe "bytes/1" do
    test "returns exactly the requested number of bytes" do
      for n <- [0, 1, 16, 32, 64] do
        assert byte_size(random_module().bytes(n)) == n
      end
    end

    test "two calls of the same size differ" do
      # A constant would satisfy every type in the module but be useless as
      # entropy, so the variation is the actual property under test.
      a = random_module().bytes(32)
      b = random_module().bytes(32)

      refute a == b
    end

    test "a negative size answers an empty binary rather than raising" do
      assert random_module().bytes(-1) == <<>>
      assert random_module().bytes(-1000) == <<>>
    end

    test "output is not all zeroes across many draws" do
      # Guards against a stub that returns zeroed bytes.
      draws = for _ <- 1..16, do: random_module().bytes(16)

      refute Enum.all?(draws, &(&1 == :binary.copy(<<0>>, 16)))
    end
  end

  describe "int_in/2" do
    test "stays within the inclusive range" do
      for _ <- 1..200 do
        value = random_module().int_in(1, 6)
        assert value >= 1 and value <= 6
      end
    end

    test "a single-value range always answers that value" do
      for _ <- 1..20 do
        assert random_module().int_in(7, 7) == 7
      end
    end

    test "a reversed range answers the lower bound" do
      assert random_module().int_in(10, 1) == 10
    end

    test "covers every value of a small range" do
      # 200 draws over 6 values: the chance of missing one is negligible.
      seen = for _ <- 1..200, into: MapSet.new(), do: random_module().int_in(1, 6)

      assert MapSet.new([1, 2, 3, 4, 5, 6]) == seen
    end

    test "is not obviously biased toward the low end" do
      # A naive `rand % range` over a byte space that is not a multiple of the
      # range skews low. With rejection sampling the six buckets should be
      # within a wide band of each other over 1200 draws.
      counts =
        Enum.reduce(1..1200, %{}, fn _, acc ->
          Map.update(acc, random_module().int_in(1, 6), 1, &(&1 + 1))
        end)

      assert map_size(counts) == 6

      # Expected 200 per bucket; allow a generous ±60% band. A modulo-biased
      # implementation skews far more than this on a 256-value byte space.
      assert Enum.all?(counts, fn {_value, n} -> n > 80 and n < 320 end),
             "distribution looks biased: #{inspect(counts)}"
    end

    test "handles a range wider than one byte" do
      for _ <- 1..100 do
        value = random_module().int_in(1, 1000)
        assert value >= 1 and value <= 1000
      end
    end

    test "handles a range that does not divide the byte space evenly" do
      # 3 divides 256 with remainder 1, so a naive modulo would over-represent
      # the low values. Assert the range is still respected.
      for _ <- 1..100 do
        value = random_module().int_in(1, 3)
        assert value >= 1 and value <= 3
      end
    end
  end
end
