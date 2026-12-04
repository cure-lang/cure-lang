defmodule Cure.Audit.TrustedTest do
  @moduledoc """
  Phase 3 gate: the trust contract for the `Trusted.*` layer.

  A rule that never fires is not a rule. These tests therefore do two things:

    * assert the **real** `lib/trusted/` layer satisfies T1-T3, and
    * feed each rule a synthetic source that violates it, proving the check
      actually detects what it claims to.

  The second half is the important one: `check/1` returning `[]` on the real
  layer is only evidence of compliance if the same code path rejects a bad
  module.
  """
  use ExUnit.Case, async: true

  alias Cure.Audit.Trusted

  defp violations_for(source) do
    {:ok, tokens} = Cure.Compiler.Lexer.tokenize(source, emit_events: false)
    {:ok, ast} = Cure.Compiler.Parser.parse(tokens, emit_events: false)
    Trusted.violations_for("synthetic.cure", ast, source)
  end

  defp rules(violations), do: violations |> Enum.map(& &1.rule) |> Enum.uniq()

  describe "the real trusted layer" do
    test "satisfies T1, T2, and T3" do
      result = Trusted.check()

      assert result.modules != [], "expected to find lib/trusted/*.cure"
      assert result.violations == [], "trust contract violations: #{inspect(result.violations)}"
    end

    test "discovers every trusted module" do
      assert "Trusted.Error" in Trusted.check().modules
      assert "Trusted.File" in Trusted.check().modules
      assert "Trusted.Probe" in Trusted.check().modules
    end

    test "every discovered module is actually named Trusted.*" do
      assert Enum.all?(Trusted.check().modules, &String.starts_with?(&1, "Trusted."))
    end
  end

  describe "T1 -- the public surface is total" do
    test "rejects a public function returning a bare Tuple" do
      violations =
        violations_for("""
        mod Trusted.Bad
          ## Trust: `:file.read_file/1` answers `{ok, Binary} | {error, Atom}`.
          @extern(:file, :read_file, 1)
          fn raw(path: List(Char)) -> Tuple
        """)

      assert :t1_untotal_surface in rules(violations)
      assert Enum.any?(violations, &(&1.detail == "raw returns bare Tuple"))
    end

    test "rejects a public function returning a bare Binary" do
      violations =
        violations_for("""
        mod Trusted.Bad
          fn bytes(path: Binary) -> Binary = path
        """)

      assert :t1_untotal_surface in rules(violations)
    end

    test "accepts a local function returning a bare Tuple" do
      # The boundary itself is allowed to be untotal; the public wrapper that
      # decodes it is what carries the obligation.
      violations =
        violations_for("""
        mod Trusted.Ok
          use Std.Result
          ## Trust: `:file.read_file/1` answers `{ok, Binary} | {error, Atom}`.
          @extern(:file, :read_file, 1)
          local fn raw(path: List(Char)) -> Tuple

          fn read(path: String) -> Result(String, Atom) = Error(:unavailable)
        """)

      assert violations == []
    end

    test "accepts a Result whose payload is a carrier" do
      violations =
        violations_for("""
        mod Trusted.Ok
          use Std.Result
          fn read(path: String) -> Result(Tuple, Atom) = Error(:unavailable)
        """)

      refute :t1_untotal_surface in rules(violations)
    end

    test "accepts a Binary pass-through to an extern that returns Binary" do
      # `bytes/1` in `Trusted.Random`: `:crypto.strong_rand_bytes/1` either
      # returns exactly the requested bytes or raises, so there is no failure to
      # put in a `Result`. A `Binary` can genuinely BE the value.
      violations =
        violations_for("""
        mod Trusted.Ok
          ## Trust: `:crypto.strong_rand_bytes/1` answers exactly n bytes.
          @extern(:crypto, :strong_rand_bytes, 1)
          local fn raw(size: Int) -> Binary

          fn bytes(n: Int) -> Binary = raw(n)
        """)

      assert violations == []
    end

    test "rejects a Tuple pass-through, because a Tuple is never a terminal value" do
      # A `Tuple` is always a foreign reply whose shape the caller must project.
      # Allowing a pass-through would hand out an undecoded reply.
      violations =
        violations_for("""
        mod Trusted.Bad
          ## Trust: `:file.read_file/1` answers `{ok, Binary} | {error, Atom}`.
          @extern(:file, :read_file, 1)
          local fn raw(p: List(Char)) -> Tuple

          fn read(p: List(Char)) -> Tuple = raw(p)
        """)

      assert :t1_untotal_surface in rules(violations)
      assert Enum.any?(violations, &(&1.detail == "read returns bare Tuple"))
    end

    test "rejects a block-bodied Binary function, which is not a pass-through" do
      violations =
        violations_for("""
        mod Trusted.Bad
          ## Trust: `:crypto.strong_rand_bytes/1` answers exactly n bytes.
          @extern(:crypto, :strong_rand_bytes, 1)
          local fn raw(size: Int) -> Binary

          fn bytes(n: Int) -> Binary =
            match n < 0
              true -> raw(0)
              false -> raw(n)
        """)

      assert :t1_untotal_surface in rules(violations)
    end
  end

  describe "T2 -- every boundary type is declared" do
    test "rejects an extern with no ## Trust: block" do
      violations =
        violations_for("""
        mod Trusted.Bad
          use Std.Result
          @extern(:file, :read_file, 1)
          local fn raw(path: List(Char)) -> Tuple

          fn read(path: String) -> Result(String, Atom) = Error(:unavailable)
        """)

      assert :t2_undeclared_boundary in rules(violations)
      assert Enum.any?(violations, &String.starts_with?(&1.detail, "raw has no valid attached"))
    end

    test "accepts an extern with a ## Trust: block" do
      violations =
        violations_for("""
        mod Trusted.Ok
          use Std.Result
          ## Trust: `:file.read_file/1` answers `{ok, Binary} | {error, Atom}`.
          @extern(:file, :read_file, 1)
          local fn raw(path: List(Char)) -> Tuple

          fn read(path: String) -> Result(String, Atom) = Error(:unavailable)
        """)

      assert violations == []
    end

    test "rejects a second extern whose Trust block is missing" do
      violations =
        violations_for("""
        mod Trusted.Bad
          ## Trust: `:file.read_file/1` answers `{ok, Binary} | {error, Atom}`.
          @extern(:file, :read_file, 1)
          local fn raw_read(path: List(Char)) -> Tuple

          @extern(:file, :delete, 1)
          local fn raw_delete(path: List(Char)) -> Atom
        """)

      assert Enum.any?(violations, &String.starts_with?(&1.detail, "raw_delete has no valid attached"))
      refute Enum.any?(violations, &String.starts_with?(&1.detail, "raw_read has no valid attached"))
    end
  end

  describe "T3 -- no proof claims" do
    test "rejects a proof container" do
      violations =
        violations_for("""
        mod Trusted.Bad
          proof Lemma
            fn law() -> Equivalent(Int, 1, 1) = reflexive()
        """)

      assert :t3_proof_claim in rules(violations)
      assert Enum.any?(violations, &String.contains?(&1.detail, "proof` container"))
    end

    test "rejects a function claiming an Equivalent result" do
      violations =
        violations_for("""
        mod Trusted.Bad
          fn law() -> Equivalent(Int, 1, 1) = reflexive()
        """)

      assert :t3_proof_claim in rules(violations)
      assert Enum.any?(violations, &String.contains?(&1.detail, "Equivalent"))
    end
  end

  describe "determinism" do
    test "repeated checks produce identical, sorted output" do
      first = Trusted.check()
      second = Trusted.check()

      assert first == second
      assert first.violations == Enum.sort_by(first.violations, &{&1.module, &1.rule, &1.detail})
      assert first.modules == Enum.sort(first.modules)
    end
  end
end
