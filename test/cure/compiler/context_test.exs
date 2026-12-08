defmodule Cure.Compiler.ContextTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler.{AtomSafety, Context}

  describe "Cure.Compiler.Context" do
    test "with_field scopes typed state and cleans Process.get/0 on exit" do
      before = Process.get()

      result =
        Context.with_field(:guard_lint_warnings, [:w1], fn ->
          assert Context.get(:guard_lint_warnings) == [:w1]
          Context.update(:guard_lint_warnings, &[:w2 | &1])
          Context.get(:guard_lint_warnings)
        end)

      assert result == [:w2, :w1]
      assert Process.get() == before
    end

    test "nested with_context restores outer context cleanly" do
      outer = Context.new(source_roots: ["/outer"], desugar_gensym: 5)

      Context.with_context(outer, fn ->
        assert Context.source_roots() == ["/outer"]
        assert Context.get(:desugar_gensym) == 5

        Context.with_context([source_roots: ["/inner"]], fn ->
          assert Context.source_roots() == ["/inner"]
          assert Context.get(:desugar_gensym) == 5
        end)

        assert Context.source_roots() == ["/outer"]
      end)

      assert Context.get(:source_roots) == nil
    end

    test "snapshot can be handed off explicitly to a child Task" do
      Context.with_field(:source_roots, ["/shared"], fn ->
        snap = Context.snapshot()

        roots =
          Task.async(fn ->
            Context.with_context(snap, fn -> Context.source_roots() end)
          end)
          |> Task.await()

        assert roots == ["/shared"]
      end)
    end

    test "with_field and keyword with_context preserve mutations to unrelated fields" do
      Context.with_field(:call_attempt_profile, %{count: 0}, fn ->
        Context.with_context([source_roots: ["/scoped"]], fn ->
          Context.put(:call_attempt_profile, %{count: 3})
          Context.update(:guard_lint_warnings, &[:shadowed | &1])
        end)

        assert Context.source_roots() == []
        assert Context.get(:call_attempt_profile) == %{count: 3}
        assert Context.get(:guard_lint_warnings) == [:shadowed]
      end)

      assert Context.get(:guard_lint_warnings) == [:shadowed]
      Context.reset(:guard_lint_warnings)
    end

    test "unknown field raises KeyError" do
      assert_raise KeyError, fn -> Context.get(:nonexistent_field_xyz) end
    end
  end

  describe "Cure.Compiler.AtomSafety" do
    test "to_existing_or_string never allocates a new atom" do
      unique = "cure_atom_safety_probe_#{System.unique_integer([:positive])}"
      assert AtomSafety.to_existing_or_string(unique) == unique
      assert_raise ArgumentError, fn -> String.to_existing_atom(unique) end
    end

    test "to_existing_or_string returns existing atoms" do
      assert AtomSafety.to_existing_or_string("ok") == :ok
    end

    test "intern rejects binaries over 255 bytes" do
      assert_raise ArgumentError, ~r/255-byte/, fn ->
        AtomSafety.intern(String.duplicate("a", 256))
      end
    end

    test "check_watermark returns :ok under normal VM load" do
      assert AtomSafety.check_watermark() == :ok
    end
  end
end
