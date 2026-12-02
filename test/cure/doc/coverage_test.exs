defmodule Cure.Doc.CoverageTest do
  @moduledoc """
  Phase 2.2 gate: docstring coverage rules and the shrinking allowlist.
  """

  use ExUnit.Case, async: true

  alias Cure.Doc.Coverage

  defp documented_module(name) do
    %{
      module: name,
      module_doc: "A module.\n\n## Examples\n\n```cure\n1\n```",
      functions: [
        %{name: "ok", arity: 1, params: [{"x", "t"}], visibility: :public, doc: "Fine."}
      ],
      types: [],
      protocols: []
    }
  end

  defp undocumented_module(name) do
    %{
      module: name,
      module_doc: nil,
      functions: [
        %{name: "bare", arity: 2, params: [{"a", "t"}, {"b", "t"}], visibility: :public, doc: nil}
      ],
      types: [],
      protocols: []
    }
  end

  describe "rules" do
    test "a fully documented module has no violations" do
      assert Coverage.violations_for(documented_module("Std.Good")) == []
    end

    test "flags a missing module doc" do
      doc = %{undocumented_module("Std.Bare") | module_doc: nil}

      rules =
        doc
        |> Coverage.violations_for()
        |> Enum.map(& &1.rule)

      assert :missing_module_doc in rules
    end

    test "flags a missing Examples section" do
      doc = %{documented_module("Std.NoEx") | module_doc: "A module with no examples."}

      rules =
        doc
        |> Coverage.violations_for()
        |> Enum.map(& &1.rule)

      assert :missing_examples in rules
    end

    test "flags a public function with no docstring" do
      violations = Coverage.violations_for(undocumented_module("Std.Bare"))

      fn_violation =
        Enum.find(violations, &(&1.rule == :missing_function_doc))

      assert fn_violation
      assert fn_violation.detail == "bare/2"
    end

    test "ignores private functions" do
      doc = %{
        documented_module("Std.Priv")
        | functions: [
            %{name: "hidden", arity: 0, params: [], visibility: :private, doc: nil}
          ]
      }

      refute Enum.any?(Coverage.violations_for(doc), &(&1.rule == :missing_function_doc))
    end

    test "treats a whitespace-only docstring as missing" do
      doc = %{
        documented_module("Std.Blank")
        | functions: [
            %{name: "f", arity: 0, params: [], visibility: :public, doc: "   \n  "}
          ]
      }

      assert Enum.any?(Coverage.violations_for(doc), &(&1.rule == :missing_function_doc))
    end
  end

  describe "check/2" do
    test "reports offenders and a clean count" do
      modules = [documented_module("Std.Good"), undocumented_module("Std.Bare")]

      result = Coverage.check(modules)

      assert result.clean == 1
      assert Enum.all?(result.offenders, &(&1.module == "Std.Bare"))
      assert result.stale == []
    end

    test "an allowlisted module is not an offender" do
      modules = [undocumented_module("Std.Bare")]

      result = Coverage.check(modules, allowlist: MapSet.new(["Std.Bare"]))

      assert result.offenders == []
      assert result.stale == []
    end

    # The ratchet: an allowlist entry that no longer offends must be removed,
    # so the list can only shrink.
    test "a stale allowlist entry is reported" do
      modules = [documented_module("Std.Good")]

      result = Coverage.check(modules, allowlist: MapSet.new(["Std.Good"]))

      assert result.stale == ["Std.Good"]
    end
  end

  describe "allowlist parsing" do
    test "ignores blank lines and comments" do
      contents = """
      # Modules still to backfill.

      Std.Alpha
      Std.Beta   # trailing comment
      """

      assert Coverage.parse_allowlist(contents) == MapSet.new(["Std.Alpha", "Std.Beta"])
    end

    test "a missing file yields an empty allowlist" do
      assert Coverage.read_allowlist("/nonexistent/.cure-doc-allowlist") == MapSet.new()
    end
  end

  describe "real stdlib" do
    test "every stdlib module is either clean or allowlisted" do
      root = Path.expand("../../..", __DIR__)
      modules = Coverage.stdlib_modules(root)

      assert modules != [], "expected to extract stdlib modules"

      allowlist = Coverage.read_allowlist(Path.join(root, ".cure-doc-allowlist"))
      result = Coverage.check(modules, allowlist: allowlist)

      # No stale entries: an allowlisted module that is now clean must be
      # removed from the list.
      assert result.stale == [],
             "allowlist entries that no longer offend: #{inspect(result.stale)}"
    end
  end
end
