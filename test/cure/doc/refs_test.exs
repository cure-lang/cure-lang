defmodule Cure.Doc.RefsTest do
  @moduledoc """
  Phase 2.1 gate: inline-code references resolve into links.

  Before this, `Std.Option`'s module doc mentioned `` `Std.Core` `` as a literal
  backtick string that went nowhere. These tests pin the resolution rules,
  including the cases that must be left alone.
  """

  use ExUnit.Case, async: true

  alias Cure.Doc.Refs

  @modules [
    %{
      module: "Std.Core",
      module_doc: "Core combinators.",
      functions: [
        %{name: "map_ok", arity: 2, params: [{"r", "Result(t, e)"}, {"f", "Function"}]},
        %{name: "identity", arity: 1, params: [{"x", "t"}]}
      ],
      types: [%{name: "Outcome"}],
      protocols: []
    },
    %{
      module: "Std.Option",
      module_doc: "Parallel to the Option half of `Std.Core`.",
      functions: [%{name: "unwrap", arity: 2, params: [{"o", "Option(t)"}, {"d", "t"}]}],
      types: [%{name: "Option"}],
      protocols: [%{name: "Show", type_params: "t"}]
    }
  ]

  describe "module references" do
    test "links a known module" do
      assert Refs.resolve("See `Std.Core` for more.", @modules) ==
               "See [Std.Core](std_core.html) for more."
    end

    test "leaves an unknown module alone" do
      input = "See `Std.Nonexistent` for more."
      assert Refs.resolve(input, @modules) == input
    end

    test "does not guess a bare basename" do
      input = "See `Core` for more."
      assert Refs.resolve(input, @modules) == input
    end
  end

  describe "symbol references" do
    test "links Module.function/arity to the function anchor" do
      assert Refs.resolve("Use `Std.Core.map_ok/2`.", @modules) ==
               "Use [Std.Core.map_ok/2](std_core.html#fn-map_ok)."
    end

    test "links Module.function without arity" do
      assert Refs.resolve("Use `Std.Core.identity`.", @modules) ==
               "Use [Std.Core.identity](std_core.html#fn-identity)."
    end

    test "links a type" do
      assert Refs.resolve("Returns `Std.Option.Option`.", @modules) ==
               "Returns [Std.Option.Option](std_option.html#type-Option)."
    end

    test "links an interface" do
      assert Refs.resolve("Implements `Std.Option.Show`.", @modules) ==
               "Implements [Std.Option.Show](std_option.html#interface-Show)."
    end

    test "leaves an ambiguous bare symbol alone" do
      input = "Call `map_ok/2`."
      assert Refs.resolve(input, @modules) == input
    end
  end

  describe "non-references" do
    test "leaves code fences untouched" do
      input = """
      Prose mentioning `Std.Core`.

      ```cure
      use Std.Core
      Std.Core.map_ok(x, f)
      ```
      """

      result = Refs.resolve(input, @modules)

      assert result =~ "[Std.Core](std_core.html)"
      # Inside the fence nothing changed.
      assert result =~ "use Std.Core\n"
      assert result =~ "Std.Core.map_ok(x, f)\n"
      refute result =~ "```cure\nuse [Std.Core]"
    end

    test "leaves spans containing whitespace alone" do
      input = "Signature `map_ok(r, f)` is not a reference."
      assert Refs.resolve(input, @modules) == input
    end

    test "leaves spans containing parentheses alone" do
      input = "Type `Option(t)` is not a reference."
      assert Refs.resolve(input, @modules) == input
    end
  end

  describe "idempotence" do
    test "running resolve twice yields the same output" do
      input = "See `Std.Core` and `Std.Core.map_ok/2`."

      once = Refs.resolve(input, @modules)
      twice = Refs.resolve(once, @modules)

      assert once == twice
    end
  end

  describe "real stdlib" do
    test "links `Std.Core` in Std.Option's module doc" do
      stdlib = Path.expand("../../../lib/std", __DIR__)

      modules =
        stdlib
        |> Path.join("*.cure")
        |> Path.wildcard()
        |> Enum.sort()
        |> Enum.map(fn file ->
          {:ok, tokens} =
            Cure.Compiler.Lexer.tokenize(File.read!(file), file: file, emit_events: false)

          {:ok, ast} =
            Cure.Compiler.Parser.parse(tokens, file: file, emit_events: false)

          Cure.Doc.Extractor.extract(ast)
        end)

      option = Enum.find(modules, &(&1.module == "Std.Option"))

      assert option, "expected Std.Option to be extracted"

      resolved = Refs.resolve(option.module_doc, modules)

      assert resolved =~ "[Std.Core](std_core.html)",
             "expected `Std.Core` in Std.Option's module doc to become a link"
    end
  end
end
