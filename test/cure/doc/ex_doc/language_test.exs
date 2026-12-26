defmodule Cure.Doc.ExDoc.LanguageTest do
  use ExUnit.Case, async: false

  alias Cure.Doc.ExDoc.Language

  describe "module_data/3" do
    test "builds a module_data map for a Cure stdlib module" do
      docs_chunk = {:docs_v1, :erl_anno.new(1), :cure, "text/markdown", %{"en" => "Module doc"}, %{}, []}
      data = Language.module_data(:"Cure.Std.Option", docs_chunk, %ExDoc.Config{})

      assert data.module == :"Cure.Std.Option"
      assert data.id == "Cure.Std.Option"
      assert data.title == "Std.Option"
      assert data.language == Language
      assert data.default_groups == ~w(Types Callbacks Functions)
      assert data.source_file == "lib/std/option.cure"
    end

    test "resolves multi-segment and CamelCase stdlib source files" do
      docs_chunk = {:docs_v1, :erl_anno.new(1), :cure, "text/markdown", :none, %{}, []}

      int_math = Language.module_data(:"Cure.Std.Proof.IntMath", docs_chunk, %ExDoc.Config{})
      assert int_math.source_file == "lib/std/proof_int_math.cure"

      actor_beh = Language.module_data(:"Cure.Std.ActorBehavior", docs_chunk, %ExDoc.Config{})
      assert actor_beh.source_file == "lib/std/actor_behavior.cure"
    end
  end

  describe "doc_data/2" do
    setup do
      {:ok, module_data: %{source_file: "lib/std/option.cure"}}
    end

    test "maps function entries with empty id_key and signature list", %{module_data: md} do
      entry =
        {{:function, :unwrap, 2}, :erl_anno.new(10), ["unwrap(opt: Option(t), default: t) -> t"], %{"en" => "Unwraps."},
         %{source_line: 10}}

      data = Language.doc_data(entry, md)
      assert data.id_key == ""
      assert data.default_group == "Functions"
      assert data.signature == ["unwrap(opt: Option(t), default: t) -> t"]
      assert data.source_line == 10
      assert data.type == :function
    end

    test "maps type entries with t: id_key", %{module_data: md} do
      entry =
        {{:type, :Option, 2}, :erl_anno.new(5), ["type Option(l, t) indices ()"], %{"en" => "An option."},
         %{source_line: 5}}

      data = Language.doc_data(entry, md)

      assert data.id_key == "t:"
      assert data.default_group == "Types"
      assert data.signature == ["type Option(l, t) indices ()"]
    end

    test "maps callback entries with c: id_key", %{module_data: md} do
      entry =
        {{:callback, :Show, 1}, :erl_anno.new(8), ["interface Show(t)"], %{"en" => "Display."}, %{source_line: 8}}

      data = Language.doc_data(entry, md)

      assert data.id_key == "c:"
      assert data.default_group == "Callbacks"
      assert data.signature == ["interface Show(t)"]
    end

    test "skips hidden entries", %{module_data: md} do
      entry = {{:function, :secret, 0}, :erl_anno.new(1), ["secret() -> Int"], :hidden, %{}}
      assert Language.doc_data(entry, md) == false
    end

    test "falls back to name/arity when signature is absent", %{module_data: md} do
      entry = {{:function, :foo, 1}, :erl_anno.new(1), [], %{"en" => "Doc."}, %{}}
      data = Language.doc_data(entry, md)
      assert data.signature == ["foo/1"]
    end
  end

  describe "info/0, registration, and format_spec/1" do
    test "resolves :cure through ExDoc.Language.fetch!/2 via application config" do
      assert ExDoc.Language.fetch!(:cure, :"Cure.Std.Option") == Language
    end

    test "returns Cure metadata, lexer, and required light/dark theme properties" do
      info = Language.info()
      assert info.id == "cure"
      assert info.name == "Cure"
      assert info.url == "https://cure-lang.org"
      assert info.lexer == {Makeup.Lexers.CureLexer, []}

      for key <- [
            :main,
            :main_dark,
            :main_darkest,
            :main_light,
            :main_lightest,
            :search_bar_focus_color,
            :search_bar_border_color,
            :link_color,
            :link_visited_color
          ] do
        assert is_binary(Map.fetch!(info.light_theme, key))
      end

      assert is_binary(info.dark_theme.link_color)
      assert is_binary(info.dark_theme.link_visited_color)
    end

    test "highlights Cure keywords like type, proof, and fn in specs" do
      type_html = Language.format_spec("type Option(l, t) indices ()")
      assert type_html =~ ~s(<code class="makeup cure">)
      assert type_html =~ ~s(<span class="kd">type</span>)
      assert type_html =~ ~s(<span class="kd">indices</span>)

      proof_html = Language.format_spec("proof plus_comm(m: Nat, n: Nat) -> Equivalent(Nat, m, n)")
      assert proof_html =~ ~s(<span class="kd">proof</span>)
    end
  end

  describe "parse_module/2 and parse_module_function/1" do
    test "parses Cure module names into Cure.* atoms" do
      assert Language.parse_module("Std.Core", :regular_link) == {:module, :"Cure.Std.Core"}
      assert Language.parse_module("Cure.Std.Option", :regular_link) == {:module, :"Cure.Std.Option"}
      assert Language.parse_module("NotAModule", :regular_link) == :error
      assert Language.parse_module("not.a.module", :regular_link) == :error
    end

    test "parses local and remote function references" do
      assert Language.parse_module_function("map_ok/2") == {:local, :map_ok}
      assert Language.parse_module_function("map_ok") == {:local, :map_ok}
      assert Language.parse_module_function("Std.Core.map_ok/2") == {:remote, :"Cure.Std.Core", :map_ok}
      assert Language.parse_module_function("Std.Core.map_ok") == {:remote, :"Cure.Std.Core", :map_ok}
      assert Language.parse_module_function("foo/bar") == :error
    end
  end

  describe "autolink_doc/2" do
    setup do
      {:ok, _} = Application.ensure_all_started(:ex_doc)
      ExDoc.Refs.clear()
      on_exit(&ExDoc.Refs.clear/0)
      :ok
    end

    test "links public and limited references, but not hidden or undefined ones" do
      module = :"Cure.Doc.VisibilityTest"
      config = %ExDoc.Autolink{language: Language, current_module: module}

      for visibility <- [:public, :limited, :hidden, :undefined] do
        :ok =
          ExDoc.Refs.insert([
            {{:module, module}, visibility},
            {{:function, module, :example, 1}, visibility}
          ])

        for {code, url} <- [
              {"Cure.Doc.VisibilityTest", "Cure.Doc.VisibilityTest.html"},
              {"example/1", "#example/1"},
              {"Cure.Doc.VisibilityTest.example/1", "Cure.Doc.VisibilityTest.html#example/1"}
            ] do
          ast = {:code, [], [code], %{}}

          if visibility in [:public, :limited] do
            assert Language.autolink_doc([ast], config) == [{:a, [href: url], [ast], %{}}]
          else
            assert Language.autolink_doc([ast], config) == [ast]
          end
        end
      end
    end

    test "leaves fenced pre blocks and existing links untouched" do
      pre = {:pre, [], [{:code, [], ["Std.Core"], %{}}], %{}}
      link = {:a, [href: "https://example.com"], [{:code, [], ["Std.Core"], %{}}], %{}}

      assert Language.autolink_doc([pre, link], %ExDoc.Autolink{language: Language}) == [pre, link]
    end
  end
end
