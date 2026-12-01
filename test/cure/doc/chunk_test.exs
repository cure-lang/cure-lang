defmodule Cure.Doc.ChunkTest do
  @moduledoc """
  Phase 0 gate: the EEP-48 `Docs` chunk must round-trip.

  These tests compile a real Cure module through `Cure.Compiler.BeamWriter`
  and read the documentation back with `Code.fetch_docs/1` -- the same call
  `ex_doc` makes. If they pass, the beam is self-describing and no consumer
  needs to re-parse `.cure` sources.
  """

  use ExUnit.Case, async: true

  alias Cure.Compiler.{BeamWriter, Lexer, Parser}
  alias Cure.Doc.{Chunk, Extractor}

  @source """
  mod Demo.Docs
    ## A demo module used to prove the EEP-48 chunk round-trips.
    ##
    ## ## Examples
    ##
    ## ```cure
    ## Demo.Docs.double(2)
    ## ```

    ## Double an integer.
    fn double(n: Int) -> Int = n * 2

    ## A shape with two constructors.
    type Shape(l: UniverseLevel, t: Type(l)) indices ()
      Circle : t -> Shape(l, t)
      Square : t -> Shape(l, t)

    ## Rendering support.
    interface Show(t)
      ## Render `value` as a string.
      fn show(value: t) -> String
  """

  defp extract!(source) do
    {:ok, tokens} = Lexer.tokenize(source, file: "demo_docs.cure", emit_events: false)
    {:ok, ast} = Parser.parse(tokens, file: "demo_docs.cure", emit_events: false)
    Extractor.extract(ast)
  end

  defp compile_with_docs!(source) do
    {:ok, tokens} = Lexer.tokenize(source, file: "demo_docs.cure", emit_events: false)
    {:ok, ast} = Parser.parse(tokens, file: "demo_docs.cure", emit_events: false)
    doc_map = Extractor.extract(ast)

    # The forms only need to produce a loadable module; the assertions in
    # this file are about the chunk, not the code.
    forms = [
      {:attribute, 1, :module, :demo_docs},
      {:attribute, 1, :export, [double: 1]},
      {:function, 1, :double, 1, [{:clause, 1, [{:var, 1, :n}], [], [{:var, 1, :n}]}]}
    ]

    {:ok, module, binary, _warnings} = BeamWriter.compile_forms(forms, docs: doc_map)
    {:ok, module, binary, doc_map}
  end

  describe "extractor" do
    test "captures the module doc and line" do
      docs = extract!(@source)

      assert docs.module == "Demo.Docs"
      assert is_binary(docs.module_doc)
      assert docs.module_doc =~ "A demo module"
      assert is_integer(docs.module_line)
    end

    test "captures function signatures, arity, and source lines" do
      docs = extract!(@source)
      double = Enum.find(docs.functions, &(&1.name == "double"))

      assert double, "expected `double` to be extracted"
      assert double.arity == 1
      assert double.signature == "double(n: Int) -> Int"
      assert double.doc =~ "Double an integer"
      assert is_integer(double.source_line)
    end

    # Regression: `:indexed_type` nodes were not handled at all before the
    # extractor rewrite, so `Std.Option`'s `Option` type vanished from the
    # generated docs.
    test "captures ADT types with type parameters and constructor signatures" do
      docs = extract!(@source)
      shape = Enum.find(docs.types, &(&1.name == "Shape"))

      assert shape, "expected the `Shape` ADT to be extracted"
      assert shape.kind == :adt
      assert shape.type_params == "l, t"
      assert shape.signature == "type Shape(l, t) indices ()"

      names = Enum.map(shape.constructors, & &1.name)
      assert names == ["Circle", "Square"]

      circle = Enum.find(shape.constructors, &(&1.name == "Circle"))
      assert circle.signature == "Circle : t -> Shape(l, t)"
    end

    # Regression: interfaces are `:interface` nodes. The extractor used to
    # look for a `:protocol` container type, which the parser never emits.
    test "captures interfaces with their methods" do
      docs = extract!(@source)
      show = Enum.find(docs.protocols, &(&1.name == "Show"))

      assert show, "expected the `Show` interface to be extracted"
      assert show.signature == "interface Show(t)"
      assert [method] = show.methods
      assert method.name == "show"
    end

    # Regression: index entries are `name: Type` params, not plain type nodes.
    # Passing them straight to `Printer` raised `UnprintableNodeError` on
    # `lib/std/bounded.cure`'s `type Bounded indices (n: Nat)`.
    test "renders non-empty index lists" do
      docs =
        extract!("""
        mod Demo.Indexed
          ## An indexed family.
          type Bounded indices (n: Nat)
            First : Bounded(S(m))
            Next : Bounded(m) -> Bounded(S(m))
        """)

      bounded = Enum.find(docs.types, &(&1.name == "Bounded"))

      assert bounded, "expected the `Bounded` ADT to be extracted"
      assert bounded.indices == "n: Nat"
      assert bounded.signature == "type Bounded indices (n: Nat)"
    end

    # Guard: every stdlib module must extract without raising. This is the
    # loop that surfaced the `:param` index bug.
    test "extracts every stdlib module without raising" do
      stdlib = Path.expand("../../../lib/std", __DIR__)

      failures =
        stdlib
        |> Path.join("*.cure")
        |> Path.wildcard()
        |> Enum.sort()
        |> Enum.flat_map(fn file ->
          try do
            _ = extract!(File.read!(file))
            []
          rescue
            e -> [{Path.basename(file), Exception.message(e)}]
          end
        end)

      assert failures == [], "extractor raised on: #{inspect(Enum.map(failures, &elem(&1, 0)))}"
    end
  end

  describe "chunk encoding" do
    test "produces a docs_v1 tuple with the cure language tag" do
      docs = extract!(@source)
      tuple = Chunk.docs_tuple(docs)

      assert {:docs_v1, _anno, :cure, "text/markdown", %{"en" => module_doc}, %{}, entries} = tuple
      assert module_doc =~ "A demo module"
      assert is_list(entries)
      assert entries != []
    end

    # `Code.fetch_docs/1` is *more permissive* than the consumers that read the
    # raw chunk. It normalises a charlist `docs_v1` tag and tolerates `:none`
    # for `Anno`, so both mistakes round-tripped through every earlier test
    # while `ExDoc.Retriever` crashed on them:
    #
    #   * `ExDoc.Refs.fetch_entries/2` matches on the atom `:docs_v1`
    #     (CaseClauseError on a charlist).
    #   * `ExDoc.Retriever.anno_file/2` calls `:erl_anno.file/1`, which raises
    #     ArgumentError on `:none`.
    #
    # These assertions therefore check the raw term, not the normalised one.
    #
    # `Anno` is an integer in modern OTP -- Elixir's own chunks carry e.g. `254`
    # -- so the contract is not "is a tuple" but "answers the `:erl_anno`
    # accessors", which is exactly what `ex_doc` calls.
    test "the raw chunk uses the atom tag and a real erl_anno" do
      docs = extract!(@source)
      {tag, anno, _lang, _fmt, _doc, _meta, _entries} = Chunk.docs_tuple(docs)

      assert tag == :docs_v1,
             "the docs_v1 tag must be the atom, not a charlist"

      assert is_integer(:erl_anno.line(anno)),
             "Anno must answer :erl_anno.line/1"

      assert :erl_anno.file(anno) in [:undefined] or is_list(:erl_anno.file(anno)),
             ":erl_anno.file/1 must not raise -- it does on :none"
    end

    test "encodes to a binary and returns nil for an unknown module" do
      docs = extract!(@source)
      assert is_binary(Chunk.encode(docs))
      assert Chunk.encode(%{module: "Unknown"}) == nil
      assert Chunk.encode(%{}) == nil
    end

    test "preserves module and declaration source lines in annotations" do
      docs = %{
        module: "Demo.Lines",
        module_line: 7,
        types: [%{name: "Shape", source_line: 11}],
        protocols: [
          %{name: "Show", source_line: 17, methods: [%{name: "show", source_line: 19}]}
        ],
        functions: [%{name: "double", source_line: 23}]
      }

      assert {:docs_v1, module_anno, :cure, _, _, _, entries} = Chunk.docs_tuple(docs)
      assert :erl_anno.line(module_anno) == 7

      assert Enum.map(entries, fn {key, anno, _, _, _} -> {key, :erl_anno.line(anno)} end) == [
               {{:type, :Shape, 0}, 11},
               {{:callback, :Show, 0}, 17},
               {{:function, :show, 0}, 19},
               {{:function, :double, 0}, 23}
             ]
    end

    test "uses default annotations when source lines are absent" do
      for extra <- [%{}, %{module_line: nil}] do
        docs = Map.merge(%{module: "Demo.Lines", functions: [%{name: "unknown"}]}, extra)

        assert {:docs_v1, module_anno, :cure, _, _, _, [{_, entry_anno, _, _, _}]} =
                 Chunk.docs_tuple(docs)

        assert :erl_anno.line(module_anno) == 1
        assert :erl_anno.line(entry_anno) == 0
      end
    end

    test "the chunk id is a 4-byte binary" do
      # `beam_asm:chunk/2` guards on `byte_size(Id) =:= 4`; a charlist or atom
      # crashes the compiler with `:function_clause` instead of erroring.
      assert Chunk.chunk_id() == "Docs"
      assert byte_size(Chunk.chunk_id()) == 4
    end
  end

  describe "beam round-trip" do
    test "the emitted beam carries a Docs chunk readable by :beam_lib" do
      {:ok, _module, binary, _docs} = compile_with_docs!(@source)

      path = Path.join(System.tmp_dir!(), "cure_doc_chunk_test.beam")
      File.write!(path, binary)
      on_exit(fn -> File.rm(path) end)

      assert {:ok, {_mod, [{~c"Docs", payload}]}} =
               :beam_lib.chunks(String.to_charlist(path), [~c"Docs"])

      assert {:docs_v1, _, :cure, _, _, _, _} = :erlang.binary_to_term(payload)
    end

    test "Code.fetch_docs/1 returns the documentation" do
      {:ok, module, binary, _docs} = compile_with_docs!(@source)

      dir = Path.join(System.tmp_dir!(), "cure_doc_chunk_#{System.unique_integer([:positive])}")
      File.mkdir_p!(dir)
      path = Path.join(dir, "#{module}.beam")
      File.write!(path, binary)
      on_exit(fn -> File.rm_rf(dir) end)

      true = :code.add_patha(String.to_charlist(dir))
      on_exit(fn -> :code.del_path(String.to_charlist(dir)) end)

      assert {:module, ^module} = :code.load_file(module)

      assert {:docs_v1, _anno, :cure, "text/markdown", %{"en" => module_doc}, _meta, entries} =
               Code.fetch_docs(module)

      assert module_doc =~ "A demo module"

      functions = for {{:function, name, arity}, _, _sig, _doc, _meta} <- entries, do: {name, arity}
      assert {:double, 1} in functions

      types = for {{:type, name, _arity}, _, sig, _doc, _meta} <- entries, do: {name, sig}
      assert Enum.any?(types, fn {name, _sig} -> name == :Shape end)
    end

    test "Chunk.from_beam/1 reconstructs the structured doc map from a beam file" do
      {:ok, module, binary, _docs} = compile_with_docs!(@source)

      path = Path.join(System.tmp_dir!(), "cure_doc_from_beam_#{System.unique_integer([:positive])}.beam")
      File.write!(path, binary)
      on_exit(fn -> File.rm(path) end)

      assert {:ok, doc_map} = Chunk.from_beam(path)
      assert doc_map.module == Atom.to_string(module)
      assert doc_map.module_doc =~ "A demo module"
      assert Enum.any?(doc_map.functions, &(&1.name == "double" and &1.signature == "double(n: Int) -> Int"))
      assert Enum.any?(doc_map.types, &(&1.name == "Shape" and length(&1.constructors) == 2))
      assert Enum.any?(doc_map.protocols, &(&1.name == "Show" and length(&1.methods) == 1))
    end

    test "a beam compiled without docs reports chunk_not_found" do
      forms = [
        {:attribute, 1, :module, :cure_doc_chunk_control},
        {:attribute, 1, :export, [f: 0]},
        {:function, 1, :f, 0, [{:clause, 1, [], [], [{:atom, 1, :ok}]}]}
      ]

      {:ok, module, binary, _warnings} = BeamWriter.compile_forms(forms)

      dir = Path.join(System.tmp_dir!(), "cure_doc_ctrl_#{System.unique_integer([:positive])}")
      File.mkdir_p!(dir)
      File.write!(Path.join(dir, "#{module}.beam"), binary)
      on_exit(fn -> File.rm_rf(dir) end)

      true = :code.add_patha(String.to_charlist(dir))
      on_exit(fn -> :code.del_path(String.to_charlist(dir)) end)

      assert {:module, ^module} = :code.load_file(module)
      assert {:error, :chunk_not_found} = Code.fetch_docs(module)
    end
  end
end
