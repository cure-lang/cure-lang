defmodule Cure.Doc.StdlibSourceDocsTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  alias Cure.Compiler.{Lexer, Parser}
  alias Cure.Doc.Extractor

  @stdlib Path.expand("../../../lib/std", __DIR__)

  test "every stdlib module has source-owned module documentation" do
    missing =
      @stdlib
      |> Path.join("*.cure")
      |> Path.wildcard()
      |> Enum.sort()
      |> Enum.flat_map(fn file ->
        {:ok, source} = File.read(file)
        {:ok, tokens} = Lexer.tokenize(source, file: file, emit_events: false)
        {:ok, ast} = Parser.parse(tokens, file: file, emit_events: false)
        doc = Extractor.extract(ast)

        if is_binary(doc.module_doc) and String.trim(doc.module_doc) != "" do
          []
        else
          [Path.basename(file)]
        end
      end)

    assert missing == [], "stdlib modules without source documentation: #{inspect(missing)}"
  end

  @tag :tmp_dir
  test "ExDoc rebuilds indexes without selecting stale Phoenix digests", %{tmp_dir: output} do
    dist = Path.join(output, "dist")
    File.mkdir_p!(dist)

    stale =
      for index <- ~w(sidebar_items search_data), suffix <- ~w(.js .js.gz) do
        path = Path.join(dist, "#{index}-00000000-00000000000000000000000000000000#{suffix}")
        File.write!(path, "stale index")
        path
      end

    custom = Path.join(dist, "custom.js")
    File.write!(custom, "custom asset")

    capture_io(fn -> Mix.Tasks.Cure.Docs.Stdlib.run(["--output", output]) end)

    for path <- stale, do: refute(File.exists?(path))
    assert File.read!(custom) == "custom asset"

    for index <- ~w(sidebar_items search_data) do
      [path] = Path.wildcard(Path.join(dist, "#{index}-*.js"))
      assert Regex.match?(~r/-[A-F0-9]{8}\.js$/, path)
    end

    for page <- ~w(api-reference.html search.html) do
      body = File.read!(Path.join(output, page))
      refute body =~ "00000000"

      for [asset] <- Regex.scan(~r/src="(dist\/[^"]+\.js)"/, body, capture: :all_but_first) do
        assert File.regular?(Path.join(output, asset))
      end
    end
  end

  test "the static stdlib renderer consumes the extracted source docs" do
    modules =
      @stdlib
      |> Path.join("*.cure")
      |> Path.wildcard()
      |> Enum.sort()
      |> Enum.map(fn file ->
        {:ok, source} = File.read(file)
        {:ok, tokens} = Lexer.tokenize(source, file: file, emit_events: false)
        {:ok, ast} = Parser.parse(tokens, file: file, emit_events: false)
        Extractor.extract(ast)
      end)

    output = Path.join(System.tmp_dir!(), "cure-stdlib-docs-#{System.unique_integer([:positive])}")

    on_exit(fn -> File.rm_rf(output) end)

    assert :ok = Cure.Doc.HTMLGenerator.generate(modules, output, title: "Cure stdlib")
    assert File.regular?(Path.join(output, "index.html"))
    assert File.regular?(Path.join(output, "std_core.html"))
    assert File.read!(Path.join(output, "std_core.html")) =~ "Identity, composition"

    assert File.read!(Path.join(output, "std_proof_lineararithmetic.html")) =~
             "Executable affine syntax"

    assert File.read!(Path.join(output, "std_decision.html")) =~ "Decidable propositions"
    assert File.read!(Path.join(output, "std_equivalent.html")) =~ "Propositional equality"
  end
end
