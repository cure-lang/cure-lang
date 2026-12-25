defmodule Cure.Notebook.LivebookTest do
  use ExUnit.Case, async: false

  alias Cure.Notebook
  alias Cure.Notebook.Livebook, as: LivebookFormat

  @sample_cure_md """
  # Demo Notebook

  Some intro prose.

  ```cure
  fn add(a: Int, b: Int) -> Int = a + b
  ```

  Call it:

  ```cure
  add(2, 3)
  ```

  ```cure silent
  fn dbl(x: Int) -> Int = x * 2
  ```

  ```cure skip
  not_run()
  ```

  ```cure E091
  nope()
  ```
  """

  describe "path helpers" do
    test "livemd_path_for/1 and cure_md_path_for/1" do
      assert LivebookFormat.livemd_path_for("examples/tour.cure.md") == "examples/tour.livemd"
      assert LivebookFormat.livemd_path_for("notes.md") == "notes.livemd"
      assert LivebookFormat.cure_md_path_for("examples/tour.livemd") == "examples/tour.cure.md"
    end
  end

  describe "to_livemd/2 and from_livemd/1" do
    test "round-trips .cure.md through smart_cell .livemd preserving prose and tags" do
      livemd = LivebookFormat.to_livemd(@sample_cure_md, mode: :smart_cell)

      assert livemd =~ "# Demo Notebook"
      assert livemd =~ "Mix.install(["
      assert livemd =~ "use Cure.Livebook, reset: true"
      assert livemd =~ ~s("kind":"Elixir.Cure.Livebook.SmartCell")
      assert livemd =~ "Some intro prose."

      roundtripped = LivebookFormat.from_livemd(livemd)

      refute roundtripped =~ "Mix.install("
      refute roundtripped =~ "<!-- livebook:"
      assert roundtripped =~ "# Demo Notebook"
      assert roundtripped =~ "Some intro prose."
      assert roundtripped =~ "```cure\nfn add(a: Int, b: Int) -> Int = a + b\n```"
      assert roundtripped =~ "```cure silent\nfn dbl(x: Int) -> Int = x * 2\n```"
      assert roundtripped =~ "```cure skip\nnot_run()\n```"
      assert roundtripped =~ "```cure E091\nnope()\n```"
    end

    test "round-trips .cure.md through sigil .livemd" do
      livemd = LivebookFormat.to_livemd(@sample_cure_md, mode: :sigil)

      assert livemd =~ "~CURE\"\"\""
      assert livemd =~ "\"\"\"s"
      assert livemd =~ "\"\"\"k"

      roundtripped = LivebookFormat.from_livemd(livemd)
      cells = Notebook.cells(roundtripped)

      assert length(cells) == 5
      assert MapSet.member?(Enum.at(cells, 2).tags, "silent")
      assert MapSet.member?(Enum.at(cells, 3).tags, "skip")
      assert MapSet.member?(Enum.at(cells, 4).tags, "E091")
    end

    test "drops persisted Livebook outputs on import" do
      livemd = """
      # Persisted

      <!-- livebook:{"persist_outputs":true} -->

      <!-- livebook:{"attrs":{"assign_to":"","expect_error":"","mode":"normal","session":"default","source":"1 + 1"},"chunks":null,"kind":"Elixir.Cure.Livebook.SmartCell","livebook_object":"smart_cell"} -->

      ```elixir
      Cure.Livebook.eval("1 + 1")
      ```

      <!-- livebook:{"output":true} -->

      ```
      #Cure.Livebook.Result<2>
      ```
      """

      cure_md = LivebookFormat.from_livemd(livemd)
      refute cure_md =~ "#Cure.Livebook.Result"
      assert [%{code: "1 + 1"}] = Notebook.cells(cure_md)
    end

    test "Cure.Notebook.run_file/2 executes a .livemd file directly" do
      livemd = LivebookFormat.to_livemd(@sample_cure_md, mode: :smart_cell)
      path = Path.join(System.tmp_dir!(), "cure_lb_#{System.unique_integer([:positive])}.livemd")
      File.write!(path, livemd)
      on_exit(fn -> File.rm(path) end)

      assert {:ok, results} = Notebook.run_file(path, quiet: true)
      assert Notebook.success?(results)
      assert Enum.at(results, 1).output =~ "5"
      assert Enum.at(results, 3).status == :skipped
      assert Enum.at(results, 4).status == :ok
    end
  end
end
