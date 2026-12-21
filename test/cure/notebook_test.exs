defmodule Cure.NotebookTest do
  # async: false -- notebook cells drive `Cure.REPL.__submit__/2`, which
  # compiles and loads the process-global `:"Cure.Repl.Session"` BEAM module.
  use ExUnit.Case, async: false

  alias Cure.Notebook

  describe "cells/2" do
    test "extracts cure fences in document order with line numbers" do
      markdown = """
      # Demo

      ```cure
      1 + 1
      ```

      some prose

      ```cure
      2 + 2
      ```
      """

      cells = Notebook.cells(markdown)

      assert length(cells) == 2
      assert [%{index: 1, code: "1 + 1"}, %{index: 2, code: "2 + 2"}] = cells
      # `Snippets.extract/2` reports the first *code* line, i.e. one past the
      # opening fence: line 3 is the ```cure fence, line 4 is `1 + 1`.
      assert Enum.map(cells, & &1.line) == [4, 10]
    end

    test "ignores non-cure fences" do
      markdown = """
      ```elixir
      IO.puts("not cure")
      ```

      ```cure
      1 + 1
      ```
      """

      cells = Notebook.cells(markdown)

      assert length(cells) == 1
      assert hd(cells).code == "1 + 1"
    end

    test "parses tags from the fence info string" do
      markdown = """
      ```cure silent
      1 + 1
      ```

      ```cure skip
      2 + 2
      ```
      """

      [silent, skip] = Notebook.cells(markdown)

      assert MapSet.member?(silent.tags, "silent")
      assert MapSet.member?(skip.tags, "skip")
    end

    test "a document with no cure fences yields no cells" do
      assert Notebook.cells("# Just prose\n\nNo code here.\n") == []
    end
  end

  describe "run/2" do
    test "evaluates cells in document order against one session" do
      markdown = """
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      add(2, 3)
      ```
      """

      results = Notebook.run(markdown, quiet: true)

      assert length(results) == 2
      assert Enum.all?(results, &(&1.status == :ok))
      assert Enum.at(results, 1).output =~ "5"
    end

    test "a later cell can call a function an earlier cell defined" do
      markdown = """
      ```cure
      fn double(x: Int) -> Int = x * 2
      ```

      ```cure
      double(21)
      ```
      """

      results = Notebook.run(markdown, quiet: true)

      assert Enum.at(results, 1).output =~ "42"
    end

    test "a failing cell stops the run" do
      markdown = """
      ```cure
      1 + 1
      ```

      ```cure
      this_is_not_defined_anywhere()
      ```

      ```cure
      2 + 2
      ```
      """

      results = Notebook.run(markdown, quiet: true)

      assert length(results) == 2
      assert Enum.at(results, 0).status == :ok
      assert Enum.at(results, 1).status == :error
    end

    test "a skipped cell is not evaluated" do
      markdown = """
      ```cure skip
      this_is_not_defined_anywhere()
      ```

      ```cure
      1 + 1
      ```
      """

      results = Notebook.run(markdown, quiet: true)

      assert Enum.at(results, 0).status == :skipped
      assert Enum.at(results, 1).status == :ok
    end

    test "success?/1 reflects whether every cell succeeded" do
      ok_markdown = "```cure\n1 + 1\n```\n"
      bad_markdown = "```cure\nnope()\n```\n"

      assert Notebook.success?(Notebook.run(ok_markdown, quiet: true))
      refute Notebook.success?(Notebook.run(bad_markdown, quiet: true))
    end
  end

  describe "format/1" do
    test "renders a header per cell" do
      results = [
        %{index: 1, line: 3, code: "1 + 1", status: :ok, output: "=> 2\n"},
        %{index: 2, line: 7, code: "2 + 2", status: :skipped, output: ""}
      ]

      rendered = Notebook.format(results)

      assert rendered =~ "── cell 1 (line 3) ──"
      assert rendered =~ "=> 2"
      assert rendered =~ "── cell 2 (skipped) ──"
    end
  end

  describe "run_file/2" do
    test "returns an error for a missing file" do
      assert {:error, :enoent} = Notebook.run_file("/nonexistent/path/notebook.cure.md")
    end

    test "reads and runs a real file" do
      path = Path.join(System.tmp_dir!(), "cure_notebook_test_#{System.unique_integer([:positive])}.cure.md")

      File.write!(path, """
      # Test notebook

      ```cure
      1 + 1
      ```
      """)

      on_exit(fn -> File.rm(path) end)

      assert {:ok, results} = Notebook.run_file(path, quiet: true)
      assert length(results) == 1
      assert hd(results).status == :ok
    end
  end
end
