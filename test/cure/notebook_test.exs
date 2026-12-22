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

    test "a silent cell is evaluated for its session effects but prints nothing" do
      markdown = """
      ```cure silent
      fn secret(x: Int) -> Int = x + 1
      ```

      ```cure
      secret(41)
      ```
      """

      {:ok, io} = StringIO.open("")
      results = Notebook.run(markdown, io: io)
      {:ok, {_in, emitted}} = StringIO.close(io)

      assert Enum.at(results, 0).status == :ok
      assert Enum.at(results, 0).output == ""
      assert Enum.at(results, 1).status == :ok
      assert Enum.at(results, 1).output =~ "42"

      refute emitted =~ "cell 1"
      assert emitted =~ "cell 2"
      assert emitted =~ "42"
    end

    test "a failing silent cell still reports its error" do
      markdown = """
      ```cure silent
      nope()
      ```
      """

      {:ok, io} = StringIO.open("")
      results = Notebook.run(markdown, io: io)
      {:ok, {_in, emitted}} = StringIO.close(io)

      assert hd(results).status == :error
      assert emitted =~ "cell 1"
    end

    test "success?/1 reflects whether every cell succeeded" do
      ok_markdown = "```cure\n1 + 1\n```\n"
      bad_markdown = "```cure\nnope()\n```\n"

      assert Notebook.success?(Notebook.run(ok_markdown, quiet: true))
      refute Notebook.success?(Notebook.run(bad_markdown, quiet: true))
    end
  end

  describe "expect-error tag (E###)" do
    test "a cell that fails with the expected code passes" do
      markdown = """
      ```cure E091
      nope()
      ```
      """

      results = Notebook.run(markdown, quiet: true)

      assert hd(results).status == :ok
    end

    test "a cell that fails with a different code is an error" do
      markdown = """
      ```cure E042
      nope()
      ```
      """

      results = Notebook.run(markdown, quiet: true)

      assert hd(results).status == :error
    end

    test "a cell that compiles when it promised to fail is an error" do
      markdown = """
      ```cure E091
      1 + 1
      ```
      """

      results = Notebook.run(markdown, quiet: true)

      assert hd(results).status == :error
    end

    test "the run continues past an expected failure" do
      markdown = """
      ```cure E091
      nope()
      ```

      ```cure
      1 + 1
      ```
      """

      results = Notebook.run(markdown, quiet: true)

      assert Enum.at(results, 0).status == :ok
      assert Enum.at(results, 1).status == :ok
      assert Notebook.success?(results)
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

  describe "only/2 (selective evaluation)" do
    test "cells outside the list are skipped but still build the session" do
      markdown = """
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      add(1, 2)
      ```
      """

      # Only cell 2 is requested. Cell 1 must still be submitted, or `add`
      # would not exist when cell 2 runs.
      results = Notebook.run(markdown, quiet: true, only: [2])

      assert Enum.at(results, 0).status == :skipped
      assert Enum.at(results, 1).status == :ok
      assert Enum.at(results, 1).output =~ "3"
    end

    test "every cell is skipped when the list is empty" do
      markdown = """
      ```cure
      1 + 1
      ```
      """

      results = Notebook.run(markdown, quiet: true, only: [])

      assert hd(results).status == :skipped
    end
  end

  describe "rerun/3" do
    test "carries over untouched cells and refreshes invalidated ones" do
      markdown = """
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      add(1, 2)
      ```
      """

      first = Notebook.run(markdown, quiet: true)
      assert Enum.at(first, 1).output =~ "3"

      # Edit cell 1 to multiply instead of add.
      edited = String.replace(markdown, "a + b", "a * b")

      assert {:ok, merged} = Notebook.rerun(first, edited, quiet: true, edited: 1)

      # Cell 1 changed, so cell 2 re-ran and now reports the new value.
      assert Enum.at(merged, 1).output =~ "2"
    end

    test "an edit to a leaf cell leaves the definer's result intact" do
      markdown = """
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      add(1, 2)
      ```
      """

      first = Notebook.run(markdown, quiet: true)
      definer_output = Enum.at(first, 0).output

      edited = String.replace(markdown, "add(1, 2)", "add(10, 20)")

      assert {:ok, merged} = Notebook.rerun(first, edited, quiet: true, edited: 2)

      # Cell 1 did not change and nothing depends on cell 2, so its result is
      # the one from the first run.
      assert Enum.at(merged, 0).output == definer_output
      assert Enum.at(merged, 1).output =~ "30"
    end

    test "omitting :edited re-runs everything" do
      markdown = """
      ```cure
      1 + 1
      ```
      """

      first = Notebook.run(markdown, quiet: true)

      assert {:ok, merged} = Notebook.rerun(first, markdown, quiet: true)
      assert hd(merged).status == :ok
    end
  end
end
