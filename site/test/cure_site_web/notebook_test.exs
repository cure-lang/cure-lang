defmodule CureSiteWeb.NotebookTest do
  use ExUnit.Case, async: false

  alias CureSiteWeb.Notebook

  defp start_notebook(cells) do
    id = "test-#{System.unique_integer([:positive])}"
    {:ok, pid} = Notebook.ensure_started(id)
    :ok = Notebook.set_cells(pid, cells)
    on_exit(fn -> if Process.alive?(pid), do: GenServer.stop(pid) end)
    pid
  end

  describe "cells/1 and set_cells/2" do
    test "round-trips a cell list" do
      pid = start_notebook([%{code: "1 + 1"}])

      assert [%{index: 1, code: "1 + 1"}] = Notebook.cells(pid)
    end

    test "assigns sequential indices" do
      pid = start_notebook([%{code: "a"}, %{code: "b"}, %{code: "c"}])

      assert Enum.map(Notebook.cells(pid), & &1.index) == [1, 2, 3]
    end
  end

  describe "markdown/1" do
    test "renders cells back to Cure fences" do
      pid = start_notebook([%{code: "1 + 1"}])
      md = Notebook.markdown(pid)

      assert md =~ "```cure"
      assert md =~ "1 + 1"
    end

    test "a skip flag becomes the skip fence tag" do
      pid = start_notebook([%{code: "nope()", skip: true}])

      assert Notebook.markdown(pid) =~ "```cure skip"
    end
  end

  describe "run/2" do
    test "evaluates cells in order" do
      pid =
        start_notebook([%{code: "fn add(a: Int, b: Int) -> Int = a + b"}, %{code: "add(1, 2)"}])

      assert {:ok, results} = Notebook.run(pid)
      assert length(results) == 2
      assert Enum.all?(results, &(&1.status == :ok))
      assert Enum.at(results, 1).output =~ "3"
    end

    test "a later cell can call a function an earlier cell defined" do
      pid = start_notebook([%{code: "fn double(x: Int) -> Int = x * 2"}, %{code: "double(21)"}])

      assert {:ok, results} = Notebook.run(pid)
      assert Enum.at(results, 1).output =~ "42"
    end

    test "a failing cell stops the run" do
      pid = start_notebook([%{code: "1 + 1"}, %{code: "nope()"}, %{code: "2 + 2"}])

      assert {:ok, results} = Notebook.run(pid)
      assert length(results) == 2
      assert Enum.at(results, 1).status == :error
    end

    test "a second run reuses the cache" do
      pid =
        start_notebook([%{code: "fn add(a: Int, b: Int) -> Int = a + b"}, %{code: "add(1, 2)"}])

      assert {:ok, first} = Notebook.run(pid)
      assert Enum.at(first, 1).output =~ "3"

      # No edit: the cached results are carried over, still correct.
      assert {:ok, second} = Notebook.run(pid)
      assert Enum.at(second, 1).output =~ "3"
    end

    test "an edit invalidates only the affected cells" do
      pid =
        start_notebook([%{code: "fn add(a: Int, b: Int) -> Int = a + b"}, %{code: "add(1, 2)"}])

      assert {:ok, _} = Notebook.run(pid)

      # Edit cell 2 only.
      cells = Notebook.cells(pid)

      cells =
        Enum.map(cells, fn c -> if c.index == 2, do: %{c | code: "add(10, 20)"}, else: c end)

      :ok = Notebook.set_cells(pid, cells)

      assert {:ok, results} = Notebook.run(pid)

      # Cell 1 was not stale, so its cached output is carried over.
      assert Enum.at(results, 0).output =~ "defined add/2"
      # Cell 2 re-ran.
      assert Enum.at(results, 1).output =~ "30"
    end

    test "the session stays responsive after a run" do
      pid = start_notebook([%{code: "1 + 1"}])

      assert {:ok, _} = Notebook.run(pid)

      # The GenServer must still answer after an evaluation -- the run
      # happens in a separate process, not in the session itself.
      assert [%{code: "1 + 1"}] = Notebook.cells(pid)
    end
  end

  describe "ensure_started/1" do
    test "returns the same process for the same id" do
      id = "same-#{System.unique_integer([:positive])}"
      {:ok, pid1} = Notebook.ensure_started(id)
      {:ok, pid2} = Notebook.ensure_started(id)

      assert pid1 == pid2
      on_exit(fn -> if Process.alive?(pid1), do: GenServer.stop(pid1) end)
    end

    test "starts a fresh process for a new id" do
      {:ok, pid1} = Notebook.ensure_started("a-#{System.unique_integer([:positive])}")
      {:ok, pid2} = Notebook.ensure_started("b-#{System.unique_integer([:positive])}")

      assert pid1 != pid2
      on_exit(fn -> if Process.alive?(pid1), do: GenServer.stop(pid1) end)
      on_exit(fn -> if Process.alive?(pid2), do: GenServer.stop(pid2) end)
    end
  end

  describe "results/1 and idle shutdown" do
    test "results/1 returns the last run's results" do
      pid = start_notebook([%{code: "1 + 1"}])

      assert Notebook.results(pid) == []
      assert {:ok, results} = Notebook.run(pid)
      assert Notebook.results(pid) == results
    end

    test "shuts down cleanly after idle_timeout_ms" do
      id = "idle-#{System.unique_integer([:positive])}"
      {:ok, pid} = Notebook.start_link(id: id, idle_timeout_ms: 30)
      ref = Process.monitor(pid)

      assert_receive {:DOWN, ^ref, :process, ^pid, :normal}, 500
    end
  end

  describe "Livebook-parity features" do
    test "supports mixed markdown and Cure cells" do
      pid =
        start_notebook([
          %{type: :markdown, code: "# Intro"},
          %{type: :code, code: "fn add(a: Int, b: Int) -> Int = a + b"},
          %{type: :markdown, code: "Call it:"},
          %{type: :code, code: "add(20, 22)"}
        ])

      assert {:ok, results} = Notebook.run(pid)
      assert Enum.map(results, & &1.index) == [2, 4]
      assert Enum.at(results, 1).output =~ "42"
    end

    test "tracks stale cells after edits" do
      pid =
        start_notebook([
          %{code: "fn add(a: Int, b: Int) -> Int = a + b"},
          %{code: "add(1, 2)"}
        ])

      assert MapSet.equal?(Notebook.stale_indices(pid), MapSet.new([1, 2]))
      assert {:ok, _} = Notebook.run(pid)
      assert MapSet.size(Notebook.stale_indices(pid)) == 0

      :ok =
        Notebook.set_cells(pid, [
          %{code: "fn add(a: Int, b: Int) -> Int = a * b"},
          %{code: "add(1, 2)"}
        ])

      assert MapSet.equal?(Notebook.stale_indices(pid), MapSet.new([1, 2]))
    end

    test "run_cell/2 evaluates a single target cell" do
      pid =
        start_notebook([
          %{code: "fn sq(x: Int) -> Int = x * x"},
          %{code: "sq(6)"}
        ])

      assert {:ok, results} = Notebook.run_cell(pid, 2)
      res2 = Enum.find(results, &(&1.index == 2))
      assert res2.status == :ok
      assert res2.output =~ "36"
    end

    test "moves and inserts cells" do
      pid = start_notebook([%{code: "1 + 1"}, %{code: "2 + 2"}])
      moved = Notebook.move_cell(pid, 2, :up)
      assert Enum.map(moved, & &1.code) == ["2 + 2", "1 + 1"]

      inserted = Notebook.insert_cell(pid, 2, %{type: :markdown, code: "Middle"})
      assert Enum.map(inserted, & &1.type) == [:code, :markdown, :code]
    end

    test "exports and imports .livemd" do
      pid =
        start_notebook([
          %{type: :markdown, code: "# Tour"},
          %{type: :code, code: "1 + 2"}
        ])

      livemd = Notebook.export_livemd(pid)
      assert livemd =~ "Cure.Livebook"
      assert livemd =~ "SmartCell"

      pid2 = start_notebook([])
      cells = Notebook.import_source(pid2, livemd)
      assert Enum.any?(cells, &(&1.type == :code and &1.code == "1 + 2"))
    end
  end
end
