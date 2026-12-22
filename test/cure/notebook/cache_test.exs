defmodule Cure.Notebook.CacheTest do
  # async: false -- the round-trip tests drive `Cure.Notebook.run/2`, which
  # compiles and loads the process-global `:"Cure.Repl.Session"` BEAM module.
  use ExUnit.Case, async: false

  alias Cure.Notebook
  alias Cure.Notebook.Cache

  @markdown """
  ```cure
  fn add(a: Int, b: Int) -> Int = a + b
  ```

  ```cure
  add(1, 2)
  ```
  """

  describe "hash/1" do
    test "is stable for the same input" do
      assert Cache.hash("1 + 1") == Cache.hash("1 + 1")
    end

    test "differs for different input" do
      refute Cache.hash("1 + 1") == Cache.hash("1 + 2")
    end
  end

  describe "path_for/1" do
    test "strips both segments of the .cure.md extension" do
      assert Cache.path_for("tour.cure.md") == "tour.cnb"
      assert Cache.path_for("/tmp/demo.cure.md") == "/tmp/demo.cnb"
    end

    test "falls back to stripping the final extension" do
      assert Cache.path_for("notes.md") == "notes.cnb"
      assert Cache.path_for("notes.txt") == "notes.cnb"
    end

    test "leaves a name with no extension alone" do
      assert Cache.path_for("notes") == "notes.cnb"
    end
  end

  describe "build/3" do
    test "stamps every cell with a hash and its result" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      assert length(cache.cells) == 2
      assert Enum.all?(cache.cells, &is_binary(&1.hash))
      assert Enum.all?(cache.cells, &(&1.status in [:ok, :skipped, :error]))
      assert cache.cnb_vsn == "0.1"
      assert is_binary(cache.source_hash)
    end

    test "carries the dependency graph" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      assert Cure.Notebook.Graph.dependents(cache.graph, 1) == [2]
    end
  end

  describe "save/2 and load/2" do
    test "round-trips a cache" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      path = Path.join(System.tmp_dir!(), "cure_cnb_test_#{System.unique_integer([:positive])}.cnb")
      on_exit(fn -> File.rm(path) end)

      assert :ok = Cache.save(cache, path)
      assert {:ok, loaded} = Cache.load(path)

      assert loaded.cnb_vsn == cache.cnb_vsn
      assert loaded.source_hash == cache.source_hash
      assert length(loaded.cells) == 2
    end

    test "returns an error for a missing file" do
      assert {:error, {:file_read_error, _, :enoent}} =
               Cache.load("/nonexistent/path/notebook.cnb")
    end

    test "returns :corrupt for a malformed file" do
      path = Path.join(System.tmp_dir!(), "cure_cnb_bad_#{System.unique_integer([:positive])}.cnb")
      File.write!(path, "not a cnb file")
      on_exit(fn -> File.rm(path) end)

      assert {:error, :corrupt} = Cache.load(path)
    end
  end

  describe "stale_cells/3" do
    test "nothing is stale when the source is unchanged" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      assert Cache.stale_cells(cache, @markdown) == []
    end

    test "an edit to cell 1 makes it and its dependents stale" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      edited = String.replace(@markdown, "a + b", "a * b")

      assert Cache.stale_cells(cache, edited) == [1, 2]
    end

    test "an edit to a leaf cell makes only that cell stale" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      edited = String.replace(@markdown, "add(1, 2)", "add(10, 20)")

      assert Cache.stale_cells(cache, edited) == [2]
    end

    test "a new cell is stale" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      extended = @markdown <> "\n```cure\n1 + 1\n```\n"

      assert Cache.stale_cells(cache, extended) == [3]
    end

    test "toggling a cell tag makes that cell stale" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      tagged = String.replace(@markdown, "```cure\nadd(1, 2)", "```cure skip\nadd(1, 2)")

      assert Cache.stale_cells(cache, tagged) == [2]
    end
  end

  describe "fresh_results/2" do
    test "excludes the stale cells" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      fresh = Cache.fresh_results(cache, [2])

      assert Map.has_key?(fresh, 1)
      refute Map.has_key?(fresh, 2)
      assert fresh[1].output =~ "defined add/2"
    end
  end

  describe "Notebook.run_cached/3" do
    test "re-runs only the stale cells and carries the rest over" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      edited = String.replace(@markdown, "add(1, 2)", "add(10, 20)")

      assert {:ok, merged, updated} = Notebook.run_cached(cache, edited, quiet: true)

      # Cell 1 was not stale, so its cached output is carried over.
      assert Enum.at(merged, 0).output =~ "defined add/2"
      # Cell 2 was stale and re-ran with the new arguments.
      assert Enum.at(merged, 1).output =~ "30"
      # The returned cache reflects the new source.
      assert updated.source_hash == Cache.hash(edited)
    end

    test "an edit to a definer re-runs its dependents" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      edited = String.replace(@markdown, "a + b", "a * b")

      assert {:ok, merged, _updated} = Notebook.run_cached(cache, edited, quiet: true)

      assert Enum.at(merged, 1).output =~ "2"
    end

    test "honours a caller-supplied :only alongside staleness" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      # Both cells are stale after this edit, but the caller asks for cell 1
      # only. The intersection is cell 1, so cell 2's cached output survives.
      edited = String.replace(@markdown, "a + b", "a * b")

      assert {:ok, merged, _updated} =
               Notebook.run_cached(cache, edited, quiet: true, only: [1])

      assert Enum.at(merged, 0).output =~ "defined add/2"
      assert Enum.at(merged, 1).output =~ "3"
    end

    test "shrinking a notebook prunes deleted cells from merged results" do
      results = Notebook.run(@markdown, quiet: true)
      cache = Cache.build(@markdown, results)

      shrunk = "```cure\nfn add(a: Int, b: Int) -> Int = a + b\n```\n"

      assert {:ok, merged, updated} = Notebook.run_cached(cache, shrunk, quiet: true)

      assert length(merged) == 1
      assert hd(merged).index == 1
      assert length(updated.cells) == 1
    end
  end
end
