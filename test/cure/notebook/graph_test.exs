defmodule Cure.Notebook.GraphTest do
  use ExUnit.Case, async: true

  alias Cure.Notebook.Graph

  describe "footprint/1" do
    test "a definition cell defines its name and references its body" do
      fp = Graph.footprint("fn add(a: Int, b: Int) -> Int = a + b")

      assert MapSet.member?(fp.defines, "add")
      # `a` and `b` are parameters, so they show up as variables too -- the
      # scan is syntactic and does not resolve scopes.
      assert MapSet.member?(fp.references, "a")
      assert MapSet.member?(fp.references, "b")
    end

    test "an expression cell defines nothing" do
      fp = Graph.footprint("1 + 1")

      assert MapSet.size(fp.defines) == 0
    end

    test "a cell that fails to parse yields an empty footprint" do
      fp = Graph.footprint("fn broken( = = =")

      assert MapSet.size(fp.defines) == 0
      assert MapSet.size(fp.references) == 0
    end
  end

  describe "build/2" do
    test "draws an edge from a definer to a later user" do
      markdown = """
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      add(1, 2)
      ```
      """

      graph = Graph.build(markdown)

      assert graph.cells == 2
      assert Graph.dependents(graph, 1) == [2]
    end

    test "does not draw an edge to a cell that does not reference the name" do
      markdown = """
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      1 + 1
      ```
      """

      graph = Graph.build(markdown)

      assert Graph.dependents(graph, 1) == []
    end

    test "does not draw an edge from a later definer to an earlier user" do
      markdown = """
      ```cure
      add(1, 2)
      ```

      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```
      """

      graph = Graph.build(markdown)

      # Cell 1 references `add`, but cell 2 defines it *after* -- there is no
      # reachable definition, so no edge in that direction.
      assert Graph.dependents(graph, 2) == []
    end

    test "a cell with no dependents is absent from the edge map" do
      markdown = """
      ```cure
      1 + 1
      ```
      """

      graph = Graph.build(markdown)

      assert graph.edges == %{}
    end
  end

  describe "invalidated/2" do
    test "an edit to the last cell invalidates only itself" do
      markdown = """
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      add(1, 2)
      ```
      """

      graph = Graph.build(markdown)

      assert Graph.invalidated(graph, 2) == [2]
    end

    test "an edit to a definer invalidates its transitive dependents" do
      markdown = """
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      add(1, 2)
      ```

      ```cure
      add(3, 4)
      ```
      """

      graph = Graph.build(markdown)

      assert Graph.invalidated(graph, 1) == [1, 2, 3]
    end

    test "an edit to an unrelated cell invalidates only itself" do
      markdown = """
      ```cure
      fn add(a: Int, b: Int) -> Int = a + b
      ```

      ```cure
      1 + 1
      ```

      ```cure
      add(1, 2)
      ```
      """

      graph = Graph.build(markdown)

      # Cell 2 is an unrelated expression: editing it leaves cell 3 alone.
      assert Graph.invalidated(graph, 2) == [2]
    end

    test "transitivity follows the chain" do
      markdown = """
      ```cure
      fn base(x: Int) -> Int = x
      ```

      ```cure
      fn middle(y: Int) -> Int = base(y)
      ```

      ```cure
      middle(1)
      ```
      """

      graph = Graph.build(markdown)

      assert Graph.invalidated(graph, 1) == [1, 2, 3]
      assert Graph.invalidated(graph, 2) == [2, 3]
      assert Graph.invalidated(graph, 3) == [3]
    end

    test "depends_on?/3 reports transitive reachability" do
      markdown = """
      ```cure
      fn base(x: Int) -> Int = x
      ```

      ```cure
      fn middle(y: Int) -> Int = base(y)
      ```

      ```cure
      middle(1)
      ```
      """

      graph = Graph.build(markdown)

      assert Graph.depends_on?(graph, 1, 3)
      refute Graph.depends_on?(graph, 3, 1)
      refute Graph.depends_on?(graph, 1, 1)
    end
  end
end
