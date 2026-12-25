defmodule CureSiteWeb.NotebookLiveTest do
  use CureSiteWeb.ConnCase, async: false

  import Phoenix.LiveViewTest

  defp notebook_id, do: "live-#{System.unique_integer([:positive])}"

  test "renders the notebook page with an empty cell list", %{conn: conn} do
    id = notebook_id()
    {:ok, _view, html} = live(conn, "/notebook/#{id}")

    assert html =~ "Notebook"
    assert html =~ "Add cell"
    assert html =~ "Run"
  end

  test "adds a cell and renders its textarea", %{conn: conn} do
    id = notebook_id()
    {:ok, view, _html} = live(conn, "/notebook/#{id}")

    html = view |> element("button", "Add cell") |> render_click()

    assert html =~ "cell 1"
    assert has_element?(view, "textarea")
  end

  test "editing a cell and running shows the result", %{conn: conn} do
    id = notebook_id()
    {:ok, view, _html} = live(conn, "/notebook/#{id}")

    view |> element("button", "Add cell") |> render_click()

    view
    |> form("form[phx-value-index='1']", %{code: "1 + 1"})
    |> render_change()

    html = view |> element("button", "Run") |> render_click()

    assert html =~ "=&gt; 2"
  end

  test "a cell defined in one cell is callable from the next", %{conn: conn} do
    id = notebook_id()
    {:ok, view, _html} = live(conn, "/notebook/#{id}")

    view |> element("button", "Add cell") |> render_click()
    view |> element("button", "Add cell") |> render_click()

    view
    |> form("form[phx-value-index='1']", %{code: "fn add(a: Int, b: Int) -> Int = a + b"})
    |> render_change()

    view
    |> form("form[phx-value-index='2']", %{code: "add(1, 2)"})
    |> render_change()

    html = view |> element("button", "Run") |> render_click()

    assert html =~ "defined add/2"
    assert html =~ "=&gt; 3"
  end

  test "a cell can be removed", %{conn: conn} do
    id = notebook_id()
    {:ok, view, _html} = live(conn, "/notebook/#{id}")

    view |> element("button", "Add cell") |> render_click()
    assert has_element?(view, "textarea")

    html = view |> element("button", "remove") |> render_click()

    refute html =~ "cell 1"
  end

  test "the notebook session persists cells and results across a remount", %{conn: conn} do
    id = notebook_id()
    {:ok, view, _html} = live(conn, "/notebook/#{id}")

    view |> element("button", "Add cell") |> render_click()

    view
    |> form("form[phx-value-index='1']", %{code: "1 + 1"})
    |> render_change()

    view |> element("button", "Run") |> render_click()

    # A second mount with the same id sees both the cell and its last result.
    {:ok, _view2, html} = live(conn, "/notebook/#{id}")

    assert html =~ "cell 1"
    assert html =~ "=&gt; 2"
  end

  test "toggling skip prevents a cell from being evaluated", %{conn: conn} do
    id = notebook_id()
    {:ok, view, _html} = live(conn, "/notebook/#{id}")

    view |> element("button", "Add cell") |> render_click()

    view
    |> form("form[phx-value-index='1']", %{code: "nope()"})
    |> render_change()

    view |> element("input[type='checkbox'][phx-value-index='1']") |> render_click()
    html = view |> element("button", "Run") |> render_click()

    assert html =~ "skipped"
  end

  test "adds a Markdown cell and exports .livemd", %{conn: conn} do
    id = notebook_id()
    {:ok, view, _html} = live(conn, "/notebook/#{id}")

    view |> element("button", "Add Markdown") |> render_click()
    view |> element("button", "Add cell") |> render_click()

    view
    |> form("form[phx-value-index='2']", %{code: "20 + 22"})
    |> render_change()

    html = view |> element("button", "Evaluate") |> render_click()
    assert html =~ "=&gt; 42"

    exported = view |> element("button", "Export .livemd") |> render_click()
    assert exported =~ "Cure.Livebook"
    assert exported =~ "SmartCell"
  end

  test "broadcasts updates across two mounted views on the same session", %{conn: conn} do
    id = notebook_id()
    {:ok, view1, _html} = live(conn, "/notebook/#{id}")
    {:ok, view2, _html} = live(conn, "/notebook/#{id}")

    view1 |> element("button", "Add cell") |> render_click()

    assert render(view2) =~ "cell 1"
  end
end
