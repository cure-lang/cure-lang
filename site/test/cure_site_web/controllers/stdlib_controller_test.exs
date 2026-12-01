defmodule CureSiteWeb.StdlibControllerTest do
  use CureSiteWeb.ConnCase, async: true

  test "GET /stdlib renders the index with all module groups", %{conn: conn} do
    conn = get(conn, ~p"/stdlib")
    assert html_response(conn, 200) =~ "Standard Library"
    assert html_response(conn, 200) =~ "Core &amp; Type System"
    assert html_response(conn, 200) =~ "Proofs &amp; Formal Verification"
    assert html_response(conn, 200) =~ "Std.Core"
  end

  test "GET /stdlib/:module renders module show page", %{conn: conn} do
    conn = get(conn, ~p"/stdlib/Std.Core")
    assert html_response(conn, 200) =~ "Std.Core"
    assert html_response(conn, 200) =~ "View source"
  end

  test "GET /stdlib/:module returns 404 for unknown module", %{conn: conn} do
    conn = get(conn, ~p"/stdlib/Std.UnknownModule")
    assert html_response(conn, 404) =~ "Page not found"
  end

  test "GET /docs/latest redirects to canonical HexDocs", %{conn: conn} do
    conn = get(conn, ~p"/docs/latest")
    assert redirected_to(conn, 302) == "https://hexdocs.pm/cure/"
  end

  test "GET /docs/:version redirects to versioned HexDocs", %{conn: conn} do
    conn = get(conn, ~p"/docs/0.37.1")
    assert redirected_to(conn, 302) == "https://hexdocs.pm/cure/0.37.1/"

    conn = get(conn, ~p"/docs/v0.37.1")
    assert redirected_to(conn, 302) == "https://hexdocs.pm/cure/0.37.1/"
  end
end
