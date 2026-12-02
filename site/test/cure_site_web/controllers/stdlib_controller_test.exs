defmodule CureSiteWeb.StdlibControllerTest do
  use CureSiteWeb.ConnCase, async: true

  test "GET /stdlib redirects to the ExDoc-powered standard library index", %{conn: conn} do
    conn = get(conn, ~p"/stdlib")
    assert redirected_to(conn, 302) == "/stdlib/api-reference.html"
  end

  test "GET /stdlib/api-reference.html serves the ExDoc standard library reference", %{conn: conn} do
    conn = get(conn, "/stdlib/api-reference.html")
    body = html_response(conn, 200)
    assert body =~ "Cure Standard Library"
    assert body =~ "ExDoc"
    assert body =~ "Cure.Std.Core.html"
    assert body =~ "Cure.Std.Option.html"
  end

  test "GET /stdlib/Cure.Std.Core.html serves the ExDoc module page", %{conn: conn} do
    conn = get(conn, "/stdlib/Cure.Std.Core.html")
    body = html_response(conn, 200)
    assert body =~ "Std.Core"
    assert body =~ "ExDoc"
  end

  test "GET /stdlib/:module redirects known stdlib module bookmarks to ExDoc", %{conn: conn} do
    conn = get(conn, ~p"/stdlib/Std.Core")
    assert redirected_to(conn, 302) == "/stdlib/Cure.Std.Core.html"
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
    conn = get(conn, ~p"/docs/0.37.2")
    assert redirected_to(conn, 302) == "https://hexdocs.pm/cure/0.37.2/"

    conn = get(conn, ~p"/docs/v0.37.2")
    assert redirected_to(conn, 302) == "https://hexdocs.pm/cure/0.37.2/"
  end
end
