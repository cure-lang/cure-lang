defmodule CureSiteWeb.StdlibController do
  @moduledoc """
  Routes `/stdlib` and `/stdlib/:module` to the ExDoc-powered Cure standard
  library documentation served from `priv/static/stdlib/`.

  Static ExDoc assets (`/stdlib/api-reference.html`, `/stdlib/Cure.Std.*.html`,
  `/stdlib/dist/*`) are served directly by `Plug.Static` in `CureSiteWeb.Endpoint`.
  This controller handles the directory root and clean module bookmarks:

    * `GET /stdlib` (and `/stdlib/`) -> redirects to `/stdlib/api-reference.html`
    * `GET /stdlib/Std.Core`         -> redirects to `/stdlib/Cure.Std.Core.html`
    * `GET /stdlib/<unknown>`        -> renders `404.html`
  """

  use CureSiteWeb, :controller

  alias CureSite.Stdlib

  def index(conn, _params) do
    redirect(conn, to: "/stdlib/api-reference.html")
  end

  def show(conn, %{"module" => module}) do
    normalized = String.replace_prefix(module, "Cure.", "")

    case Stdlib.module(normalized) do
      nil ->
        conn
        |> put_status(:not_found)
        |> put_view(html: CureSiteWeb.ErrorHTML)
        |> render("404.html")

      mod ->
        redirect(conn, to: "/stdlib/Cure.#{mod.module}.html")
    end
  end
end
