defmodule CureSiteWeb.RedirectController do
  @moduledoc """
  Permanent and versioned redirects for documentation URLs.

    * `/standard-library` -> `/stdlib` (the old monolithic page replaced in v0.28.x)
    * `/docs/latest` -> canonical ExDoc API reference on HexDocs
    * `/docs/:version` -> version-pinned ExDoc API reference on HexDocs
  """

  use CureSiteWeb, :controller

  @hexdocs_base "https://hexdocs.pm/cure"

  def to_stdlib(conn, _params) do
    conn
    |> put_status(:moved_permanently)
    |> redirect(to: ~p"/stdlib")
  end

  def to_docs_latest(conn, _params) do
    conn
    |> put_status(:found)
    |> redirect(external: @hexdocs_base <> "/")
  end

  def to_docs_version(conn, %{"version" => version}) do
    clean = String.trim_leading(version, "v")

    conn
    |> put_status(:found)
    |> redirect(external: @hexdocs_base <> "/" <> URI.encode_www_form(clean) <> "/")
  end
end
