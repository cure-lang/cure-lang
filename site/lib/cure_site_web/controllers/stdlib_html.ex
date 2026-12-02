defmodule CureSiteWeb.StdlibHTML do
  @moduledoc """
  HEEx templates for `CureSiteWeb.StdlibController`. Embeds every file
  under `stdlib_html/` (index, show, and the shared sidebar partial).
  """

  use CureSiteWeb, :html

  alias CureSite.Stdlib

  embed_templates("stdlib_html/*")

  @cure_kw_regex ~r/\b(type|proof|fn|interface|indices|struct|enum|actor|sup|app|mod|extern|local)\b/

  @doc "Render a module's public function signature as inline HTML."
  def render_signature(%{signature: sig}) when is_binary(sig) and sig != "" do
    highlight_cure_keywords(sig)
  end

  def render_signature(f) do
    params =
      Map.get(f, :params, [])
      |> Enum.map_join(", ", fn {name, type} ->
        ~s|#{escape(name)}: <span class="text-emerald-600 dark:text-emerald-400">#{escape(type)}</span>|
      end)

    ret =
      if Map.get(f, :return_type),
        do:
          ~s| -&gt; <span class="text-emerald-600 dark:text-emerald-400">#{escape(f.return_type)}</span>|,
        else: ""

    effects =
      case Map.get(f, :effects, []) do
        [] -> ""
        effs -> ~s| <span class="text-rose-500">! #{escape(Enum.join(effs, ", "))}</span>|
      end

    html =
      ~s|<span class="text-primary font-semibold">#{escape(f.name)}</span>| <>
        "(" <> params <> ")" <> ret <> effects

    Phoenix.HTML.raw(html)
  end

  defp escape(s) when is_binary(s),
    do: s |> Phoenix.HTML.html_escape() |> Phoenix.HTML.safe_to_string()

  defp escape(other), do: escape(to_string(other))

  @doc "Render a module doc body (markdown -> HTML)."
  def render_doc(nil), do: Phoenix.HTML.raw("")
  def render_doc(""), do: Phoenix.HTML.raw("")
  def render_doc(md), do: Phoenix.HTML.raw(Stdlib.markdown_to_html(md))

  @doc "Public function entries for a module (sorted, private functions dropped)."
  def public_functions(module) do
    (module.functions || [])
    |> Enum.filter(&(&1.visibility == :public))
    |> Enum.sort_by(&{&1.name, Map.get(&1, :arity) || length(Map.get(&1, :params, []))})
  end

  @doc "Short first-paragraph preview for use in the stdlib index cards."
  def first_line(nil), do: ""
  def first_line(""), do: ""

  def first_line(body) when is_binary(body) do
    body
    |> String.split(~r/\n\s*\n/, parts: 2)
    |> List.first()
    |> to_string()
    |> String.trim()
  end

  @doc """
  Full rendered type declaration.

  `Cure.Doc.Extractor` now emits a `:signature` carrying the declaration as
  written (`type Shape(l, t) indices ()`), so the template no longer has to
  reconstruct it from a name plus a variant list.
  """
  def type_signature(%{signature: sig}) when is_binary(sig) and sig != "",
    do: highlight_cure_keywords(sig)

  def type_signature(%{name: name}), do: highlight_cure_keywords("type #{name}")
  def type_signature(_), do: highlight_cure_keywords("type")

  @doc "Constructor entries for a type declaration (empty for plain aliases)."
  def constructors(%{constructors: list}) when is_list(list), do: list
  def constructors(_), do: []

  @doc "Full rendered interface/protocol declaration."
  def proto_signature(%{signature: sig}) when is_binary(sig) and sig != "",
    do: highlight_cure_keywords(sig)

  def proto_signature(%{name: name} = p),
    do: highlight_cure_keywords("interface #{name}#{proto_params_suffix(p)}")

  def proto_signature(_), do: highlight_cure_keywords("interface")

  defp highlight_cure_keywords(text) when is_binary(text) do
    html =
      text
      |> escape()
      |> String.replace(@cure_kw_regex, fn kw ->
        ~s|<span class="text-orange-600 dark:text-orange-400 font-semibold">#{kw}</span>|
      end)

    Phoenix.HTML.raw(html)
  end

  @doc """
  Textual suffix for an interface declaration.

  `type_params` is now a rendered string (`"t"`, `"t, e"`) rather than a
  list, so it is spliced directly.
  """
  def proto_params_suffix(%{type_params: params}) when is_binary(params) and params != "",
    do: "(" <> params <> ")"

  def proto_params_suffix(%{type_params: [_ | _] = params}),
    do: "(" <> Enum.join(params, ", ") <> ")"

  def proto_params_suffix(_), do: ""
end
