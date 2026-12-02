defmodule Cure.Doc.Refs do
  @moduledoc """
  Resolves inline-code references in docstrings into Markdown links.

  Cure docstrings mention other declarations in backticks -- `Std.Option`'s
  module doc says "Parallel to the Option half of `Std.Core`" -- but nothing in
  the pipeline turned those into links, so a reader could not follow them. This
  module rewrites the ones that resolve unambiguously.

  ## What gets rewritten

  Only inline code spans (`` `...` ``) outside fenced blocks. A span is
  rewritten when its contents name:

    * a known module -- `` `Std.Core` `` -> `[Std.Core](std_core.html)`
    * a known `Module.function/arity` -- `` `Std.List.map/2` `` ->
      `[Std.List.map/2](std_list.html#fn-map)`
    * a known `Module.function` -- `` `Std.List.map` `` ->
      `[Std.List.map](std_list.html#fn-map)`

  ## What is deliberately left alone

    * **Ambiguous bare names.** `` `map/2` `` with candidates in several modules
      is not guessed at; a wrong link is worse than no link.
    * **Anything inside a fenced code block.** Code is not prose.
    * **Spans that already are links.** `resolve/2` is idempotent: running it
      twice yields the same output.

  ## Index shape

  `resolve/2` takes the list of module doc maps produced by
  `Cure.Doc.Extractor.extract/1`, so the caller does not have to build a
  separate index:

      Cure.Doc.Refs.resolve(markdown, modules)

  Module names are matched exactly. `Std.Core` resolves; `Core` does not, since
  guessing a prefix would link the wrong module as soon as two namespaces share
  a basename.
  """

  @doc """
  Rewrite resolvable inline-code references in `markdown` into links.

  `modules` is the list of extracted module doc maps. Returns `markdown`
  unchanged when it contains no resolvable references.
  """
  @spec resolve(String.t() | nil, [map()] | map()) :: String.t()
  def resolve(nil, _modules), do: ""
  def resolve("", _modules), do: ""

  def resolve(markdown, %{symbols: _} = index) when is_binary(markdown) do
    markdown
    |> split_fences()
    |> Enum.map_join("\n", fn
      {:fence, text} -> text
      {:prose, text} -> rewrite_spans(text, index)
    end)
  end

  def resolve(markdown, modules) when is_binary(markdown) and is_list(modules) do
    resolve(markdown, build_index(modules))
  end

  @doc """
  Build the lookup index from extracted module doc maps.

  Exposed for tests and for callers that want to resolve many documents
  without rebuilding the index each time.

  Returns `%{modules: MapSet, symbols: %{String.t() => String.t()}}` where
  `symbols` maps a resolvable reference to its href.
  """
  @spec build_index([map()]) :: %{modules: MapSet.t(), symbols: %{String.t() => String.t()}}
  def build_index(modules) when is_list(modules) do
    module_names =
      modules
      |> Enum.map(& &1.module)
      |> Enum.filter(&is_binary/1)
      |> MapSet.new()

    symbols =
      Enum.reduce(modules, %{}, fn mod, acc ->
        name = Map.get(mod, :module)
        slug = module_slug(name)
        acc = Map.put(acc, name, slug <> ".html")

        acc
        |> add_function_refs(name, slug, Map.get(mod, :functions, []))
        |> add_type_refs(name, slug, Map.get(mod, :types, []))
        |> add_interface_refs(name, slug, Map.get(mod, :protocols, []))
      end)

    %{modules: module_names, symbols: symbols}
  end

  # -- Index construction ------------------------------------------------------

  defp add_function_refs(acc, mod, slug, functions) do
    Enum.reduce(functions, acc, fn f, acc ->
      name = Map.get(f, :name)
      arity = Map.get(f, :arity) || length(Map.get(f, :params, []))

      acc
      |> Map.put("#{mod}.#{name}/#{arity}", "#{slug}.html#fn-#{name}")
      |> Map.put("#{mod}.#{name}", "#{slug}.html#fn-#{name}")
    end)
  end

  defp add_type_refs(acc, mod, slug, types) do
    Enum.reduce(types, acc, fn t, acc ->
      name = Map.get(t, :name)
      Map.put(acc, "#{mod}.#{name}", "#{slug}.html#type-#{name}")
    end)
  end

  defp add_interface_refs(acc, mod, slug, protocols) do
    Enum.reduce(protocols, acc, fn p, acc ->
      name = Map.get(p, :name)
      Map.put(acc, "#{mod}.#{name}", "#{slug}.html#interface-#{name}")
    end)
  end

  defp module_slug(name) do
    name
    |> to_string()
    |> String.replace(".", "_")
    |> String.downcase()
  end

  # -- Span rewriting ----------------------------------------------------------

  # Split the document into fenced and non-fenced regions so code blocks are
  # never touched. A fence opens with ``` or ~~~ and closes with a line that is
  # exactly that marker; everything between is passed through verbatim.
  #
  # The open marker is carried in the accumulator rather than recovered from the
  # buffer, because the buffer is built in reverse and its head is the most
  # recent line, not the first.
  #
  # Every region is accumulated as `{kind, [line]}` -- a list, never a joined
  # binary -- so the final `Enum.join/2` sees one shape.
  defp split_fences(markdown) do
    markdown
    |> String.split("\n", trim: false)
    |> Enum.reduce({[], :prose, nil, []}, fn line, {regions, kind, marker, buf} ->
      cond do
        kind == :fence and fence_close?(line, marker) ->
          {push_region(regions, :fence, [line | buf]), :prose, nil, []}

        kind == :fence ->
          {regions, :fence, marker, [line | buf]}

        fence_open?(line) ->
          {push_region(regions, :prose, buf), :fence, fence_marker(line), [line]}

        true ->
          {regions, :prose, nil, [line | buf]}
      end
    end)
    |> then(fn {regions, kind, _marker, buf} ->
      regions |> push_region(kind, buf) |> Enum.reverse()
    end)
    |> Enum.map(fn {kind, lines} -> {kind, Enum.join(lines, "\n")} end)
  end

  defp push_region(regions, _kind, []), do: regions
  defp push_region(regions, kind, buf), do: [{kind, Enum.reverse(buf)} | regions]

  defp fence_open?(line), do: fence_marker(line) != nil

  defp fence_marker(line) do
    trimmed = String.trim_leading(line)

    cond do
      String.starts_with?(trimmed, "```") -> "```"
      String.starts_with?(trimmed, "~~~") -> "~~~"
      true -> nil
    end
  end

  defp fence_close?(_line, nil), do: false

  defp fence_close?(line, marker) do
    String.trim(line) == marker
  end

  # Rewrite `` `ref` `` spans whose contents resolve. A span is left alone when
  # it does not resolve, or when it contains whitespace or parentheses (which
  # means it is prose or a signature, not a reference).
  #
  # Idempotence falls out of the shape: a rewritten span becomes
  # `[Name](href)`, whose inner text `Name` is no longer inside backticks, so a
  # second pass finds nothing to rewrite.
  defp rewrite_spans(text, index) do
    Regex.replace(~r/`([^`\n]+)`/, text, fn whole, inner ->
      case lookup(inner, index) do
        nil -> whole
        href -> "[#{inner}](#{href})"
      end
    end)
  end

  # `build_index/1` puts every module name into `symbols` as well, so a single
  # lookup covers both modules and qualified symbols.
  defp lookup(inner, index) do
    inner = String.trim(inner)

    cond do
      inner == "" -> nil
      String.contains?(inner, " ") -> nil
      String.contains?(inner, "(") -> nil
      true -> Map.get(index.symbols, inner)
    end
  end
end
