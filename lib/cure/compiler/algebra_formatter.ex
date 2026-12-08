defmodule Cure.Compiler.AlgebraFormatter do
  @moduledoc """
  AST-driven pretty-printer for Cure source, built on top of
  `Cure.Compiler.Algebra` (an `Inspect.Algebra`-style document module).

  Opt-in via `cure fmt --algebra`. The existing byte-level safe
  formatter (`Cure.Compiler.Formatter`) remains the default for
  v0.20.0 and will be promoted to `--algebra` as the default in
  v0.21.0.

  ## Layering

  Rather than rewrite every node's surface syntax, the v0.20.0
  algebra formatter delegates per-node rendering to
  `Cure.Compiler.Printer.quoted_to_string/2`. The AST walker here is
  responsible only for the outer layout:

    * Preserving standalone `{:comment, meta, text}` nodes as real
      `# <text>` lines.
    * Emitting a blank line between consecutive top-level definitions.
    * Descending into `:container` nodes so comments nested inside
      them come back out in source order.

  ## Round-trip verification

  Callers are expected to round-trip the result: re-lex, re-parse,
  and compare the AST (modulo comment placement) against the input.
  `Cure.Compiler.Formatter.format_algebra/2` performs that check and
  returns `{:error, reason}` on any parse or round-trip mismatch.
  """

  alias Cure.Compiler.{Algebra, Printer}

  @default_width 98
  @default_indent "  "

  @doc """
  Render a Cure AST (with `preserve_comments: true` lexer output) into
  a formatted source binary.
  """
  @spec format(term(), keyword()) :: binary()
  def format(ast, opts \\ []) do
    width = Keyword.get(opts, :width, @default_width)
    indent = Keyword.get(opts, :indent, @default_indent)
    fixity = Keyword.get(opts, :fixity) || Printer.fixity_for_ast(ast, opts)

    ast
    |> document(indent, fixity)
    |> Algebra.format(width)
    |> IO.iodata_to_binary()
    |> ensure_trailing_newline()
  end

  @spec document(term(), binary(), Cure.Compiler.Parser.FixityTable.t() | nil) :: Algebra.t()
  def document(ast, indent, fixity \\ nil) do
    case ast do
      {:block, _meta, children} ->
        sequence_doc(children, indent, 0, fixity)

      {:container, meta, body} ->
        container_doc(meta, body, indent, 0, fixity)

      {:comment, _meta, text} when is_binary(text) ->
        Algebra.string("# " <> text)

      _ ->
        printed_doc(ast, indent, fixity)
    end
  end

  # Render a sequence of statements with a blank line between them.
  # Comments attach to the following non-comment statement, and consecutive
  # bare `use` imports stay grouped as a single tight block (no blank lines
  # between adjacent imports).
  defp sequence_doc(children, indent, depth, fixity) do
    children
    |> group_with_comments()
    |> coalesce_import_groups()
    |> Enum.map(&group_doc(&1, indent, depth, fixity))
    |> intersperse(Algebra.line(2))
    |> Algebra.concat()
  end

  defp coalesce_import_groups(groups) do
    groups
    |> Enum.reduce([], fn
      [{:import, _, _} = imp], [[{:import, _, _} | _] = prev | rest] ->
        [prev ++ [imp] | rest]

      group, acc ->
        [group | acc]
    end)
    |> Enum.reverse()
  end

  defp group_with_comments(children) do
    {groups, pending} =
      Enum.reduce(children, {[], []}, fn
        {:comment, _, _} = node, {groups, pending} ->
          {groups, pending ++ [node]}

        node, {groups, pending} ->
          {groups ++ [pending ++ [node]], []}
      end)

    if pending == [], do: groups, else: groups ++ [pending]
  end

  defp group_doc(nodes, indent, depth, fixity) do
    nodes
    |> Enum.map(&single_node_doc(&1, indent, depth, fixity))
    |> intersperse(Algebra.line())
    |> Algebra.concat()
  end

  defp single_node_doc({:comment, _, text}, _indent, _depth, _fixity) do
    Algebra.string("# " <> text)
  end

  defp single_node_doc({:doc_comment, meta, text}, _indent, _depth, _fixity) when is_binary(text) do
    fenced? = is_list(meta) and Keyword.get(meta, :fenced, false)
    doc_comment_doc(text, fenced?)
  end

  defp single_node_doc({:container, meta, body}, indent, depth, fixity) do
    container_doc(meta, body, indent, depth, fixity)
  end

  defp single_node_doc({:block, _meta, children}, indent, depth, fixity) do
    sequence_doc(children, indent, depth, fixity)
  end

  defp single_node_doc({_tag, meta, _children} = node, indent, _depth, fixity) when is_list(meta) do
    maybe_prepend_doc(meta, printed_doc(node, indent, fixity))
  end

  defp single_node_doc(node, indent, _depth, fixity) do
    printed_doc(node, indent, fixity)
  end

  # Module-like containers have their header emitted explicitly so we
  # can walk their body as a sequence of algebra docs (which picks up
  # nested comments). Struct and enum containers fall back to the
  # Printer for compact rendering.
  defp container_doc(meta, body, indent, depth, fixity) do
    case Keyword.get(meta, :container_type) do
      type when type in [:module, :protocol, :trait, :proof] ->
        header = container_header(meta)
        body_doc = sequence_doc(body, indent, depth + 1, fixity)
        inner_doc = prepend_module_doc(meta, body, body_doc)

        mod_doc =
          if inner_doc == Algebra.empty() do
            header
          else
            Algebra.concat([
              header,
              Algebra.line(),
              Algebra.string(indent),
              Algebra.nest(inner_doc, String.length(indent))
            ])
          end

        case Keyword.get(meta, :decorator) do
          nil ->
            mod_doc

          dec ->
            Algebra.concat([printed_doc(dec, indent, fixity), Algebra.line(), mod_doc])
        end

      _ ->
        maybe_prepend_doc(meta, printed_doc({:container, meta, body}, indent, fixity))
    end
  end

  defp prepend_module_doc(meta, body, body_doc) do
    case Keyword.get(meta, :doc) do
      doc when is_binary(doc) and doc != "" ->
        fenced? = Keyword.get(meta, :doc_style) == :fenced
        doc_block = doc_comment_doc(doc, fenced?)

        if body == [] do
          doc_block
        else
          Algebra.concat([doc_block, Algebra.line(2), body_doc])
        end

      _ ->
        body_doc
    end
  end

  defp doc_comment_doc(doc, true) do
    body_lines =
      doc
      |> String.trim_trailing("\n")
      |> String.split("\n")
      |> Enum.map(fn
        "" -> Algebra.string("\n")
        line -> Algebra.concat(Algebra.line(), Algebra.string(line))
      end)

    Algebra.concat([Algebra.string("###") | body_lines] ++ [Algebra.line(), Algebra.string("###")])
  end

  defp doc_comment_doc(doc, _fenced?) do
    doc
    |> String.trim_trailing("\n")
    |> String.split("\n")
    |> Enum.map(fn
      "" -> Algebra.string("##")
      line -> Algebra.string("## " <> line)
    end)
    |> intersperse(Algebra.line())
    |> Algebra.concat()
  end

  defp container_header(meta) do
    name = Keyword.get(meta, :name, "Unnamed")
    type_params = Keyword.get(meta, :type_params, [])

    text =
      case Keyword.get(meta, :container_type) do
        :module ->
          "mod " <> name

        :protocol ->
          "proto " <> name <> tp_string(type_params)

        :trait ->
          proto = Keyword.get(meta, :protocol, "")
          for_type = Keyword.get(meta, :for, "")
          "impl " <> proto <> " for " <> for_type

        :proof ->
          "proof " <> name

        _ ->
          name
      end

    Algebra.string(text)
  end

  defp tp_string([]), do: ""
  defp tp_string(list), do: "(" <> Enum.join(list, ", ") <> ")"

  # -- Helpers ---------------------------------------------------------------

  # The Printer renders a node relative to column 0. Its lines are joined
  # with `Algebra.line/0` rather than kept in one string so that an
  # enclosing `nest` indents every line of a multi-line node (a `match` or
  # `pickup` body, say), not just the first. A blank line is a bare "\n"
  # so it carries no indentation.
  defp printed_doc(node, indent, fixity) do
    opts = if fixity, do: [indent: indent, fixity: fixity], else: [indent: indent]
    [first | rest] = String.split(Printer.quoted_to_string(node, opts), "\n")

    rest
    |> Enum.map(fn
      "" -> Algebra.string("\n")
      line -> Algebra.concat(Algebra.line(), Algebra.string(line))
    end)
    |> then(&Algebra.concat([Algebra.string(first) | &1]))
  end

  defp maybe_prepend_doc(meta, doc_node) when is_list(meta) do
    case Keyword.get(meta, :doc) do
      doc when is_binary(doc) and doc != "" ->
        fenced? = Keyword.get(meta, :doc_style) == :fenced
        Algebra.concat([doc_comment_doc(doc, fenced?), Algebra.line(), doc_node])

      _ ->
        doc_node
    end
  end

  defp intersperse([], _sep), do: []
  defp intersperse([single], _sep), do: [single]
  defp intersperse([head | rest], sep), do: [head, sep | intersperse(rest, sep)]

  defp ensure_trailing_newline(""), do: ""

  defp ensure_trailing_newline(str) do
    if String.ends_with?(str, "\n"), do: str, else: str <> "\n"
  end
end
