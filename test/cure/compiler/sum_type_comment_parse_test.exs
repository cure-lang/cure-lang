defmodule Cure.Compiler.SumTypeCommentParseTest do
  # Regression: a `#` comment inside a sum-type (ADT) declaration must not break
  # the variant list.
  #
  # Reported from the `cure-ml-kem` project, where a `#` comment inside a
  # multi-variant `type` declaration produced `Unexpected token " | "`. The
  # failure was initially misattributed to constructor syntax; it is really a
  # trivia problem. `##`/`###` doc comments are ALWAYS lexed as `:doc_comment`
  # tokens, and plain `#` comments become `:line_comment` tokens whenever the
  # caller sets `preserve_comments: true` (the formatter path). The ADT variant
  # loop only skipped NEWLINES, so a comment sitting between two variants made
  # the loop report "no more variants" and left the following `|` unconsumed —
  # one `Unexpected token "|"` per remaining variant.
  #
  # The minimal probe from the report: identical declarations, differing only by
  # the trailing comment. Without the comment both paths always parsed; with it
  # the comment-preserving path failed.
  use ExUnit.Case, async: true

  # Parse through the comment-preserving path the formatter uses. This is the
  # path that carries `:line_comment` tokens, and therefore the one that broke.
  defp parse_preserving_comments(src) do
    {:ok, tokens} =
      Cure.Compiler.Lexer.tokenize(src, emit_events: false, preserve_comments: true)

    Cure.Compiler.Parser.parse(tokens, emit_events: false)
  end

  # Parse through the default path (plain `#` comments dropped by the lexer).
  defp parse_default(src) do
    {:ok, tokens} = Cure.Compiler.Lexer.tokenize(src, emit_events: false)
    Cure.Compiler.Parser.parse(tokens, emit_events: false)
  end

  # Find the parsed node for the declaration named `name`, anywhere in the AST.
  defp find_named(ast, name) do
    ast
    |> List.wrap()
    |> Enum.flat_map(&walk/1)
    |> Enum.find(fn
      {_tag, meta, _ch} when is_list(meta) -> Keyword.get(meta, :name) == name
      _ -> false
    end)
  end

  defp walk({_tag, _meta, ch} = node) when is_list(ch), do: [node | Enum.flat_map(ch, &walk/1)]
  defp walk(node), do: [node]

  # The variant count of a parsed `type Level = …` declaration, or `:not_a_container`
  # when the declaration degraded to an alias / single-ctor form.
  defp variant_count(ast, name) do
    case find_named(ast, name) do
      {:container, _meta, variants} -> length(variants)
      _ -> :not_a_container
    end
  end

  @variants_without_comment """
  mod X
    type Level =
      | Done
      | L2(Level)
      | L4(Level)
  """

  @variants_with_comment """
  mod X
    type Level =
      | Done   # terminal
      | L2(Level)
      | L4(Level)
  """

  test "the minimal probe: the comment is the only difference" do
    # Baseline: without the comment, both paths always parsed.
    assert {:ok, ast} = parse_default(@variants_without_comment)
    assert variant_count(ast, "Level") == 3

    assert {:ok, ast_pc} = parse_preserving_comments(@variants_without_comment)
    assert variant_count(ast_pc, "Level") == 3

    # The regression: adding the trailing comment must change nothing.
    assert {:ok, ast_c} = parse_preserving_comments(@variants_with_comment)
    assert variant_count(ast_c, "Level") == 3
  end

  test "a trailing `#` comment after a variant does not break the variant list" do
    # This is the exact reported symptom: `Unexpected token " | "` on every
    # variant following the commented one.
    assert {:ok, _ast} = parse_preserving_comments(@variants_with_comment)
  end

  test "a `#` comment on its own line between variants parses" do
    src = """
    mod X
      type Level =
        | Done
        # a full-line comment between variants
        | L2(Level)
        | L4(Level)
    """

    assert {:ok, ast} = parse_preserving_comments(src)
    assert variant_count(ast, "Level") == 3
  end

  test "a `##` doc comment between variants parses (always-tokenised path)" do
    # Doc comments are emitted regardless of `preserve_comments`, so this also
    # exercises the default path.
    src = """
    mod X
      type Level =
        | Done
        ## explain L2
        | L2(Level)
    """

    assert {:ok, ast} = parse_default(src)
    assert variant_count(ast, "Level") == 2
  end

  test "a comment after the LAST variant does not swallow the next declaration" do
    src = """
    mod X
      type Level =
        | Done
        | L2(Level)   # last
      fn id(x: Level) -> Level = x
    """

    assert {:ok, ast} = parse_preserving_comments(src)
    assert variant_count(ast, "Level") == 2
    assert {_tag, _meta, _ch} = find_named(ast, "id")
  end

  test "a comment trailing the FIRST variant still yields a multi-variant type" do
    # Guards the first-variant path: if the comment hid the following `|`, the
    # declaration would silently degrade to a single-constructor ADT.
    src = """
    mod X
      type Level =
        | Done   # first
        | L2(Level)
    """

    assert {:ok, ast} = parse_preserving_comments(src)
    assert variant_count(ast, "Level") == 2
  end

  test "a comment between the leading `|` and the first variant parses" do
    src = """
    mod X
      type Level =
        | # note
        Done
        | L2(Level)
    """

    assert {:ok, ast} = parse_preserving_comments(src)
    assert variant_count(ast, "Level") == 2
  end

  test "the formatter round-trips a commented sum type without falling back" do
    # `Formatter.format_algebra/1` silently returns the input unchanged when the
    # reparse fails, which is how this bug stayed hidden. Assert the formatted
    # output is a real reprint (still parses, same variant count).
    src = """
    mod X
      type Level =
        | Done   # terminal
        | L2(Level)
        | L4(Level)
    """

    assert {:ok, formatted} = Cure.Compiler.Formatter.format_algebra(src)
    assert {:ok, ast} = parse_preserving_comments(formatted)
    assert variant_count(ast, "Level") == 3
  end
end
