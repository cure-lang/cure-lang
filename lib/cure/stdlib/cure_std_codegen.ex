defmodule :cure_std_codegen do
  @moduledoc """
  Runtime bridge for `Std.CodeGen` (and future `Std.ASTGen`).

  Lowers Cure runtime `Std.Syntax.Syntax` values into Cure MetaAST, normalizes
  codegen-level attributes (doc comments, leading/trailing comments, blank-line
  hints, `@extern` specs, stacked decorators, function clauses, and parameter
  shapes) into the canonical forms expected by `Cure.Compiler.Printer`, and
  exposes rendering, formatting, parse-verification, and snippet-parsing
  entry points to Cure code via `@extern(:cure_std_codegen, ...)`.

  ## Runtime Representations

  - Cure `String` values arrive and return as `{:String, codepoints}`.
  - Cure `Result(T, CodeGenError)` returns `{:ok, value}` or `{:error, error}`
    where `error` is `{:LowerError, msg}`, `{:PrintError, msg}`, or
    `{:ParseError, msg}`.
  """

  alias Cure.Compiler.{Formatter, Lexer, MacroSyntax, Parser, Printer}

  # -- Public FFI Entry Points ------------------------------------------------

  @doc """
  Render a Cure runtime `Std.Syntax.Syntax` tree into a Cure source `String`
  with the given indentation width (number of spaces, clamped to 1..8).
  """
  @spec render(term(), integer()) :: {:ok, {:String, [non_neg_integer()]}} | {:error, tuple()}
  def render(syntax, indent_spaces) when is_integer(indent_spaces) do
    spaces = indent_spaces |> max(1) |> min(8)
    indent = String.duplicate(" ", spaces)

    with {:ok, ast} <- lower_for_print(syntax),
         {:ok, source} <- safe_print(ast, indent: indent) do
      {:ok, to_cure_string(source)}
    end
  end

  @doc """
  Render a Cure runtime `Std.Syntax.Syntax` tree and format the emitted source.

  When `use_algebra` is `true`, delegates to `Cure.Compiler.Formatter.format_algebra/1`;
  otherwise uses the safe text formatter `Cure.Compiler.Formatter.format/1`.
  """
  @spec render_formatted(term(), boolean()) :: {:ok, {:String, [non_neg_integer()]}} | {:error, tuple()}
  def render_formatted(syntax, use_algebra) when is_boolean(use_algebra) do
    with {:ok, ast} <- lower_for_print(syntax),
         {:ok, source} <- safe_print(ast, []),
         {:ok, formatted} <- format_source(source, use_algebra) do
      {:ok, to_cure_string(formatted)}
    end
  end

  @doc """
  Render a Cure runtime `Std.Syntax.Syntax` tree, optionally format it, and
  verify that the emitted Cure source lexes and parses cleanly.
  """
  @spec render_verified(term(), boolean()) :: {:ok, {:String, [non_neg_integer()]}} | {:error, tuple()}
  def render_verified(syntax, format?) when is_boolean(format?) do
    with {:ok, ast} <- lower_for_print(syntax),
         {:ok, raw_source} <- safe_print(ast, []),
         {:ok, source} <- maybe_format(raw_source, format?),
         :ok <- verify_parses(source) do
      {:ok, to_cure_string(source)}
    end
  end

  @doc """
  Parse a Cure source `String` (module, declaration list, or expression) into a
  Cure runtime `Std.Syntax.Syntax` value.
  """
  @spec parse_source({:String, [non_neg_integer()]}) :: {:ok, term()} | {:error, tuple()}
  def parse_source(cure_str) do
    with {:ok, source} <- from_cure_string(cure_str),
         {:ok, tokens} <- lex_source(source),
         {:ok, ast} <- parse_tokens(tokens) do
      {:ok, ast |> MacroSyntax.to_syntax() |> MacroSyntax.to_runtime()}
    end
  end

  @doc """
  Parse a single Cure expression `String` into a Cure runtime `Std.Syntax.Syntax` value.
  """
  @spec parse_expr({:String, [non_neg_integer()]}) :: {:ok, term()} | {:error, tuple()}
  def parse_expr(cure_str) do
    with {:ok, source} <- from_cure_string(cure_str),
         {:ok, tokens} <- lex_source(source),
         {:ok, ast} <- parse_tokens(tokens) do
      expr_ast =
        case ast do
          {:block, _meta, [single]} -> single
          other -> other
        end

      {:ok, expr_ast |> MacroSyntax.to_syntax() |> MacroSyntax.to_runtime()}
    end
  end

  @doc """
  Return `true` when `cure_str` is a Cure reserved keyword.
  """
  @spec is_reserved_word({:String, [non_neg_integer()]}) :: boolean()
  def is_reserved_word(cure_str) do
    case from_cure_string(cure_str) do
      {:ok, word} -> Lexer.reserved_word?(word)
      _ -> false
    end
  end

  # -- AST Lowering & Normalization (Shared by Std.CodeGen & future Std.ASTGen) --

  @doc """
  Lower a Cure runtime `Std.Syntax.Syntax` value into a `Printer`-ready MetaAST.

  Performs:
  1. `MacroSyntax.from_runtime/1` -> `from_syntax/1` -> `lower_internal_tree/1`
  2. Recursive normalization of codegen attributes (`:doc`, `:leading_comments`,
     `:trailing_comment`, `:leading_blank`, `:extern_*`, `:decorators`,
     `:param` node-to-leaf shape, `:fn_clause` maps, and `:trait` `:for` types).
  """
  @spec lower_for_print(term()) :: {:ok, term()} | {:error, tuple()}
  def lower_for_print(runtime_syntax) do
    case MacroSyntax.from_runtime(runtime_syntax) do
      {:error, reason} ->
        {:error, {:LowerError, to_cure_string("invalid syntax value: #{inspect(reason)}")}}

      repr ->
        try do
          ast =
            repr
            |> MacroSyntax.from_syntax()
            |> MacroSyntax.lower_internal_tree()
            |> normalize_ast()

          {:ok, ast}
        rescue
          e ->
            {:error, {:LowerError, to_cure_string(Exception.message(e))}}
        end
    end
  end

  # -- MetaAST Normalization --------------------------------------------------

  defp normalize_ast(list) when is_list(list), do: Enum.map(list, &normalize_ast/1)

  # Normalize `Std.Syntax.parameter/2` (`Node(:param, [name: n, type: t], [])`)
  # into the leaf shape `{:param, [type: t], n}` expected by `Printer`.
  defp normalize_ast({:param, meta, []}) when is_list(meta) do
    {name, rest_meta} = Keyword.pop(meta, :name)
    norm_meta = normalize_meta(rest_meta)

    if is_binary(name) do
      {:param, norm_meta, name}
    else
      {:param, norm_meta, []}
    end
  end

  defp normalize_ast({:container, meta, body}) when is_list(meta) and is_list(body) do
    norm_meta =
      meta
      |> normalize_meta()
      |> normalize_trait_for()

    {:container, norm_meta, Enum.map(body, &normalize_ast/1)}
  end

  defp normalize_ast({:function_def, meta, body}) when is_list(meta) and is_list(body) do
    norm_meta =
      meta
      |> normalize_meta()
      |> normalize_extern()
      |> normalize_clauses()

    {:function_def, norm_meta, Enum.map(body, &normalize_ast/1)}
  end

  defp normalize_ast({op_tag, meta, children})
       when op_tag in [:binary_op, :unary_op] and is_list(meta) and is_list(children) do
    norm_meta =
      meta
      |> normalize_meta()
      |> normalize_operator()

    {op_tag, norm_meta, Enum.map(children, &normalize_ast/1)}
  end

  defp normalize_ast({tag, meta, children}) when is_atom(tag) and is_list(meta) and is_list(children) do
    {tag, normalize_meta(meta), Enum.map(children, &normalize_ast/1)}
  end

  defp normalize_ast({tag, meta, value}) when is_atom(tag) and is_list(meta) do
    {tag, normalize_meta(meta), normalize_ast(value)}
  end

  defp normalize_ast(other), do: other

  defp normalize_meta(meta) when is_list(meta) do
    # First recursively normalize nested AST values inside metadata (e.g. `:params`,
    # `:return_type`, `:type`, `:pattern`, `:guard`, `:decorator`, `:decorators`).
    meta =
      Enum.map(meta, fn
        {k, v} -> {k, normalize_meta_value(v)}
        other -> other
      end)

    meta
    |> apply_leading_blank()
    |> apply_leading_comments()
    |> apply_doc_attr()
    |> apply_trailing_comment()
    |> apply_decorators_list()
  end

  defp normalize_meta_value(v) when is_list(v), do: Enum.map(v, &normalize_meta_value/1)
  defp normalize_meta_value({tag, m, ch}) when is_atom(tag) and is_list(m), do: normalize_ast({tag, m, ch})
  defp normalize_meta_value(other), do: other

  defp apply_leading_blank(meta) do
    case Keyword.pop(meta, :leading_blank) do
      {true, rest} ->
        prepend_trivia(rest, :leading, [{:blank, 1, 0}])

      {_, rest} ->
        rest
    end
  end

  defp apply_leading_comments(meta) do
    case Keyword.pop(meta, :leading_comments) do
      {comments, rest} when is_list(comments) and comments != [] ->
        items =
          comments
          |> Enum.filter(&is_binary/1)
          |> Enum.map(&{:comment, &1, 0, 0})

        append_trivia(rest, :leading, items)

      {_, rest} ->
        rest
    end
  end

  defp apply_doc_attr(meta) do
    case Keyword.pop(meta, :doc) do
      {text, rest} when is_binary(text) ->
        append_trivia(rest, :leading, [{:doc_comment, text, 0, 0}])

      {_, rest} ->
        rest
    end
  end

  defp apply_trailing_comment(meta) do
    case Keyword.pop(meta, :trailing_comment) do
      {text, rest} when is_binary(text) ->
        append_trivia(rest, :trailing, [{:comment, text, 0, 0}])

      {_, rest} ->
        rest
    end
  end

  defp apply_decorators_list(meta) do
    case Keyword.pop(meta, :decorators) do
      {decs, rest} when is_list(decs) and decs != [] ->
        existing =
          case Keyword.get(rest, :decorator) do
            nil -> []
            list when is_list(list) -> list
            single -> [single]
          end

        Keyword.put(rest, :decorator, existing ++ decs)

      {_, rest} ->
        rest
    end
  end

  defp normalize_extern(meta) do
    {mod_name, meta} = Keyword.pop(meta, :extern_mod)
    {fun_name, meta} = Keyword.pop(meta, :extern_fun)
    {arity, meta} = Keyword.pop(meta, :extern_arity)

    if is_atom(mod_name) and mod_name != nil and is_atom(fun_name) and fun_name != nil and is_integer(arity) do
      Keyword.put(meta, :extern, {mod_name, fun_name, arity})
    else
      meta
    end
  end

  defp normalize_clauses(meta) do
    case Keyword.get(meta, :clauses) do
      clauses when is_list(clauses) and clauses != [] ->
        converted =
          Enum.map(clauses, fn
            {:fn_clause, cmeta, cbody} when is_list(cmeta) and is_list(cbody) ->
              %{
                params: Keyword.get(cmeta, :params, []),
                guard: Keyword.get(cmeta, :guard),
                body: cbody
              }

            other ->
              other
          end)

        Keyword.put(meta, :clauses, converted)

      _ ->
        meta
    end
  end

  defp normalize_operator(meta) do
    case Keyword.get(meta, :operator) do
      "%" -> Keyword.put(meta, :operator, :rem)
      op when is_binary(op) -> Keyword.put(meta, :operator, String.to_atom(op))
      _ -> meta
    end
  end

  defp normalize_trait_for(meta) do
    if Keyword.get(meta, :container_type) == :trait do
      case Keyword.get(meta, :for) do
        {tag, _, _} = type_ast when is_atom(tag) ->
          Keyword.put(meta, :for, Printer.quoted_to_string(type_ast))

        _ ->
          meta
      end
    else
      meta
    end
  end

  defp prepend_trivia(meta, key, items) do
    Keyword.update(meta, key, items, &(items ++ &1))
  end

  defp append_trivia(meta, key, items) do
    Keyword.update(meta, key, items, &(&1 ++ items))
  end

  # -- Printing, Formatting, Parsing Helpers ----------------------------------

  defp safe_print(ast, opts) do
    try do
      {:ok, Printer.quoted_to_string(ast, opts)}
    rescue
      e ->
        {:error, {:PrintError, to_cure_string(Exception.message(e))}}
    end
  end

  defp format_source(source, true) do
    case Formatter.format_algebra(source) do
      {:ok, formatted} ->
        {:ok, formatted}

      {:error, {:lex_error, reason}} ->
        {:error, {:ParseError, to_cure_string("lex error: #{inspect(reason)}")}}

      {:error, {:parse_error, reason}} ->
        {:error, {:ParseError, to_cure_string("parse error: #{inspect(reason)}")}}

      {:error, reason} ->
        {:error, {:PrintError, to_cure_string("format error: #{inspect(reason)}")}}
    end
  end

  defp format_source(source, false), do: Formatter.format(source)

  defp maybe_format(source, true), do: Formatter.format(source)
  defp maybe_format(source, false), do: {:ok, source}

  defp lex_source(source) do
    case Lexer.tokenize(source, emit_events: false) do
      {:ok, tokens} -> {:ok, tokens}
      {:error, reason} -> {:error, {:ParseError, to_cure_string("lex error: #{inspect(reason)}")}}
    end
  end

  defp parse_tokens(tokens) do
    case Parser.parse(tokens, emit_events: false) do
      {:ok, ast} -> {:ok, ast}
      {:error, reason} -> {:error, {:ParseError, to_cure_string("parse error: #{inspect(reason)}")}}
    end
  end

  defp verify_parses(source) do
    with {:ok, tokens} <- lex_source(source),
         {:ok, _ast} <- parse_tokens(tokens) do
      :ok
    end
  end

  # -- Cure String Conversions ------------------------------------------------

  defp to_cure_string(bin) when is_binary(bin) do
    {:String, String.to_charlist(bin)}
  end

  defp from_cure_string({:String, chars}) when is_list(chars) do
    try do
      {:ok, List.to_string(chars)}
    rescue
      ArgumentError ->
        {:error, {:ParseError, to_cure_string("invalid Unicode codepoint list in String")}}
    end
  end

  defp from_cure_string(other) do
    {:error, {:ParseError, to_cure_string("expected Cure String, got: #{inspect(other)}")}}
  end
end
