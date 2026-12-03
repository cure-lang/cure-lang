defmodule Cure.Compiler.Parser.Literals do
  @moduledoc """
  Literal, regex-literal macro, and token source-info builders extracted from
  `Cure.Compiler.Parser`.
  """

  alias Cure.Compiler.Token
  alias Cure.Diagnostic.Span
  alias Cure.MetaAST.SourceInfo

  @doc "Construct a literal MetaAST node preserving exact numeric lexemes and source info."
  @spec literal(atom(), Token.t()) :: tuple()
  def literal(subtype, token) do
    meta =
      [subtype: subtype, line: token.line, col: token.col]
      |> then(fn meta ->
        cond do
          subtype == :float and is_binary(token.lexeme) ->
            Keyword.put(meta, :exact_decimal, token.lexeme)

          subtype == :integer and is_binary(token.lexeme) ->
            Keyword.put(meta, :exact_integer, token.lexeme)

          true ->
            meta
        end
      end)

    {:literal, put_token_source_info(meta, token), token.value}
  end

  @doc "Lower a regex literal token to `Std.Regex.literal(pattern, flags)`."
  @spec regex_literal_macro(Token.t()) :: tuple()
  def regex_literal_macro(%Token{value: {body, flags}, line: line, col: col} = token) do
    pattern_token = regex_literal_child_token(token, :string, body, "/")
    flags_token = regex_literal_child_token(token, :string, flags, "/" <> body <> "/")

    {
      :function_call,
      [name: "Std.Regex.literal", line: line, col: col],
      [
        literal(:string, pattern_token),
        literal(:string, flags_token)
      ]
    }
  end

  @doc "Dispatch a token-class literal macro (such as regex) when registered, else fall back."
  @spec maybe_token_literal_macro(map(), Token.t(), function()) :: {tuple(), map()}
  def maybe_token_literal_macro(state, %Token{type: type, value: {body, flags}} = token, put_ctx_fn) do
    case Map.get(state.literal_macros, {:token, type}, []) do
      [rule | _] ->
        pattern = literal(:string, regex_literal_child_token(token, :string, body, "/"))
        options = literal(:string, regex_literal_child_token(token, :string, flags, "/" <> body <> "/"))
        input = {:macro_input, [keyword: Atom.to_string(type)], [pattern, options]}

        meta =
          [
            keyword: Atom.to_string(type),
            syntax_fields: ["pattern", "flags"],
            syntax_field_types: %{},
            file: state.file,
            line: token.line,
            col: token.col
          ]
          |> put_ctx_fn.(state.expansion_context)
          |> then(fn meta ->
            case Map.get(rule, :source_path) do
              nil -> meta
              home -> Keyword.put(meta, :home_source, home)
            end
          end)

        {{:computed_use, meta, [rule.elab, input]}, state}

      [] ->
        {regex_literal_macro(token), state}
    end
  end

  @doc "Construct a local variable MetaAST node."
  @spec variable(Token.t()) :: tuple()
  def variable(token) do
    meta = [scope: :local, line: token.line, col: token.col]
    {:variable, put_token_source_info(meta, token, :name), to_string(token.value)}
  end

  @doc "Construct a type variable MetaAST node."
  @spec type_variable(Token.t()) :: tuple()
  def type_variable(token) do
    meta = [scope: :local, line: token.line, col: token.col]
    {:variable, put_token_source_info(meta, token, :name), to_string(token.value)}
  end

  @doc "Attach token span metadata as a `%SourceInfo{}` entry."
  @spec put_token_source_info(keyword(), Token.t(), atom() | nil) :: keyword()
  def put_token_source_info(meta, token, role \\ nil)

  def put_token_source_info(meta, %Token{span: %Span{} = span}, role) do
    info = %SourceInfo{whole: span}
    info = if role == :name, do: %{info | name: span}, else: info
    Keyword.put(meta, :source_info, info)
  end

  def put_token_source_info(meta, _token, _role), do: meta

  @doc "Construct a recovery error literal node."
  @spec error_node(Token.t()) :: tuple()
  def error_node(token) do
    {:literal, [subtype: :null, line: token.line, col: token.col, error: true], nil}
  end

  defp regex_literal_child_token(%Token{span: %Span{} = span} = token, type, value, prefix) do
    {start_line, start_column} = advance_source_coordinates(span.start_line, span.start_column, prefix)
    {end_line, end_column} = advance_source_coordinates(start_line, start_column, value)

    child_span = %Span{
      span
      | start_byte: span.start_byte + byte_size(prefix),
        end_byte: span.start_byte + byte_size(prefix) + byte_size(value),
        start_line: start_line,
        start_column: start_column,
        end_line: end_line,
        end_column: end_column
    }

    %Token{token | type: type, value: value, lexeme: value, span: child_span, line: start_line, col: start_column}
  end

  defp regex_literal_child_token(%Token{} = token, type, value, _prefix),
    do: %Token{token | type: type, value: value, lexeme: value}

  defp advance_source_coordinates(line, column, text) do
    case String.split(text, "\n") do
      [single] -> {line, column + String.length(single)}
      lines -> {line + length(lines) - 1, String.length(List.last(lines)) + 1}
    end
  end
end
