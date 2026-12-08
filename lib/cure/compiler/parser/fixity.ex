defmodule Cure.Compiler.Parser.Fixity do
  @moduledoc """
  Fixity and `precedencegroup` declaration parsers extracted from
  `Cure.Compiler.Parser`.
  """

  alias Cure.Compiler.Parser.Range
  alias Cure.Compiler.Token
  alias Cure.Diagnostic.Span
  alias Cure.MetaAST.{Metadata, SourceInfo}

  @doc """
  True when the lookahead tokens match `<op> : Group` (or the missing-colon
  repair spelling `<op> Group`).
  """
  @spec fixity_decl_ahead?(map()) :: boolean()
  def fixity_decl_ahead?(state) do
    op = peek_at(state, 1)
    separator_or_group = peek_at(state, 2)

    op != nil and separator_or_group != nil and
      separator_or_group.type in [:colon, :identifier] and fixity_op_token?(op)
  end

  @doc "Parse `infix|prefix|postfix <op> : Group`."
  @spec parse_fixity(map()) :: {tuple(), map()}
  def parse_fixity(state) do
    kw = peek(state)
    fixity = Cure.Compiler.AtomSafety.to_existing(to_string(kw.value), :infix)
    state = advance(state)

    op_token = peek(state)
    lexeme = fixity_lexeme(op_token)
    state = advance(state)

    {colon_token, state} = expect_fixity_colon(state, kw, op_token, fixity, lexeme)

    {group, group_token, state} =
      case peek(state) do
        %Token{type: :identifier, value: v} = token -> {Cure.Compiler.AtomSafety.intern(v), token, advance(state)}
        _ -> {nil, nil, state}
      end

    meta =
      [
        fixity: fixity,
        operator: lexeme,
        group: group,
        line: kw.line,
        col: kw.col
      ]
      |> put_fixity_source_info(kw, op_token, colon_token, group_token)

    {{:fixity, meta, []}, state}
  end

  @doc """
  Parse `precedencegroup Name` with an optional indented body of
  `associativity:` / `higher_than:` / `lower_than:` lines.
  """
  @spec parse_precedencegroup(map()) :: {tuple(), map()}
  def parse_precedencegroup(state) do
    kw = peek(state)
    state = advance(state)

    name_token = peek(state)
    name = Cure.Compiler.AtomSafety.intern(to_string(name_token.value))
    state = advance(state)
    state = skip_newlines(state)

    {fields, field_spans, source_fields, state} = parse_precedencegroup_body(state, name, name_token)
    meta = [name: name, line: kw.line, col: kw.col] ++ fields

    meta =
      Metadata.put_source_info(meta, %SourceInfo{
        whole: through_spans(kw.span, List.last(field_spans) || name_token.span) || kw.span,
        opener: kw.span,
        name: name_token.span,
        branches: field_spans,
        fields: source_fields
      })

    {{:precedencegroup, meta, []}, state}
  end

  # -- Helpers ----------------------------------------------------------------

  defp fixity_op_token?(%Token{type: type}),
    do: type not in [:colon, :newline, :indent, :dedent, :eof, :comma, :assign]

  defp fixity_op_token?(_), do: false

  defp expect_fixity_colon(state, keyword_token, operator_token, fixity, operator) do
    case expect_token(state, :colon) do
      {:ok, colon, next_state} ->
        {colon, next_state}

      {:error, next_state} ->
        [_generic | rest] = next_state.errors
        observed = peek(next_state)

        error =
          {:declaration_separator_missing,
           %{
             kind: :fixity_colon_missing,
             family: fixity,
             declaration: operator,
             expected: :colon,
             observed: observed.value || observed.type,
             token_type: observed.type,
             span: zero_width_start(observed.span),
             observed_span: observed.span,
             opener_span: keyword_token.span,
             previous_span: operator_token.span,
             line: observed.line,
             column: observed.col
           }}

        {nil, %{next_state | errors: [error | rest]}}
    end
  end

  defp put_fixity_source_info(meta, %Token{} = first, %Token{} = operator, colon, group) do
    Metadata.put_source_info(meta, %SourceInfo{
      whole: through_spans(first.span, (group && group.span) || operator.span) || first.span,
      opener: first.span,
      operator: operator.span,
      name: group && group.span,
      fields: maybe_put_source_field(%{}, :separator, colon)
    })
  end

  defp fixity_lexeme(%Token{value: v}) when is_binary(v), do: v
  defp fixity_lexeme(%Token{value: v}), do: to_string(v)

  defp parse_precedencegroup_body(state, group, group_token) do
    case peek(state) do
      %Token{type: :indent} -> collect_precedencegroup_fields(advance(state), [], [], %{}, group, group_token)
      _ -> {[], [], %{}, state}
    end
  end

  defp collect_precedencegroup_fields(state, acc, span_acc, source_fields, group, group_token) do
    state = skip_newlines(state)

    case peek(state) do
      %Token{type: :dedent} ->
        {Enum.reverse(acc), Enum.reverse(span_acc), source_fields, advance(state)}

      %Token{type: :eof} ->
        {Enum.reverse(acc), Enum.reverse(span_acc), source_fields, state}

      %Token{type: :identifier, value: field} ->
        field_token = peek(state)
        {state, colon_token} = expect_precedencegroup_field_colon(advance(state), field_token, group, group_token)
        {value, value_span, state} = parse_precedencegroup_value(field, state)

        field_span =
          through_spans(field_token.span, value_span || (colon_token && colon_token.span) || field_token.span)

        {acc, span_acc, source_fields} =
          case precedencegroup_field_key(field) do
            nil ->
              {acc, [field_span | span_acc], source_fields}

            key ->
              fields =
                source_fields
                |> Map.put({key, :whole}, field_span)
                |> Map.put({key, :name}, field_token.span)
                |> maybe_put_source_field({key, :separator}, colon_token)
                |> maybe_put_source_field({key, :value}, value_span)

              {[{key, value} | acc], [field_span | span_acc], fields}
          end

        collect_precedencegroup_fields(state, acc, span_acc, source_fields, group, group_token)

      _ ->
        {Enum.reverse(acc), Enum.reverse(span_acc), source_fields, skip_to_dedent(state)}
    end
  end

  defp expect_precedencegroup_field_colon(state, field_token, group, group_token) do
    case expect_token(state, :colon) do
      {:ok, colon, next_state} ->
        {next_state, colon}

      {:error, next_state} ->
        [_generic | rest] = next_state.errors
        observed = peek(next_state)

        error =
          {:declaration_separator_missing,
           %{
             kind: :precedencegroup_field_colon_missing,
             family: group,
             declaration: to_string(field_token.value),
             expected: :colon,
             observed: observed.value || observed.type,
             token_type: observed.type,
             span: zero_width_start(observed.span),
             observed_span: observed.span,
             opener_span: group_token.span,
             previous_span: field_token.span,
             line: observed.line,
             column: observed.col
           }}

        {%{next_state | errors: [error | rest]}, nil}
    end
  end

  defp precedencegroup_field_key("associativity"), do: :assoc
  defp precedencegroup_field_key("higher_than"), do: :higher_than
  defp precedencegroup_field_key("lower_than"), do: :lower_than
  defp precedencegroup_field_key(_), do: nil

  defp parse_precedencegroup_value("associativity", state) do
    case peek(state) do
      %Token{type: :identifier, value: v} = token ->
        {Cure.Compiler.AtomSafety.to_existing_or_string(v), token.span, advance(state)}

      _ ->
        {nil, nil, state}
    end
  end

  defp parse_precedencegroup_value(_field, state), do: collect_group_names(state, [], nil, nil)

  defp collect_group_names(state, acc, first_span, last_span) do
    case peek(state) do
      %Token{type: :identifier, value: v} = token ->
        collect_group_names(
          advance(state),
          [Cure.Compiler.AtomSafety.intern(v) | acc],
          first_span || token.span,
          token.span
        )

      %Token{type: t} = token when t in [:comma, :lbracket, :rbracket] ->
        collect_group_names(advance(state), acc, first_span || token.span, token.span)

      _ ->
        {Enum.reverse(acc), through_spans(first_span, last_span) || first_span || last_span, state}
    end
  end

  defp skip_to_dedent(state) do
    case peek(state) do
      %Token{type: :dedent} -> advance(state)
      %Token{type: :eof} -> state
      _ -> skip_to_dedent(advance(state))
    end
  end

  # -- Minimal token-cursor and span helpers ----------------------------------

  defp peek(%{count: count, pos: pos}) when pos >= count, do: Token.new(:eof, nil, 1, 1)
  defp peek(%{tokens: tokens, pos: pos}), do: elem(tokens, pos)

  defp peek_at(%{count: count, pos: pos, tokens: tokens}, offset) do
    idx = pos + offset
    if idx >= 0 and idx < count, do: elem(tokens, idx), else: nil
  end

  defp advance(state), do: %{state | pos: state.pos + 1}

  defp skip_newlines(state) do
    case peek(state) do
      %Token{type: :newline} -> skip_newlines(advance(state))
      _ -> state
    end
  end

  defp expect_token(state, expected_type) do
    token = peek(state)

    if token.type == expected_type do
      {:ok, token, advance(state)}
    else
      error = {:expected_token, expected_type, token.type, token.value, token.line, token.col, token.span}
      {:error, %{state | errors: [error | state.errors]}}
    end
  end

  defp through_spans(%Span{} = first, %Span{} = last) do
    case Range.through(first, last) do
      {:ok, whole} -> whole
      _ -> nil
    end
  end

  defp through_spans(_, _), do: nil

  defp zero_width_start(%Span{} = span),
    do: %{span | end_byte: span.start_byte, end_line: span.start_line, end_column: span.start_column}

  defp zero_width_start(nil), do: nil

  defp maybe_put_source_field(fields, _role, nil), do: fields
  defp maybe_put_source_field(fields, role, %Token{span: span}), do: Map.put(fields, role, span)
  defp maybe_put_source_field(fields, role, %Span{} = span), do: Map.put(fields, role, span)
end
