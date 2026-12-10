defmodule Cure.Compiler.Tips do
  @moduledoc """
  Read-only AST pass that emits compiler tips (`H001`–`H021`, severity `:hint`)
  when source code uses a verbose construct for which Cure already provides
  idiomatic syntactic sugar or a `Trusted.*` / `Std.*` helper.

  Every tip rule carries its own distinct diagnostic code (`H001` through
  `H021`) registered in `Cure.Diagnostic.Registry`, and follows the format:

      You have ‹this›, which can be rewritten as ‹that›.

  This pass lives entirely outside the trusted computing base (TCB) and never
  alters elaboration or code generation.
  """

  alias Cure.Compiler.{Lexer, Parser, Printer}
  alias Cure.Diagnostic
  alias Cure.Diagnostic.{Doc, Label, Span, Suggestion}
  alias Cure.MetaAST.Metadata

  @type tip_rule ::
          :nested_match_to_bind_pipe
          | :nested_calls_to_pipe
          | :bool_match_to_pickup
          | :bool_pickup_to_logical_op
          | :nested_pickup_to_flat
          | :pickup_to_match
          | :tuple_unpack_to_projection
          | :option_match_to_helper
          | :match_arm_pickup_to_guard
          | :body_match_to_multi_clause
          | :single_ctor_type_to_record
          | :zero_minus_to_negation
          | :nested_cons_to_multi_head
          | :raw_file_extern_to_trusted
          | :stdlib_idiom
          | :list_pipeline_to_comprehension
          | :nested_lambda_to_multi_param
          | :eta_wrapper_to_bare_fn
          | :consecutive_uses_to_group
          | :multiline_doc_to_fenced
          | :unit_let_to_bare_stmt

  @rule_codes %{
    nested_match_to_bind_pipe: "H001",
    nested_calls_to_pipe: "H002",
    bool_match_to_pickup: "H003",
    bool_pickup_to_logical_op: "H004",
    nested_pickup_to_flat: "H005",
    pickup_to_match: "H006",
    tuple_unpack_to_projection: "H007",
    option_match_to_helper: "H008",
    match_arm_pickup_to_guard: "H009",
    body_match_to_multi_clause: "H010",
    single_ctor_type_to_record: "H011",
    zero_minus_to_negation: "H012",
    nested_cons_to_multi_head: "H013",
    raw_file_extern_to_trusted: "H014",
    stdlib_idiom: "H015",
    list_pipeline_to_comprehension: "H016",
    nested_lambda_to_multi_param: "H017",
    eta_wrapper_to_bare_fn: "H018",
    consecutive_uses_to_group: "H019",
    multiline_doc_to_fenced: "H020",
    unit_let_to_bare_stmt: "H021"
  }

  @doc "Return the distinct `H0xx` diagnostic code for a compiler tip rule."
  @spec code_for_rule(tip_rule()) :: String.t()
  def code_for_rule(rule), do: Map.fetch!(@rule_codes, rule)

  @doc "Return the full mapping of compiler tip rules to their `H0xx` codes."
  @spec rule_codes() :: %{tip_rule() => String.t()}
  def rule_codes, do: @rule_codes

  @polymorphic_stdlib_fns MapSet.new([
                            "action_to_beam",
                            "concat",
                            "constant",
                            "count",
                            "cycle",
                            "decode_as",
                            "entries",
                            "error",
                            "extract",
                            "first",
                            "first_two",
                            "flatten",
                            "forget",
                            "frequencies",
                            "from_list",
                            "fst",
                            "head",
                            "init",
                            "is_alive",
                            "is_empty",
                            "is_error",
                            "is_no",
                            "is_none",
                            "is_ok",
                            "is_some",
                            "is_yes",
                            "keep",
                            "keys",
                            "last",
                            "lazy",
                            "length",
                            "link",
                            "lww_empty",
                            "lww_value",
                            "mv_values",
                            "ok",
                            "option_present",
                            "or_value",
                            "plus_zero_right",
                            "product",
                            "raw_arg",
                            "raw_args",
                            "remainder",
                            "repeat",
                            "reverse",
                            "second",
                            "show_line",
                            "singleton",
                            "size",
                            "snd",
                            "step",
                            "sum",
                            "swap",
                            "sym",
                            "tail",
                            "third",
                            "to_json",
                            "to_list",
                            "uncons",
                            "unlink",
                            "unpack_pair",
                            "values",
                            "with_index"
                          ])

  @doc "Parse `source` and collect all compiler tips as `Cure.Diagnostic` hints."
  @spec analyze_source(String.t(), keyword()) :: [Diagnostic.t()]
  def analyze_source(source, opts \\ []) when is_binary(source) do
    file = Keyword.get(opts, :file, "nofile")

    with {:ok, tokens} <- Lexer.tokenize(source, file: file, emit_events: false),
         {:ok, ast} <- Parser.parse(tokens, file: file, emit_events: false) do
      doc_tokens =
        Enum.filter(tokens, fn
          %Cure.Compiler.Token{type: :doc_comment, lexeme: lexeme} -> lexeme != "###"
          _ -> false
        end)

      analyze(ast, opts |> Keyword.put_new(:file, file) |> Keyword.put(:doc_tokens, doc_tokens))
    else
      _ -> []
    end
  end

  @doc "Walk a parsed Cure AST and return `Cure.Diagnostic` hints."
  @spec analyze(tuple(), keyword()) :: [Diagnostic.t()]
  def analyze(ast, opts \\ []) do
    file = Keyword.get(opts, :file, "nofile")
    disabled = opts |> Keyword.get(:disabled, []) |> MapSet.new()
    doc_tokens = Keyword.get(opts, :doc_tokens, [])

    ctx = %{
      file: file,
      module: module_name(ast),
      disabled: disabled,
      local_fns: %{},
      doc_tokens: doc_tokens
    }

    ast
    |> walk(ctx, [])
    |> Enum.reverse()
    |> Enum.uniq_by(fn %Diagnostic{primary: p, payload: payload} ->
      {p && p.span.start_byte, p && p.span.end_byte, Map.get(payload, :rule)}
    end)
  end

  @doc "Diagnostic converter registered for compiler tip codes `H001`–`H021`."
  @spec from_error({:compiler_tip, map()}, keyword()) :: Diagnostic.t()
  def from_error({:compiler_tip, info}, opts \\ []) when is_map(info) do
    rule = Map.fetch!(info, :rule)
    code = code_for_rule(rule)
    have = Map.fetch!(info, :have)
    rewrite = Map.fetch!(info, :rewrite)
    span = Map.get(info, :span) || fallback_span(Keyword.get(opts, :file, "nofile"))
    message = "You have #{have}, which can be rewritten as #{rewrite}."

    Diagnostic.new(
      code: code,
      key: rule,
      severity: :hint,
      title: "Compiler Tip (#{rule})",
      body: Doc.paragraph(message),
      primary: %Label{span: span, message: "can be rewritten as #{rewrite}", style: :primary},
      suggestions: [
        %Suggestion{
          message: "Rewrite as #{rewrite}",
          applicability: :manual,
          edits: []
        }
      ],
      payload: %{rule: rule, have: have, rewrite: rewrite}
    )
  end

  # -- AST Walker --------------------------------------------------------------

  defp walk({:container, meta, children} = node, ctx, acc) when is_list(meta) and is_list(children) do
    ctx = merge_allow_decorators(ctx, meta)

    ctx =
      if Keyword.get(meta, :container_type) == :module do
        %{
          ctx
          | module: Keyword.get(meta, :name, ctx.module),
            local_fns: collect_local_fns(children)
        }
      else
        ctx
      end

    acc = check_doc_comment(node, ctx, acc)
    acc = check_container(node, ctx, acc)
    acc = check_consecutive_uses(children, ctx, acc)
    Enum.reduce(children, acc, &walk(&1, ctx, &2))
  end

  defp walk({:function_def, meta, body} = node, ctx, acc) when is_list(meta) and is_list(body) do
    ctx = merge_allow_decorators(ctx, meta)
    acc = check_doc_comment(node, ctx, acc)
    acc = check_function_def(node, ctx, acc)
    Enum.reduce(body, acc, &walk(&1, ctx, &2))
  end

  defp walk({:pattern_match, _meta, [scrut | arms]} = node, ctx, acc) do
    acc = check_pattern_match(node, ctx, acc)
    acc = walk(scrut, ctx, acc)

    Enum.reduce(arms, acc, fn
      {:match_arm, arm_meta, arm_body} = arm, a when is_list(arm_meta) ->
        a = walk_pattern(Keyword.get(arm_meta, :pattern), ctx, a)
        a = if guard = Keyword.get(arm_meta, :guard), do: walk(guard, ctx, a), else: a

        case check_match_arm(arm, ctx, a) do
          {:matched, a, sub_nodes} -> Enum.reduce(sub_nodes, a, &walk(&1, ctx, &2))
          {:none, a} -> Enum.reduce(arm_body, a, &walk(&1, ctx, &2))
        end

      other, a ->
        walk(other, ctx, a)
    end)
  end

  defp walk({:pickup, _meta, clauses} = node, ctx, acc) when is_list(clauses) do
    case check_pickup(node, ctx, acc) do
      {:matched, acc, sub_nodes} -> Enum.reduce(sub_nodes, acc, &walk(&1, ctx, &2))
      {:none, acc} -> Enum.reduce(clauses, acc, &walk(&1, ctx, &2))
    end
  end

  defp walk({:block, _meta, exprs} = node, ctx, acc) when is_list(exprs) do
    acc = check_block(node, ctx, acc)
    Enum.reduce(exprs, acc, &walk(&1, ctx, &2))
  end

  defp walk({:binary_op, _meta, [left, right]} = node, ctx, acc) do
    acc = check_binary_op(node, ctx, acc)
    acc = walk(left, ctx, acc)
    walk(right, ctx, acc)
  end

  defp walk({:function_call, _meta, args} = node, ctx, acc) when is_list(args) do
    {matched_pipe?, acc} = check_function_call(node, ctx, acc)
    # If we already flagged a deep call chain at this root, walk only the
    # innermost leaf arguments rather than emitting duplicate tips for every
    # intermediate nesting level.
    if matched_pipe? do
      acc
    else
      Enum.reduce(args, acc, &walk(&1, ctx, &2))
    end
  end

  defp walk({:list, _meta, elems} = node, ctx, acc) when is_list(elems) do
    case check_nested_cons(node, ctx, acc) do
      {:matched, acc, sub_nodes} -> Enum.reduce(sub_nodes, acc, &walk(&1, ctx, &2))
      {:none, acc} -> Enum.reduce(elems, acc, &walk(&1, ctx, &2))
    end
  end

  defp walk({:lambda, meta, [body]} = node, ctx, acc) when is_list(meta) do
    case check_nested_lambda(node, ctx, acc) do
      {:matched, acc, inner_body} -> walk(inner_body, ctx, acc)
      {:none, acc} -> walk(body, ctx, acc)
    end
  end

  defp walk({:doc_comment, meta, text} = node, ctx, acc) when is_list(meta) and is_binary(text) do
    check_standalone_doc_comment(node, ctx, acc)
  end

  defp walk({_tag, meta, children} = node, ctx, acc) when is_list(meta) and is_list(children) do
    ctx = merge_allow_decorators(ctx, meta)
    acc = check_doc_comment(node, ctx, acc)
    Enum.reduce(children, acc, &walk(&1, ctx, &2))
  end

  defp walk({_tag, _meta, children}, ctx, acc) when is_list(children) do
    Enum.reduce(children, acc, &walk(&1, ctx, &2))
  end

  defp walk(list, ctx, acc) when is_list(list) do
    Enum.reduce(list, acc, &walk(&1, ctx, &2))
  end

  defp walk(_leaf, _ctx, acc), do: acc

  defp walk_pattern({:list, _meta, elems} = pat, ctx, acc) when is_list(elems) do
    case check_nested_cons(pat, ctx, acc) do
      {:matched, acc, sub_nodes} -> Enum.reduce(sub_nodes, acc, &walk_pattern(&1, ctx, &2))
      {:none, acc} -> Enum.reduce(elems, acc, &walk_pattern(&1, ctx, &2))
    end
  end

  defp walk_pattern({_tag, _meta, children}, ctx, acc) when is_list(children) do
    Enum.reduce(children, acc, &walk_pattern(&1, ctx, &2))
  end

  defp walk_pattern(_other, _ctx, acc), do: acc

  # -- Rule Checks -------------------------------------------------------------

  # H001/single_ctor_type_to_record: `type Foo = Foo(A, B, ...)` -> `rec Foo`
  defp check_container(
         {:container, meta, [{:function_def, vmeta, []}]} = node,
         ctx,
         acc
       ) do
    if Keyword.get(meta, :container_type) == :enum and
         Keyword.get(vmeta, :variant) == true and
         Keyword.get(meta, :name) == Keyword.get(vmeta, :name) and
         length(Keyword.get(vmeta, :params, [])) >= 2 do
      name = Keyword.get(meta, :name)

      emit(
        acc,
        ctx,
        :single_ctor_type_to_record,
        node,
        "a single-constructor `type #{name} = #{name}(...)`",
        "a record `rec #{name}` with `.field` access and `#{name}{r | field: val}` updates"
      )
    else
      acc
    end
  end

  defp check_container(_node, _ctx, acc), do: acc

  # multiline_doc_to_fenced (H020): 3+ `##` doc lines -> fenced `### ... ###` block
  defp check_doc_comment({_tag, meta, _children} = node, ctx, acc) when is_list(meta) do
    doc = Keyword.get(meta, :doc)
    fenced? = Keyword.get(meta, :doc_style) == :fenced

    if is_binary(doc) and not fenced? do
      maybe_emit_multiline_doc(acc, ctx, doc, fn lines -> attached_doc_span(node, lines, ctx) end)
    else
      acc
    end
  end

  defp check_standalone_doc_comment({:doc_comment, meta, text} = node, ctx, acc)
       when is_list(meta) and is_binary(text) do
    fenced? = Keyword.get(meta, :fenced, false)

    if not fenced? do
      maybe_emit_multiline_doc(acc, ctx, text, fn lines -> standalone_doc_span(node, lines, ctx) end)
    else
      acc
    end
  end

  defp maybe_emit_multiline_doc(acc, ctx, doc, span_fn) do
    lines = String.split(doc, "\n")

    if length(lines) >= 3 and doc_body_safe_for_fence?(lines) do
      emit_span(
        acc,
        ctx,
        :multiline_doc_to_fenced,
        span_fn.(lines),
        "a #{length(lines)}-line `##` doc block",
        "a fenced `### ... ###` doc block"
      )
    else
      acc
    end
  end

  defp doc_body_safe_for_fence?(lines) do
    not Enum.any?(lines, fn line ->
      line |> String.trim_leading() |> String.starts_with?("###")
    end)
  end

  defp attached_doc_span(node, lines, ctx) do
    fallback = node_span(node, ctx.file)
    node_line = fallback.start_line

    case ctx.doc_tokens do
      [_ | _] = doc_tokens when is_integer(node_line) ->
        tokens_before =
          doc_tokens
          |> Enum.filter(&(&1.line < node_line))
          |> Enum.reverse()

        case match_rev_doc_tokens(Enum.reverse(lines), tokens_before, nil) do
          %Cure.Compiler.Token{span: %Span{} = span} -> span
          %Cure.Compiler.Token{line: l, col: c} -> line_span(l, c, ctx.file)
          _ -> fallback
        end

      _ ->
        fallback
    end
  end

  defp match_rev_doc_tokens([], _tokens, first), do: first

  defp match_rev_doc_tokens(["" | rest_lines], [%Cure.Compiler.Token{value: val} | _] = tokens, first)
       when val != "" do
    match_rev_doc_tokens(rest_lines, tokens, first)
  end

  defp match_rev_doc_tokens([_line | rest_lines], [tok | rest_tokens], _first) do
    match_rev_doc_tokens(rest_lines, rest_tokens, tok)
  end

  defp match_rev_doc_tokens(_lines, [], first), do: first

  defp standalone_doc_span(node, lines, ctx) do
    case find_fwd_doc_token(lines, ctx.doc_tokens) do
      %Cure.Compiler.Token{span: %Span{} = span} -> span
      %Cure.Compiler.Token{line: l, col: c} -> line_span(l, c, ctx.file)
      _ -> node_span(node, ctx.file)
    end
  end

  defp find_fwd_doc_token(_lines, []), do: nil

  defp find_fwd_doc_token(lines, [tok | rest] = tokens) do
    if match_fwd_doc_lines?(lines, tokens) do
      tok
    else
      find_fwd_doc_token(lines, rest)
    end
  end

  defp match_fwd_doc_lines?([], _tokens), do: true

  defp match_fwd_doc_lines?(["" | rest_lines], [%Cure.Compiler.Token{value: val} | _] = tokens)
       when val != "" do
    match_fwd_doc_lines?(rest_lines, tokens)
  end

  defp match_fwd_doc_lines?([line | rest_lines], [%Cure.Compiler.Token{value: line} | rest_tokens]) do
    match_fwd_doc_lines?(rest_lines, rest_tokens)
  end

  defp match_fwd_doc_lines?(_, _), do: false

  # consecutive_uses_to_group: `use Std.Io` + `use Std.List` -> `use Std.{Io, List}`
  defp check_consecutive_uses(children, ctx, acc) when is_list(children) do
    children
    |> Enum.chunk_by(fn
      {:import, meta, _} when is_list(meta) ->
        if Keyword.get(meta, :alias) == nil and Keyword.get(meta, :items, []) == [] and
             not Keyword.get(meta, :public, false) do
          import_prefix(Keyword.get(meta, :source))
        else
          :other
        end

      _ ->
        :other
    end)
    |> Enum.reduce(acc, fn
      [{:import, first_meta, _} = first, {:import, _, _} | _] = run, a ->
        case import_prefix(Keyword.get(first_meta, :source)) do
          prefix when is_binary(prefix) ->
            tails =
              Enum.map(run, fn {:import, m, _} ->
                m |> Keyword.get(:source, "") |> String.replace_prefix(prefix <> ".", "")
              end)

            if Enum.all?(tails, &(not String.contains?(&1, "."))) do
              emit(
                a,
                ctx,
                :consecutive_uses_to_group,
                first,
                "#{length(run)} consecutive `use #{prefix}.*` imports",
                "`use #{prefix}.{#{Enum.join(tails, ", ")}}`"
              )
            else
              a
            end

          _ ->
            a
        end

      _chunk, a ->
        a
    end)
  end

  defp import_prefix(source) when is_binary(source) do
    case String.split(source, ".") do
      [_single] -> nil
      parts -> parts |> Enum.drop(-1) |> Enum.join(".")
    end
  end

  defp import_prefix(_), do: nil

  # raw_file_extern_to_trusted + body_match_to_multi_clause
  defp check_function_def({:function_def, meta, body} = node, ctx, acc) do
    acc =
      case Keyword.get(meta, :extern) do
        {:file, :read_file, 1} when ctx.module != "Trusted.File" ->
          emit(
            acc,
            ctx,
            :raw_file_extern_to_trusted,
            node,
            "raw `@extern(:file, :read_file, 1)` FFI",
            "`Trusted.File.read/1` (or `Trusted.File.read_or/2` / `Trusted.File.read_lines/1`)"
          )

        _ ->
          acc
      end

    case {Keyword.get(meta, :params, []), body} do
      {[{:param, _, param_name}], [{:pattern_match, _, [{:variable, _, scrut_name} | arms]}]}
      when param_name == scrut_name and length(arms) >= 2 ->
        fn_name = Keyword.get(meta, :name, "f")

        if not bool_match_arms?(arms) and not option_helper_arms?(arms) do
          emit(
            acc,
            ctx,
            :body_match_to_multi_clause,
            node,
            "`fn #{fn_name}(#{param_name})` whose entire body is `match #{param_name}`",
            "a multi-clause `fn #{fn_name}` using `| pattern -> body` clauses"
          )
        else
          acc
        end

      _ ->
        acc
    end
  end

  # nested_match_to_bind_pipe + bool_match_to_pickup + option_match_to_helper
  defp check_pattern_match({:pattern_match, _meta, [scrut | arms]} = node, ctx, acc) do
    cond do
      nested_monadic_match?(arms) ->
        emit(
          acc,
          ctx,
          :nested_match_to_bind_pipe,
          node,
          "nested `match` threading `Option`/`Result`",
          "a binder pipe `#{short_expr(scrut)} |x|> ...`"
        )

      bool_match_arms?(arms) ->
        emit(
          acc,
          ctx,
          :bool_match_to_pickup,
          node,
          "`match #{short_expr(scrut)}` on `true`/`false`",
          "`pickup`"
        )

      match?({:is_some, _}, option_helper_kind(scrut, arms)) ->
        {:is_some, expr} = option_helper_kind(scrut, arms)

        emit(
          acc,
          ctx,
          :option_match_to_helper,
          node,
          "`match #{expr}` returning `true`/`false` for `Some`/`None`",
          "`Std.Option.is_some(#{expr})`"
        )

      match?({:unwrap, _, _}, option_helper_kind(scrut, arms)) ->
        {:unwrap, expr, default} = option_helper_kind(scrut, arms)

        emit(
          acc,
          ctx,
          :option_match_to_helper,
          node,
          "`match #{expr}` unwrapping `Some(v)` with a fallback",
          "`Std.Option.unwrap(#{expr}, #{default})`"
        )

      true ->
        acc
    end
  end

  # match_arm_pickup_to_guard: `pat -> pickup cond -> a; else -> b`
  # Skip boolean `pickup`s (`... -> true; else -> b` or `... -> b; else -> false`)
  # because `bool_pickup_to_logical_op` already suggests the cleaner `a or b` / `a and b`.
  defp check_match_arm(
         {:match_arm, arm_meta,
          [{:pickup, _, [{:pickup_clause, _, [cond_expr, then_expr]}, {:pickup_else, _, [else_expr]}]}]} =
           arm,
         ctx,
         acc
       ) do
    pattern = Keyword.get(arm_meta, :pattern)

    if is_nil(Keyword.get(arm_meta, :guard)) and
         not match?({:literal, _, _}, pattern) and
         not literal_bool?(else_expr, false) and
         not literal_bool?(then_expr, true) and
         not pickup_node?(else_expr) do
      acc =
        emit(
          acc,
          ctx,
          :match_arm_pickup_to_guard,
          arm,
          "a `pickup` inside a `match` arm",
          "a `when #{short_expr(cond_expr)}` guard on the `match` arm"
        )

      {:matched, acc, [cond_expr, then_expr, else_expr]}
    else
      {:none, acc}
    end
  end

  defp check_match_arm(_arm, _ctx, acc), do: {:none, acc}

  # H004/bool_pickup_to_logical_op: `pickup a -> b; else -> false` -> `a and b`,
  # `pickup a -> true; else -> b` -> `a or b`, `pickup a -> true; else -> false` -> `a`,
  # `pickup a -> false; else -> true` -> `not a`.
  # Collapses pure nested chains (`pickup a -> pickup b -> c; else -> false; else -> false`
  # -> `a and b and c`) into a single tip. Skips branches containing multi-statement
  # `let` blocks (which cannot sit on the RHS of `and`/`or`) and skips non-boolean
  # nested `pickup` chains so `nested_pickup_to_flat` handles them instead.
  defp check_pickup(
         {:pickup, _meta, [{:pickup_clause, _, [cond_expr, then_expr]}, {:pickup_else, _, [else_expr]}]} = node,
         ctx,
         acc
       ) do
    cond do
      literal_bool?(then_expr, true) and literal_bool?(else_expr, false) ->
        acc =
          emit(
            acc,
            ctx,
            :bool_pickup_to_logical_op,
            node,
            "`#{short_expr(node)}`",
            "`#{short_expr(cond_expr)}`"
          )

        {:matched, acc, [cond_expr]}

      literal_bool?(then_expr, false) and literal_bool?(else_expr, true) ->
        acc =
          emit(
            acc,
            ctx,
            :bool_pickup_to_logical_op,
            node,
            "`#{short_expr(node)}`",
            "`not #{short_expr(cond_expr)}`"
          )

        {:matched, acc, [cond_expr]}

      literal_bool?(else_expr, false) ->
        case flatten_and_pickup(node) do
          {:ok, terms} ->
            rewrite = Enum.map_join(terms, " and ", &short_expr/1)

            acc =
              emit(
                acc,
                ctx,
                :bool_pickup_to_logical_op,
                node,
                "`#{short_expr(node)}`",
                "`#{rewrite}`"
              )

            {:matched, acc, terms}

          :error ->
            check_nested_pickup(node, ctx, acc)
        end

      literal_bool?(then_expr, true) ->
        case flatten_or_pickup(node) do
          {:ok, terms} ->
            rewrite = Enum.map_join(terms, " or ", &short_expr/1)

            acc =
              emit(
                acc,
                ctx,
                :bool_pickup_to_logical_op,
                node,
                "`#{short_expr(node)}`",
                "`#{rewrite}`"
              )

            {:matched, acc, terms}

          :error ->
            check_nested_pickup(node, ctx, acc)
        end

      true ->
        check_nested_pickup(node, ctx, acc)
    end
  end

  defp check_pickup({:pickup, _meta, _clauses} = node, ctx, acc),
    do: check_nested_pickup(node, ctx, acc)

  # nested_pickup_to_flat: `pickup c1 -> b1; else -> pickup c2 -> b2; else -> b3`
  # -> single flat `pickup` with multiple clauses. Collapses arbitrarily deep
  # `else -> pickup` chains into one tip while still walking guards and bodies.
  defp check_nested_pickup({:pickup, _meta, clauses} = node, ctx, acc) when length(clauses) >= 2 do
    case flatten_else_pickup(clauses) do
      {:flattened, flat_clauses} ->
        preview = format_flat_pickup_preview(flat_clauses)

        acc =
          emit(
            acc,
            ctx,
            :nested_pickup_to_flat,
            node,
            "a nested `pickup` in the `else` branch",
            "a single flat `pickup` with #{length(flat_clauses)} clauses (`pickup #{preview}`)"
          )

        sub_nodes =
          Enum.flat_map(flat_clauses, fn
            {:pickup_clause, _, [guard, body]} -> [guard, body]
            {:pickup_else, _, [body]} -> [body]
            other -> [other]
          end)

        {:matched, acc, sub_nodes}

      :none ->
        check_pickup_to_match(node, ctx, acc)
    end
  end

  defp check_nested_pickup(node, ctx, acc), do: check_pickup_to_match(node, ctx, acc)

  # pickup_to_match: `pickup` whose guard clauses all test a common subject
  # (equality, comparison, or constructor-check predicates like `is_some` /
  # `is_empty`) can be written more idiomatically as `match <subject>` (with
  # pattern arms or `when` guards).
  @pickup_subject_predicates MapSet.new([
                               "is_some",
                               "is_none",
                               "is_ok",
                               "is_error",
                               "is_err",
                               "is_empty",
                               "non_empty",
                               "is_nil"
                             ])

  defp check_pickup_to_match({:pickup, _meta, clauses} = node, ctx, acc) when length(clauses) >= 2 do
    {init, [last]} = Enum.split(clauses, -1)

    if else_clause_body(last) != :none and init != [] do
      # A 2-clause `pickup` (1 guard + `else`) is Cure's idiomatic `if/else`:
      # only suggest `match` for a single guard when it is a constructor-check
      # predicate (`is_empty`, `is_some`, `matches`, ...). Multi-clause
      # `pickup`s (2+ guards + `else`) sharing a common subject always suggest
      # `match <subject>`.
      eligible? =
        case init do
          [{:pickup_clause, _, [guard, _body]}] -> constructor_predicate_guard?(guard)
          [_ | _] -> true
        end

      case if(eligible?, do: common_pickup_subject(init), else: :none) do
        {:ok, subj, needs_guards?} ->
          rewrite =
            if needs_guards? do
              "`match #{short_expr(subj)}` (with `when` guards)"
            else
              "`match #{short_expr(subj)}` with pattern arms"
            end

          acc =
            emit(
              acc,
              ctx,
              :pickup_to_match,
              node,
              "a `pickup` dispatching on `#{short_expr(subj)}`",
              rewrite
            )

          sub_nodes =
            Enum.flat_map(clauses, fn
              {:pickup_clause, _, [guard, body]} -> [guard, body]
              {:pickup_else, _, [body]} -> [body]
              other -> [other]
            end)

          {:matched, acc, sub_nodes}

        :none ->
          {:none, acc}
      end
    else
      {:none, acc}
    end
  end

  defp check_pickup_to_match(_node, _ctx, acc), do: {:none, acc}

  defp constructor_predicate_guard?({:function_call, meta, [arg]}) when is_list(meta) do
    name = base_name(Keyword.get(meta, :name, ""))
    MapSet.member?(@pickup_subject_predicates, name) and not literal_or_neg_literal?(arg)
  end

  defp constructor_predicate_guard?({:function_call, meta, [arg, _pat]}) when is_list(meta) do
    base_name(Keyword.get(meta, :name, "")) == "matches" and not literal_or_neg_literal?(arg)
  end

  defp constructor_predicate_guard?(_), do: false

  defp common_pickup_subject(guard_clauses) do
    extracted =
      Enum.map(guard_clauses, fn
        {:pickup_clause, _meta, [guard, _body]} -> pickup_guard_subjects(guard)
        _ -> {[], true}
      end)

    case extracted do
      [] ->
        :none

      [{first_cands, _} | _] ->
        key_sets =
          Enum.map(extracted, fn {cands, _} ->
            MapSet.new(cands, &short_expr/1)
          end)

        common_keys = Enum.reduce(key_sets, &MapSet.intersection/2)

        if MapSet.size(common_keys) == 0 do
          :none
        else
          # Prefer a bare variable in the intersection over a compound expression.
          matching = Enum.filter(first_cands, &MapSet.member?(common_keys, short_expr(&1)))

          subj =
            Enum.find(matching, &match?({:variable, _, _}, &1)) || hd(matching)

          needs_guards? = Enum.any?(extracted, fn {_cands, guarded?} -> guarded? end)
          {:ok, subj, needs_guards?}
        end
    end
  end

  defp pickup_guard_subjects({:binary_op, meta, [left, right]}) when is_list(meta) do
    op = Keyword.get(meta, :operator)

    cond do
      op == :== ->
        l_lit? = literal_or_neg_literal?(left)
        r_lit? = literal_or_neg_literal?(right)
        pattern_lit? = plain_literal?(left) or plain_literal?(right)

        cond do
          l_lit? and r_lit? -> {[], true}
          l_lit? -> {[right], not pattern_lit?}
          r_lit? -> {[left], not pattern_lit?}
          true -> {[left, right], true}
        end

      op in [:!=, :<, :<=, :>, :>=] ->
        cands = Enum.reject([left, right], &literal_or_neg_literal?/1)
        {cands, true}

      op in [:and, :or] ->
        {lc, _} = pickup_guard_subjects(left)
        {rc, _} = pickup_guard_subjects(right)
        rkeys = MapSet.new(rc, &short_expr/1)
        common = Enum.filter(lc, &MapSet.member?(rkeys, short_expr(&1)))
        {common, true}

      true ->
        {[], true}
    end
  end

  defp pickup_guard_subjects({:function_call, meta, [arg]}) when is_list(meta) do
    name = base_name(Keyword.get(meta, :name, ""))

    if MapSet.member?(@pickup_subject_predicates, name) and not literal_or_neg_literal?(arg) do
      {[arg], false}
    else
      {[], true}
    end
  end

  defp pickup_guard_subjects({:function_call, meta, [arg, _pat]}) when is_list(meta) do
    if base_name(Keyword.get(meta, :name, "")) == "matches" and not literal_or_neg_literal?(arg) do
      {[arg], false}
    else
      {[], true}
    end
  end

  defp pickup_guard_subjects(_other), do: {[], true}

  defp plain_literal?({:literal, _, _}), do: true
  defp plain_literal?(_), do: false

  defp literal_or_neg_literal?({:literal, _, _}), do: true

  defp literal_or_neg_literal?({:unary_op, meta, [{:literal, _, _}]}) when is_list(meta),
    do: Keyword.get(meta, :operator) == :-

  defp literal_or_neg_literal?(_), do: false

  defp flatten_else_pickup(clauses) do
    {init, [last]} = Enum.split(clauses, -1)

    case else_clause_body(last) do
      {:ok, body} ->
        case unwrap_single_pickup(body) do
          {:ok, inner_clauses} ->
            case flatten_else_pickup(inner_clauses) do
              {:flattened, flat_inner} -> {:flattened, init ++ flat_inner}
              :none -> {:flattened, init ++ inner_clauses}
            end

          :none ->
            :none
        end

      :none ->
        :none
    end
  end

  defp else_clause_body({:pickup_else, _meta, [body]}), do: {:ok, body}

  defp else_clause_body({:pickup_clause, _meta, [guard, body]}) do
    if literal_bool?(guard, true), do: {:ok, body}, else: :none
  end

  defp else_clause_body(_), do: :none

  defp unwrap_single_pickup({:pickup, _meta, clauses}) when is_list(clauses), do: {:ok, clauses}
  defp unwrap_single_pickup({:block, _meta, [{:pickup, _pmeta, clauses}]}) when is_list(clauses), do: {:ok, clauses}
  defp unwrap_single_pickup(_), do: :none

  defp pickup_node?(expr), do: unwrap_single_pickup(expr) != :none

  defp format_flat_pickup_preview(clauses) do
    formatted =
      Enum.map(clauses, fn
        {:pickup_clause, _, [guard, _body]} -> "#{short_expr(guard)} -> ..."
        {:pickup_else, _, [_body]} -> "else -> ..."
      end)

    if length(formatted) > 4 do
      head = formatted |> Enum.take(3) |> Enum.join("; ")
      "#{head}; ...; #{List.last(formatted)}"
    else
      Enum.join(formatted, "; ")
    end
  end

  defp flatten_and_pickup(
         {:pickup, _meta, [{:pickup_clause, _, [cond_expr, then_expr]}, {:pickup_else, _, [else_expr]}]}
       ) do
    if literal_bool?(else_expr, false) do
      with {:ok, rest} <- flatten_and_pickup_tail(then_expr) do
        {:ok, [cond_expr | rest]}
      end
    else
      :error
    end
  end

  defp flatten_and_pickup(_), do: :error

  defp flatten_and_pickup_tail({:pickup, _, _} = inner), do: flatten_and_pickup(inner)
  defp flatten_and_pickup_tail({:block, _, [single]}), do: flatten_and_pickup_tail(single)
  defp flatten_and_pickup_tail({:block, _, _}), do: :error
  defp flatten_and_pickup_tail(expr), do: {:ok, [expr]}

  defp flatten_or_pickup(
         {:pickup, _meta, [{:pickup_clause, _, [cond_expr, then_expr]}, {:pickup_else, _, [else_expr]}]}
       ) do
    if literal_bool?(then_expr, true) do
      with {:ok, rest} <- flatten_or_pickup_tail(else_expr) do
        {:ok, [cond_expr | rest]}
      end
    else
      :error
    end
  end

  defp flatten_or_pickup(_), do: :error

  defp flatten_or_pickup_tail({:pickup, _, _} = inner), do: flatten_or_pickup(inner)
  defp flatten_or_pickup_tail({:block, _, [single]}), do: flatten_or_pickup_tail(single)
  defp flatten_or_pickup_tail({:block, _, _}), do: :error
  defp flatten_or_pickup_tail(expr), do: {:ok, [expr]}

  # tuple_unpack_to_projection + linear let-chain -> pipe
  defp check_block({:block, meta, exprs} = node, ctx, acc) do
    acc =
      case exprs do
        [
          {:assignment, ameta, [{:tuple, _, elems}, {:variable, _, tuple_name}]},
          {:variable, _, ret_name}
        ] ->
          if Keyword.get(ameta, :let, false) do
            case single_tuple_projection_index(elems, ret_name) do
              {:ok, idx} ->
                emit(
                  acc,
                  ctx,
                  :tuple_unpack_to_projection,
                  node,
                  "`let %[...] = #{tuple_name}; #{ret_name}`",
                  "`#{tuple_name}.#{idx}`"
                )

              :none ->
                acc
            end
          else
            acc
          end

        _ ->
          acc
      end

    acc = check_unit_lets(meta, exprs, ctx, acc)

    case linear_let_pipe_chain_start(exprs) do
      {:ok, first_let} ->
        emit(
          acc,
          ctx,
          :nested_calls_to_pipe,
          first_let,
          "a linear chain of single-use `let` bindings",
          "a `|>` pipeline"
        )

      :none ->
        acc
    end
  end

  # unit_let_to_bare_stmt (H021): non-final `let _: Unit = expr` -> bare `expr`
  defp check_unit_lets(block_meta, exprs, ctx, acc) do
    skip_block? =
      is_list(block_meta) and
        (Keyword.get(block_meta, :do, false) or Keyword.get(block_meta, :let_in, false))

    if skip_block? or length(exprs) < 2 do
      acc
    else
      exprs
      |> Enum.drop(-1)
      |> Enum.reduce(acc, fn
        {:assignment, ameta, [{:variable, _, "_"}, rhs]} = stmt, a when is_list(ameta) ->
          if unnecessary_unit_let?(ameta, rhs) do
            rhs_str = short_expr(rhs)

            emit(
              a,
              ctx,
              :unit_let_to_bare_stmt,
              stmt,
              "`let _: Unit = #{rhs_str}`",
              "`#{rhs_str}` (bare `Unit` statement)"
            )
          else
            a
          end

        _other, a ->
          a
      end)
    end
  end

  defp unnecessary_unit_let?(ameta, rhs) do
    Keyword.get(ameta, :let, false) and
      not Keyword.get(ameta, :have, false) and
      not Keyword.get(ameta, :do_bind, false) and
      Keyword.get(ameta, :grade) == nil and
      unit_type_annotation?(Keyword.get(ameta, :type_annotation)) and
      safe_bare_unit_rhs?(rhs)
  end

  defp unit_type_annotation?({:variable, _, "Unit"}), do: true

  defp unit_type_annotation?({:attribute_access, meta, _}) when is_list(meta),
    do: Keyword.get(meta, :attribute) == "Unit"

  defp unit_type_annotation?(_), do: false

  defp safe_bare_unit_rhs?({tag, _, _})
       when tag in [:assignment, :lambda, :block, :pattern_match, :pickup],
       do: false

  defp safe_bare_unit_rhs?(_), do: true

  # zero_minus_to_negation: `0 - x` -> `-x`
  defp check_binary_op(
         {:binary_op, meta, [{:literal, lmeta, 0}, right]} = node,
         ctx,
         acc
       ) do
    if Keyword.get(meta, :operator) == :- and Keyword.get(lmeta, :subtype) == :integer do
      emit(
        acc,
        ctx,
        :zero_minus_to_negation,
        node,
        "`0 - #{short_expr(right)}`",
        "`-#{short_expr(right)}`"
      )
    else
      acc
    end
  end

  defp check_binary_op(_node, _ctx, acc), do: acc

  # stdlib_idiom + list_pipeline_to_comprehension + nested_calls_to_pipe
  defp check_function_call({:function_call, meta, args} = node, ctx, acc) do
    name = base_name(Keyword.get(meta, :name, ""))
    piped? = Keyword.get(meta, :pipe, false)

    cond do
      # length(filter(xs, pred)) -> Std.List.count(xs, pred)
      name == "length" and match?([{:function_call, _, [_, _]}], args) and
          base_name(call_name(hd(args))) == "filter" ->
        {:function_call, _, [xs, pred]} = hd(args)

        {false,
         emit(
           acc,
           ctx,
           :stdlib_idiom,
           node,
           "`length(filter(#{short_expr(xs)}, #{short_expr(pred)}))`",
           "`Std.List.count(#{short_expr(xs)}, #{short_expr(pred)})`"
         )}

      # from_characters(reverse(characters(s))) -> Std.String.reverse(s)
      name == "from_characters" and match?([{:function_call, _, [{:function_call, _, [_]}]}], args) and
        base_name(call_name(hd(args))) == "reverse" and
          base_name(call_name(hd(elem(hd(args), 2)))) == "characters" ->
        {:function_call, _, [{:function_call, _, [s]}]} = hd(args)

        {false,
         emit(
           acc,
           ctx,
           :stdlib_idiom,
           node,
           "`from_characters(reverse(characters(#{short_expr(s)})))`",
           "`Std.String.reverse(#{short_expr(s)})`"
         )}

      # assert_eq(a == b, false) -> Std.Test.assert_ne(a, b)
      name == "assert_eq" and
        match?([{:binary_op, _, [_, _]}, {:literal, _, false}], args) and
          Keyword.get(elem(hd(args), 1), :operator) == :== ->
        {:binary_op, _, [a, b]} = hd(args)

        {false,
         emit(
           acc,
           ctx,
           :stdlib_idiom,
           node,
           "`assert_eq(#{short_expr(a)} == #{short_expr(b)}, false)`",
           "`Std.Test.assert_ne(#{short_expr(a)}, #{short_expr(b)})`"
         )}

      # assert_eq(cond, true) -> Std.Test.assert(cond)
      name == "assert_eq" and match?([_, {:literal, _, true}], args) ->
        [cond_expr, _] = args

        {false,
         emit(
           acc,
           ctx,
           :stdlib_idiom,
           node,
           "`assert_eq(#{short_expr(cond_expr)}, true)`",
           "`Std.Test.assert(#{short_expr(cond_expr)})`"
         )}

      # map(filter(xs, pred), f) -> list comprehension or pipe
      not piped? and name == "map" and match?([{:function_call, _, [_, _]}, _], args) and
          base_name(call_name(hd(args))) == "filter" ->
        {:function_call, _, [xs, _pred]} = hd(args)

        {false,
         emit(
           acc,
           ctx,
           :list_pipeline_to_comprehension,
           node,
           "`map(filter(#{short_expr(xs)}, ...), ...)`",
           "a list comprehension `[expr for x <- #{short_expr(xs)}, cond]` or a `|>` pipeline"
         )}

      # Deeply nested non-piped call chain f(g(h(x))) (depth >= 3)
      not piped? and nested_call_depth(node) >= 3 ->
        {true,
         emit(
           acc,
           ctx,
           :nested_calls_to_pipe,
           node,
           "deeply nested calls `#{short_expr(node)}`",
           "a `|>` pipeline"
         )}

      true ->
        {false, acc}
    end
  end

  # nested_cons_to_multi_head: `[a | [b | rest]]` -> `[a, b | rest]`
  # Skip nodes already written in multi-head cons surface syntax (`multi_head: true`),
  # and collapse a full nested chain `[a | [b | [c | rest]]]` into a single tip
  # so one construct never produces multiple overlapping hints.
  defp check_nested_cons(
         {:list, meta, [_a, {:list, inner_meta, [_b, _rest]}]} = node,
         ctx,
         acc
       ) do
    if Keyword.get(meta, :cons) == true and
         Keyword.get(inner_meta, :cons) == true and
         not Keyword.get(meta, :multi_head, false) do
      {heads, final_tail} = flatten_cons_chain(node)
      heads_str = Enum.map_join(heads, ", ", &short_expr/1)

      acc =
        emit(
          acc,
          ctx,
          :nested_cons_to_multi_head,
          node,
          "`#{short_expr(node)}`",
          "`[#{heads_str} | #{short_expr(final_tail)}]`"
        )

      {:matched, acc, heads ++ [final_tail]}
    else
      {:none, acc}
    end
  end

  defp check_nested_cons(_node, _ctx, acc), do: {:none, acc}

  defp flatten_cons_chain({:list, meta, [head, tail]}) do
    if Keyword.get(meta, :cons) == true do
      {more_heads, final_tail} = flatten_cons_chain(tail)
      {[head | more_heads], final_tail}
    else
      {[], {:list, meta, [head, tail]}}
    end
  end

  defp flatten_cons_chain(other), do: {[], other}

  # nested_lambda_to_multi_param: `fn(x) -> fn(acc) -> body` -> `fn(x, acc) -> body`
  # In Cure, multi-parameter lambdas are curried (`a -> b -> c`), so collapsing
  # nested lambdas preserves callback arity (e.g. for `foldl`).
  defp check_nested_lambda(
         {:lambda, _outer_meta, [{:lambda, _inner_meta, _}]} = node,
         ctx,
         acc
       ) do
    {param_groups, inner_body} = flatten_lambda_chain(node)

    if length(param_groups) >= 2 and Enum.all?(param_groups, &(&1 != [])) do
      have = Enum.map_join(param_groups, " -> ", &"fn(#{Enum.join(&1, ", ")})") <> " -> ..."
      all_params = List.flatten(param_groups)
      rewrite = "fn(#{Enum.join(all_params, ", ")}) -> ..."

      acc =
        emit(
          acc,
          ctx,
          :nested_lambda_to_multi_param,
          node,
          "`#{have}`",
          "`#{rewrite}` (multi-parameter lambdas are curried in Cure)"
        )

      {:matched, acc, inner_body}
    else
      {:none, acc}
    end
  end

  defp check_nested_lambda(
         {:lambda, meta, [{:function_call, cmeta, [{:variable, _, arg_name}]}]} = node,
         ctx,
         acc
       ) do
    case Keyword.get(meta, :params, []) do
      [{:param, _, param_name}] when param_name == arg_name ->
        callee = Keyword.get(cmeta, :name, "")

        # Only suggest dropping the eta wrapper when `callee` can actually be
        # passed as a bare function value in Cure:
        #   - unqualified (Cure does not support bare `Mod.fun` references),
        #   - not a constructor,
        #   - monomorphic (bare references do not instantiate implicit `{T: Type}` params).
        if eta_reducible_callee?(callee, ctx) do
          acc =
            emit(
              acc,
              ctx,
              :eta_wrapper_to_bare_fn,
              node,
              "`fn(#{param_name}) -> #{callee}(#{param_name})`",
              "`#{callee}`"
            )

          {:none, acc}
        else
          {:none, acc}
        end

      _ ->
        {:none, acc}
    end
  end

  defp check_nested_lambda(_node, _ctx, acc), do: {:none, acc}

  defp flatten_lambda_chain({:lambda, meta, [body]}) when is_list(meta) do
    names = Enum.map(Keyword.get(meta, :params, []), fn {:param, _, n} -> n end)
    {more_groups, inner_body} = flatten_lambda_chain(body)
    {[names | more_groups], inner_body}
  end

  defp flatten_lambda_chain(other), do: {[], other}

  defp eta_reducible_callee?("", _ctx), do: false

  defp eta_reducible_callee?(callee, ctx) when is_binary(callee) do
    cond do
      String.contains?(callee, ".") ->
        false

      constructor_name?(base_name(callee)) ->
        false

      Map.has_key?(ctx.local_fns, callee) ->
        not Map.fetch!(ctx.local_fns, callee)

      MapSet.member?(@polymorphic_stdlib_fns, callee) ->
        false

      true ->
        true
    end
  end

  defp eta_reducible_callee?(_, _ctx), do: false

  defp collect_local_fns(children) do
    Enum.reduce(children, %{}, fn
      {:function_def, fmeta, _}, acc when is_list(fmeta) ->
        case Keyword.get(fmeta, :name) do
          name when is_binary(name) ->
            Map.update(acc, name, polymorphic_fn?(fmeta), &(&1 or polymorphic_fn?(fmeta)))

          _ ->
            acc
        end

      _, acc ->
        acc
    end)
  end

  defp polymorphic_fn?(fmeta) do
    params = Keyword.get(fmeta, :params, [])
    type_params = Keyword.get(fmeta, :type_params, [])
    ret = Keyword.get(fmeta, :return_type)

    type_params != [] or
      Enum.any?(params, fn
        {:param, pm, _} when is_list(pm) ->
          Keyword.get(pm, :implicit, false) or has_type_var?(Keyword.get(pm, :type))

        _ ->
          false
      end) or
      has_type_var?(ret)
  end

  defp has_type_var?({:variable, _, <<c, _::binary>>}) when c in ?a..?z, do: true
  defp has_type_var?({_, _, ch}) when is_list(ch), do: Enum.any?(ch, &has_type_var?/1)
  defp has_type_var?(l) when is_list(l), do: Enum.any?(l, &has_type_var?/1)
  defp has_type_var?(_), do: false

  # -- Pattern / Shape Helpers -------------------------------------------------

  defp nested_monadic_match?(arms) do
    has_passthrough_failure? =
      Enum.any?(arms, fn
        {:match_arm, meta, [{:function_call, bmeta, _}]} ->
          pat_ctor = ctor_name(Keyword.get(meta, :pattern))
          body_ctor = base_name(Keyword.get(bmeta, :name, ""))
          pat_ctor in ["None", "Error"] and pat_ctor == body_ctor

        _ ->
          false
      end)

    has_nested_match_in_success? =
      Enum.any?(arms, fn
        {:match_arm, meta, [{:pattern_match, _, _}]} ->
          ctor_name(Keyword.get(meta, :pattern)) in ["Some", "Ok"]

        {:match_arm, meta, [{:block, _, exprs}]} ->
          ctor_name(Keyword.get(meta, :pattern)) in ["Some", "Ok"] and
            match?({:pattern_match, _, _}, List.last(exprs))

        _ ->
          false
      end)

    has_passthrough_failure? and has_nested_match_in_success?
  end

  defp bool_match_arms?(arms) when length(arms) == 2 do
    pats =
      Enum.map(arms, fn
        {:match_arm, meta, _} -> Keyword.get(meta, :pattern)
        _ -> nil
      end)

    Enum.any?(pats, &literal_bool?(&1, true)) and Enum.any?(pats, &literal_bool?(&1, false))
  end

  defp bool_match_arms?(_), do: false

  defp option_helper_arms?(arms), do: option_helper_kind({:variable, [], "_"}, arms) != :none

  defp option_helper_kind(scrut, arms) when length(arms) == 2 do
    some_arm = Enum.find(arms, &(ctor_name(arm_pattern(&1)) == "Some"))
    none_arm = Enum.find(arms, &(ctor_name(arm_pattern(&1)) == "None"))

    case {some_arm, none_arm} do
      {{:match_arm, smeta, [sbody]}, {:match_arm, _nmeta, [nbody]}} ->
        cond do
          literal_bool?(sbody, true) and literal_bool?(nbody, false) ->
            {:is_some, short_expr(scrut)}

          match?({:function_call, _, [{:variable, _, _var}]}, Keyword.get(smeta, :pattern)) and
              match?({:variable, _, _}, sbody) ->
            {:function_call, _, [{:variable, _, pvar}]} = Keyword.get(smeta, :pattern)
            {:variable, _, bvar} = sbody

            if pvar == bvar do
              {:unwrap, short_expr(scrut), short_expr(nbody)}
            else
              :none
            end

          true ->
            :none
        end

      _ ->
        :none
    end
  end

  defp option_helper_kind(_scrut, _arms), do: :none

  defp single_tuple_projection_index(elems, ret_name) do
    indexed = Enum.with_index(elems, 1)

    matching =
      Enum.filter(indexed, fn
        {{:variable, _, ^ret_name}, _idx} -> true
        _ -> false
      end)

    others_ignored? =
      Enum.all?(indexed, fn
        {{:variable, _, ^ret_name}, _idx} -> true
        {{:variable, _, "_" <> _}, _idx} -> true
        _ -> false
      end)

    case {matching, others_ignored?} do
      {[{_, idx}], true} -> {:ok, idx}
      _ -> :none
    end
  end

  # Detect a contiguous run of >= 3 single-use `let` bindings where each step
  # feeds directly into the first argument of the next call (and is not
  # referenced anywhere else in the block). Returns `{:ok, first_let_node}` so
  # the tip points at the start of the chain.
  defp linear_let_pipe_chain_start(exprs) when length(exprs) >= 4 do
    indexed = Enum.with_index(exprs)

    steps =
      Enum.map(indexed, fn
        {{:assignment, meta, [{:variable, _, name}, {:function_call, _, _} = rhs]} = stmt, idx} ->
          if Keyword.get(meta, :let, false) and not String.starts_with?(name, "_"),
            do: {:let_call, idx, stmt, name, rhs},
            else: {:other, idx, stmt}

        {{:function_call, _, _} = stmt, idx} ->
          {:final_call, idx, stmt}

        {stmt, idx} ->
          {:other, idx, stmt}
      end)

    find_contiguous_pipe_run(steps, exprs, 0, nil)
  end

  defp linear_let_pipe_chain_start(_), do: :none

  defp find_contiguous_pipe_run([{:let_call, idx, stmt, name, _rhs} | [next | _] = rest], exprs, run_len, run_start) do
    next_call =
      case next do
        {:let_call, _nidx, _nstmt, _nname, nrhs} -> nrhs
        {:final_call, _nidx, ncall} -> ncall
        _ -> nil
      end

    feeds_next? =
      case next_call do
        {:function_call, _, [{:variable, _, ^name} | other_args]} ->
          later_exprs = Enum.drop(exprs, idx + 2)
          not ast_uses_var?(other_args, name) and not ast_uses_var?(later_exprs, name)

        _ ->
          false
      end

    if feeds_next? do
      new_len = run_len + 1
      new_start = run_start || stmt

      if new_len >= 3 do
        {:ok, new_start}
      else
        find_contiguous_pipe_run(rest, exprs, new_len, new_start)
      end
    else
      find_contiguous_pipe_run(rest, exprs, 0, nil)
    end
  end

  defp find_contiguous_pipe_run([_ | rest], exprs, _run_len, _run_start),
    do: find_contiguous_pipe_run(rest, exprs, 0, nil)

  defp find_contiguous_pipe_run([], _exprs, _run_len, _run_start), do: :none

  defp ast_uses_var?({:variable, _, name}, target), do: name == target

  defp ast_uses_var?({_, _, children}, target) when is_list(children),
    do: Enum.any?(children, &ast_uses_var?(&1, target))

  defp ast_uses_var?(list, target) when is_list(list), do: Enum.any?(list, &ast_uses_var?(&1, target))
  defp ast_uses_var?(_, _target), do: false

  defp nested_call_depth({:function_call, meta, [first_arg | _]}) do
    if Keyword.get(meta, :pipe, false) do
      0
    else
      name = Keyword.get(meta, :name, "")
      # Skip constructors (uppercase base name) so `Ok(Some(x))` isn't flagged as a pipe chain
      if constructor_name?(base_name(name)) do
        0
      else
        1 + nested_call_depth(first_arg)
      end
    end
  end

  defp nested_call_depth(_), do: 0

  defp constructor_name?(<<c, _::binary>>) when c in ?A..?Z, do: true
  defp constructor_name?(_), do: false

  defp literal_bool?({:literal, meta, val}, expected) when is_list(meta) do
    Keyword.get(meta, :subtype) == :boolean and val == expected
  end

  defp literal_bool?(_, _), do: false

  defp arm_pattern({:match_arm, meta, _}) when is_list(meta), do: Keyword.get(meta, :pattern)
  defp arm_pattern(_), do: nil

  defp ctor_name({:function_call, meta, _}) when is_list(meta), do: base_name(Keyword.get(meta, :name, ""))
  defp ctor_name(_), do: nil

  defp call_name({:function_call, meta, _}) when is_list(meta), do: Keyword.get(meta, :name, "")
  defp call_name(_), do: ""

  defp base_name(name) when is_binary(name) do
    name |> String.split(".") |> List.last()
  end

  defp base_name(_), do: ""

  defp module_name({:container, meta, _}) when is_list(meta), do: Keyword.get(meta, :name)
  defp module_name(_), do: nil

  defp merge_allow_decorators(ctx, meta) when is_list(meta) do
    allowed =
      meta
      |> Keyword.get_values(:decorator)
      |> Enum.flat_map(fn
        {:decorator, dmeta, args} when is_list(dmeta) and is_list(args) ->
          if Keyword.get(dmeta, :name) == :allow do
            Enum.flat_map(args, fn
              {:literal, _, val} when is_atom(val) -> [val]
              {:variable, _, name} when is_binary(name) -> [String.to_atom(name)]
              _ -> []
            end)
          else
            []
          end

        _ ->
          []
      end)

    case allowed do
      [] -> ctx
      rules -> %{ctx | disabled: Enum.reduce(rules, ctx.disabled, &MapSet.put(&2, &1))}
    end
  end

  defp emit(acc, ctx, rule, node, have, rewrite) do
    emit_span(acc, ctx, rule, node_span(node, ctx.file), have, rewrite)
  end

  defp emit_span(acc, ctx, rule, span, have, rewrite) do
    code_atom = rule |> code_for_rule() |> String.to_atom()

    if MapSet.member?(ctx.disabled, :tips) or
         MapSet.member?(ctx.disabled, rule) or
         MapSet.member?(ctx.disabled, code_atom) do
      acc
    else
      diag =
        from_error(
          {:compiler_tip,
           %{
             rule: rule,
             have: have,
             rewrite: rewrite,
             span: span
           }},
          file: ctx.file
        )

      [diag | acc]
    end
  end

  defp node_span({_tag, meta, _}, file) when is_list(meta) do
    case Metadata.source_info(meta) do
      %{whole: %Span{} = span} -> span
      _ -> line_span(Keyword.get(meta, :line, 1), Keyword.get(meta, :col, 1), file)
    end
  end

  defp node_span(_, file), do: fallback_span(file)

  defp line_span(line, col, file) do
    line = max(1, line || 1)
    col = max(1, col || 1)

    Span.new(
      source_id: file,
      path: file,
      start_byte: 0,
      end_byte: 0,
      start_line: line,
      start_column: col,
      end_line: line,
      end_column: col
    )
  end

  defp fallback_span(file), do: line_span(1, 1, file)

  defp short_expr(ast) do
    rendered =
      try do
        Printer.quoted_to_string(ast)
      rescue
        _ -> "..."
      end
      |> String.replace(~r/\s+/, " ")
      |> String.trim()

    if String.length(rendered) > 48 do
      String.slice(rendered, 0, 45) <> "..."
    else
      rendered
    end
  end
end
