defmodule Cure.Stdlib.CureStdCodeGenTest do
  use ExUnit.Case, async: true

  defp s(bin), do: {:String, String.to_charlist(bin)}
  defp str({:String, chars}), do: List.to_string(chars)

  defp kv(k, v), do: {:KV, k, v}
  defp sstr(bin), do: {:SStr, s(bin)}
  defp satom(a), do: {:SAtom, a}
  defp sint(n), do: {:SInt, n}
  defp sbool(b), do: {:SBool, b}
  defp slist(xs), do: {:SList, xs}
  defp ssyn(syn), do: {:SSyntax, syn}

  defp var(name), do: {:Leaf, :variable, [], sstr(name)}
  defp int_lit(n), do: {:Leaf, :literal, [kv(:subtype, satom(:integer))], sint(n)}

  describe "render/2" do
    test "renders a module with doc comment, decorator, comment, and function" do
      param = {:Node, :param, [kv(:name, sstr("x")), kv(:type, ssyn(var("Int")))], []}

      body =
        {:Node, :binary_op, [kv(:operator, satom(:+))], [var("x"), int_lit(1)]}

      fn_node =
        {:Node, :function_def,
         [
           kv(:name, sstr("inc")),
           kv(:params, slist([ssyn(param)])),
           kv(:return_type, ssyn(var("Int"))),
           kv(:doc, sstr("Increment an integer by one."))
         ], [body]}

      comment_node = {:Leaf, :comment, [], sstr("Arithmetic helpers")}

      dec = {:Node, :decorator, [kv(:name, sstr("group"))], [{:Leaf, :literal, [kv(:subtype, satom(:symbol))], satom(:core)}]}

      mod_node =
        {:Node, :container,
         [
           kv(:container_type, satom(:module)),
           kv(:name, sstr("Demo.Math")),
           kv(:doc, sstr("A generated math module.")),
           kv(:decorators, slist([ssyn(dec)]))
         ], [comment_node, fn_node]}

      assert {:ok, rendered} = :cure_std_codegen.render(mod_node, 2)
      text = str(rendered)

      assert text =~ "## A generated math module."
      assert text =~ "@group(:core)"
      assert text =~ "mod Demo.Math"
      assert text =~ "# Arithmetic helpers"
      assert text =~ "## Increment an integer by one."
      assert text =~ "fn inc(x: Int) -> Int = x + 1"
    end

    test "renders stacked decorators and @extern together" do
      param = {:Leaf, :param, [kv(:type, ssyn(var("Int")))], sstr("n")}
      dec = {:Node, :decorator, [kv(:name, sstr("reducible"))], []}

      fn_node =
        {:Node, :function_def,
         [
           kv(:name, sstr("rand_uniform")),
           kv(:visibility, satom(:private)),
           kv(:params, slist([ssyn(param)])),
           kv(:return_type, ssyn(var("Int"))),
           kv(:extern_mod, satom(:rand)),
           kv(:extern_fun, satom(:uniform)),
           kv(:extern_arity, sint(1)),
           kv(:decorators, slist([ssyn(dec)]))
         ], []}

      assert {:ok, rendered} = :cure_std_codegen.render(fn_node, 2)
      text = str(rendered)

      assert text =~ "@reducible"
      assert text =~ "@extern(:rand, :uniform, 1)"
      assert text =~ "local fn rand_uniform(n: Int) -> Int"
    end

    test "renders standalone multi-line doc_comment and comment nodes" do
      doc_node = {:Leaf, :doc_comment, [], sstr("Line one.\nLine two.")}
      comment_node = {:Leaf, :comment, [], sstr("First\nSecond")}

      assert {:ok, d} = :cure_std_codegen.render(doc_node, 2)
      assert str(d) == "## Line one.\n## Line two."

      assert {:ok, c} = :cure_std_codegen.render(comment_node, 2)
      assert str(c) == "# First\n# Second"
    end

    test "renders leading_comments, trailing_comment, and leading_blank trivia" do
      let_a =
        {:Node, :assignment,
         [
           kv(:let, sbool(true)),
           kv(:leading_comments, slist([sstr("first binding")])),
           kv(:trailing_comment, sstr("inline note"))
         ], [var("a"), int_lit(1)]}

      let_b =
        {:Node, :assignment,
         [
           kv(:let, sbool(true)),
           kv(:leading_blank, sbool(true))
         ], [var("b"), int_lit(2)]}

      block = {:Node, :block, [], [let_a, let_b]}

      assert {:ok, rendered} = :cure_std_codegen.render(block, 2)
      text = str(rendered)

      assert text =~ "# first binding\nlet a = 1  # inline note"
      assert text =~ "\n\nlet b = 2"
    end

    test "renders multi-clause function via :clauses normalization" do
      clause1 =
        {:Node, :fn_clause, [kv(:params, slist([ssyn(int_lit(0))]))], [int_lit(1)]}

      clause2 =
        {:Node, :fn_clause, [kv(:params, slist([ssyn(var("n"))]))], [var("n")]}

      fn_node =
        {:Node, :function_def,
         [
           kv(:name, sstr("nz")),
           kv(:params, slist([ssyn({:Leaf, :param, [kv(:type, ssyn(var("Int")))], sstr("n")})])),
           kv(:return_type, ssyn(var("Int"))),
           kv(:clauses, slist([ssyn(clause1), ssyn(clause2)]))
         ], []}

      assert {:ok, rendered} = :cure_std_codegen.render(fn_node, 2)
      text = str(rendered)

      assert text =~ "fn nz(n: Int) -> Int"
      assert text =~ "| 0 -> 1"
      assert text =~ "| n -> n"
    end

    test "renders impl container with AST :for type" do
      target = {:Node, :function_call, [kv(:name, sstr("Option"))], [var("Int")]}

      impl_fn =
        {:Node, :function_def,
         [
           kv(:name, sstr("show")),
           kv(:params, slist([ssyn({:Leaf, :param, [kv(:type, ssyn(target))], sstr("x")})])),
           kv(:return_type, ssyn(var("String")))
         ], [{:Leaf, :literal, [kv(:subtype, satom(:string))], sstr("opt")}]}

      impl_node =
        {:Node, :container,
         [
           kv(:container_type, satom(:trait)),
           kv(:protocol, sstr("Show")),
           kv(:for, ssyn(target))
         ], [impl_fn]}

      assert {:ok, rendered} = :cure_std_codegen.render(impl_node, 2)
      text = str(rendered)

      assert text =~ "impl Show for Option(Int)"
      assert text =~ "fn show(x: Option(Int)) -> String = \"opt\""
    end

    test "respects indent width and clamps out-of-range values" do
      mod_node =
        {:Node, :container,
         [kv(:container_type, satom(:module)), kv(:name, sstr("M"))],
         [{:Leaf, :comment, [], sstr("hi")}]}

      assert {:ok, r4} = :cure_std_codegen.render(mod_node, 4)
      assert str(r4) == "mod M\n    # hi"

      assert {:ok, r1} = :cure_std_codegen.render(mod_node, 0)
      assert str(r1) == "mod M\n # hi"
    end
  end

  describe "render_formatted/2 and render_verified/2" do
    test "render_formatted and render_verified succeed on valid module" do
      fn_node =
        {:Node, :function_def,
         [
           kv(:name, sstr("answer")),
           kv(:params, slist([])),
           kv(:return_type, ssyn(var("Int")))
         ], [int_lit(42)]}

      mod_node =
        {:Node, :container,
         [kv(:container_type, satom(:module)), kv(:name, sstr("Demo.Valid"))],
         [fn_node]}

      assert {:ok, fmt_text} = :cure_std_codegen.render_formatted(mod_node, false)
      assert String.ends_with?(str(fmt_text), "\n")

      assert {:ok, alg_text} = :cure_std_codegen.render_formatted(mod_node, true)
      assert str(alg_text) =~ "fn answer() -> Int = 42"

      assert {:ok, verified} = :cure_std_codegen.render_verified(mod_node, true)
      assert str(verified) =~ "mod Demo.Valid"
    end

    test "returns LowerError on malformed runtime syntax" do
      assert {:error, {:LowerError, msg}} = :cure_std_codegen.render(:not_a_syntax_node, 2)
      assert str(msg) =~ "invalid syntax value"
    end

    test "returns PrintError on unprintable AST tag" do
      bad_node = {:Node, :nonexistent_ast_tag_xyz, [], []}
      assert {:error, {:PrintError, _msg}} = :cure_std_codegen.render(bad_node, 2)
    end
  end

  describe "parse_source/1, parse_expr/1, and is_reserved_word/1" do
    test "parse_expr round-trips through render" do
      assert {:ok, syn} = :cure_std_codegen.parse_expr(s("1 + 2 * 3"))
      assert {:ok, rendered} = :cure_std_codegen.render(syn, 2)
      assert str(rendered) == "1 + 2 * 3"
    end

    test "parse_source round-trips a module through render_verified" do
      src = "mod Demo.Parsed\n  fn id(x: Int) -> Int = x\n"
      assert {:ok, syn} = :cure_std_codegen.parse_source(s(src))
      assert {:ok, rendered} = :cure_std_codegen.render_verified(syn, true)
      assert str(rendered) == src
    end

    test "parse_source returns ParseError on invalid syntax" do
      assert {:error, {:ParseError, _msg}} = :cure_std_codegen.parse_source(s("fn ( -> ="))
    end

    test "is_reserved_word delegates to Lexer.reserved_word?/1" do
      assert :cure_std_codegen.is_reserved_word(s("fn")) == true
      assert :cure_std_codegen.is_reserved_word(s("match")) == true
      assert :cure_std_codegen.is_reserved_word(s("user_id")) == false
    end
  end
end
