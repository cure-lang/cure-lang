defmodule Cure.Elab.WellFounded do
  @moduledoc """
  Surface-to-Core desugaring for `termination_by` / `decreasing_by` clauses.

  A function annotated with `termination_by <measure>` (and optional
  `decreasing_by <proof>`, defaulting to `by omega`) is lowered purely at the
  surface AST level to `Std.Proof.WellFounded.nat_wf_rec` or
  `Std.Proof.WellFounded.measure_wf_rec`.

  Self-recursive calls `f(arg)` are rewritten to `__wf_rec(arg, <proof>)`, and
  the recursion binder `fn(__wf_rec) -> ...` is pushed through leading `match`
  arms so dependent scrutinee refinement happens before `__wf_rec` is
  introduced. Because `nat_wf_rec` and `measure_wf_rec` are already `@total true`
  and the resulting body has no self-calls, `@total true` certification and
  `Cure.Core.Kernel` checking succeed with zero TCB changes — and any invalid
  decrease proof is rejected by the kernel.
  """

  alias Cure.Core.Env

  @nat_wf_rec :"Std.Proof.WellFounded#nat_wf_rec"
  @measure_wf_rec :"Std.Proof.WellFounded#measure_wf_rec"

  @doc """
  Desugar `termination_by` / `decreasing_by` on a `{:function_def, meta, body}`
  AST node when present. Returns `{:ok, decl}` unchanged if no `termination_by`
  clause is attached.
  """
  @spec desugar(tuple(), Env.t()) :: {:ok, tuple()} | {:error, term()}
  def desugar({:function_def, meta, body} = decl, env) do
    case Keyword.fetch(meta, :termination_by) do
      :error ->
        {:ok, decl}

      {:ok, measure_ast} ->
        do_desugar(meta, body, measure_ast, env)
    end
  end

  defp do_desugar(meta, [body_expr], measure_ast, env) do
    name = meta |> Keyword.fetch!(:name) |> to_string()
    name_atom = String.to_atom(name)
    return_type = Keyword.get(meta, :return_type)
    decreasing_ast = Keyword.get(meta, :decreasing_by) || {:solver_command, [solver: :omega], []}
    line = Keyword.get(meta, :line, 1)

    with {:ok, param_name, param_type} <- single_explicit_param(meta, name_atom),
         :ok <- require_return_type(return_type, name_atom),
         {:ok, mode} <- classify_measure(measure_ast, param_name, env, name_atom) do
      rewritten =
        body_expr
        |> rewrite_self_calls(name, decreasing_ast)
        |> push_wf_rec_binder()

      step_lambda =
        {:lambda, [params: [{:param, [type: param_type], param_name}], line: line], [rewritten]}

      new_body = build_wf_block(mode, param_name, param_type, return_type, step_lambda, line)
      clean_meta = meta |> Keyword.delete(:termination_by) |> Keyword.delete(:decreasing_by)
      {:ok, {:function_def, clean_meta, [new_body]}}
    end
  end

  defp do_desugar(meta, _body, _measure_ast, _env) do
    name_atom = meta |> Keyword.fetch!(:name) |> to_string() |> String.to_atom()
    {:error, {:termination_by_requires_body, name_atom}}
  end

  defp single_explicit_param(meta, name_atom) do
    explicit =
      meta
      |> Keyword.get(:params, [])
      |> Enum.reject(fn {:param, pm, _} ->
        Keyword.get(pm, :implicit, false) or Keyword.has_key?(pm, :constraint_dict)
      end)

    case explicit do
      [{:param, pm, param_name}] ->
        case Keyword.get(pm, :type) do
          nil -> {:error, {:termination_by_untyped_param, name_atom, param_name}}
          param_type -> {:ok, to_string(param_name), param_type}
        end

      other ->
        {:error, {:termination_by_arity, name_atom, length(other)}}
    end
  end

  defp require_return_type(nil, name_atom),
    do: {:error, {:termination_by_requires_return_type, name_atom}}

  defp require_return_type(_type, _name_atom), do: :ok

  defp classify_measure({:variable, _vm, var_name}, param_name, env, name_atom) do
    if to_string(var_name) == param_name do
      if Map.has_key?(env.defs, @nat_wf_rec) do
        {:ok, :nat}
      else
        {:error, {:termination_by_missing_well_founded, name_atom}}
      end
    else
      require_measure_wf_rec(env, name_atom, {:expr, {:variable, [], var_name}})
    end
  end

  defp classify_measure(
         {:function_call, mmeta, [{:variable, _vm, var_name}]} = measure_ast,
         param_name,
         env,
         name_atom
       ) do
    if to_string(var_name) == param_name and Keyword.has_key?(mmeta, :name) do
      require_measure_wf_rec(env, name_atom, {:named_measure, to_string(Keyword.fetch!(mmeta, :name))})
    else
      require_measure_wf_rec(env, name_atom, {:expr, measure_ast})
    end
  end

  defp classify_measure(measure_ast, _param_name, env, name_atom) do
    require_measure_wf_rec(env, name_atom, {:expr, measure_ast})
  end

  defp require_measure_wf_rec(env, name_atom, mode) do
    if Map.has_key?(env.defs, @measure_wf_rec) do
      {:ok, mode}
    else
      {:error, {:termination_by_missing_well_founded, name_atom}}
    end
  end

  defp build_wf_block(:nat, param_name, param_type, return_type, step_lambda, line) do
    rel_type = {:function_call, [name: "IsLessThan"], [{:variable, [], "__wf_y"}, {:variable, [], param_name}]}
    step_type = build_step_type(param_name, param_type, rel_type, return_type)
    step_assign = let_typed("__wf_step", step_type, step_lambda, line)

    call =
      {:function_call, [name: "nat_wf_rec", line: line], [{:variable, [], "__wf_step"}, {:variable, [], param_name}]}

    {:block, [line: line], [step_assign, call]}
  end

  defp build_wf_block({:named_measure, measure_name}, param_name, param_type, return_type, step_lambda, line) do
    m_y = {:function_call, [name: measure_name], [{:variable, [], "__wf_y"}]}
    m_x = {:function_call, [name: measure_name], [{:variable, [], param_name}]}
    rel_type = {:function_call, [name: "IsLessThan"], [m_y, m_x]}
    step_type = build_step_type(param_name, param_type, rel_type, return_type)
    step_assign = let_typed("__wf_step", step_type, step_lambda, line)

    call =
      {:function_call, [name: "measure_wf_rec", line: line],
       [{:variable, [], measure_name}, {:variable, [], "__wf_step"}, {:variable, [], param_name}]}

    {:block, [line: line], [step_assign, call]}
  end

  defp build_wf_block({:expr, measure_ast}, param_name, param_type, return_type, step_lambda, line) do
    nat_type = {:variable, [], "Nat"}
    measure_type = dep_pi(param_name, param_type, nat_type)
    measure_lam = {:lambda, [params: [{:param, [type: param_type], param_name}], line: line], [measure_ast]}
    measure_assign = let_typed("__wf_measure", measure_type, measure_lam, line)

    m_y = {:function_call, [name: "__wf_measure"], [{:variable, [], "__wf_y"}]}
    m_x = {:function_call, [name: "__wf_measure"], [{:variable, [], param_name}]}
    rel_type = {:function_call, [name: "IsLessThan"], [m_y, m_x]}
    step_type = build_step_type(param_name, param_type, rel_type, return_type)
    step_assign = let_typed("__wf_step", step_type, step_lambda, line)

    call =
      {:function_call, [name: "measure_wf_rec", line: line],
       [{:variable, [], "__wf_measure"}, {:variable, [], "__wf_step"}, {:variable, [], param_name}]}

    {:block, [line: line], [measure_assign, step_assign, call]}
  end

  defp build_step_type(param_name, param_type, rel_type, return_type) do
    rec_type =
      dep_pi(
        "__wf_y",
        param_type,
        fn_type(rel_type, return_type)
      )

    dep_pi(
      param_name,
      param_type,
      fn_type(rec_type, return_type)
    )
  end

  defp dep_pi(binder_name, domain, codomain),
    do: {:pi_type, [binders: [binder_name]], [domain, codomain]}

  defp fn_type(domain, codomain), do: {:function_call, [function_type: true], [domain, codomain]}

  defp let_typed(name, type_ast, rhs, line) do
    {:assignment, [let: true, type_annotation: type_ast, line: line], [{:variable, [], name}, rhs]}
  end

  # Push `fn(__wf_rec) -> ...` through leading `match` expressions so that
  # scrutinee pattern refinement happens in the outer Pi type before `__wf_rec`
  # is bound.
  defp push_wf_rec_binder({:pattern_match, meta, [scrutinee | arms]}) do
    new_arms =
      Enum.map(arms, fn
        {:match_arm, arm_meta, [arm_body]} ->
          {:match_arm, arm_meta, [push_wf_rec_binder(arm_body)]}

        other ->
          other
      end)

    {:pattern_match, meta, [scrutinee | new_arms]}
  end

  defp push_wf_rec_binder(expr) do
    {:lambda, [params: [{:param, [], "__wf_rec"}]], [expr]}
  end

  # Rewrite every direct self-call `fn_name(arg)` into `__wf_rec(arg, proof)`.
  defp rewrite_self_calls({:function_call, meta, [arg]}, fn_name, proof_ast) do
    rewritten_arg = rewrite_self_calls(arg, fn_name, proof_ast)

    if to_string(Keyword.get(meta, :name, "")) == fn_name do
      {:function_call, Keyword.put(meta, :name, "__wf_rec"), [rewritten_arg, proof_ast]}
    else
      {:function_call, meta, [rewritten_arg]}
    end
  end

  defp rewrite_self_calls({tag, meta, children}, fn_name, proof_ast) when is_list(children) do
    {tag, meta, Enum.map(children, &rewrite_self_calls(&1, fn_name, proof_ast))}
  end

  defp rewrite_self_calls(other, _fn_name, _proof_ast), do: other
end
