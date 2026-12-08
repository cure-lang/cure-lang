defmodule Cure.Elab.CompositionNormalizationTest do
  use ExUnit.Case, async: true

  alias Cure.Core.{Context, Eval, Grade, Inductive, Kernel, Normalise, Sort}

  alias Cure.Elab.Env
  alias Cure.Elab.{Elaborator, MetaCtx, Program, Unify}

  test "goal-directed implicits do not fully normalize a visible family's indices" do
    count_source = Enum.reduce(1..12, "Z()", fn _, term -> "S(#{term})" end)

    source = """
    mod GoalHeadRegression
      type N = Z | S(N)
      type Tree = Leaf | Node(Tree, Tree)
      @total true
      fn grow(n: N, x: Tree) -> Tree = match n
        Z() -> x
        S(k) -> Node(grow(k, x), grow(k, x))
      type Indexed indices (tree: Tree)
        mk : Indexed(tree)
      fn make({tree: Tree}, x: Tree) -> Indexed(tree) = mk()
      fn explicit(x: Tree, p: Indexed(grow(#{count_source}, x))) -> Indexed(grow(#{count_source}, x)) = p
    end
    """

    assert {:ok, env} = Program.elaborate(source)

    count =
      Enum.reduce(1..12, {:ctor, :"GoalHeadRegression#Z", []}, fn _, term ->
        {:ctor, :"GoalHeadRegression#S", [term]}
      end)

    index = {:app, {:app, {:global, :"GoalHeadRegression#grow"}, count}, {:var, 0}}
    goal = {:data, :"GoalHeadRegression#Indexed", [], [index]}
    ctx = Context.extend(Context.empty(Cure.Elab.Env.to_core(env)), {:vdata, :"GoalHeadRegression#Tree", []})
    arguments = [{:variable, [], "x"}]

    refute Normalise.with_fuel(2_000, fn ->
             Elaborator.refinement_return?(goal, ctx, env)
           end)

    assert {:ok, term, _type} =
             Normalise.with_fuel(2_000, fn ->
               Elaborator.elaborate_global_app_expected(
                 env,
                 :"GoalHeadRegression#make",
                 arguments,
                 ["x"],
                 ctx,
                 goal
               )
             end)

    assert :ok = Kernel.check(ctx, term, Eval.eval(goal, Context.env(ctx)))

    call = {:function_call, [name: "make"], arguments}

    assert {:ok, checked_term} =
             Normalise.with_fuel(2_000, fn ->
               Elaborator.elaborate_expr_checked(call, goal, ["x"], ctx, env)
             end)

    assert :ok = Kernel.check(ctx, checked_term, Eval.eval(goal, Context.env(ctx)))

    proof_ctx = Context.extend(ctx, Eval.eval(goal, Context.env(ctx)))
    proof_goal = Cure.Elab.Subst.shift(goal, 1, 0)
    explicit_call = {:function_call, [name: "explicit"], [{:variable, [], "x"}, {:variable, [], "p"}]}

    assert {:ok, explicit_term} =
             Normalise.with_fuel(2_000, fn ->
               Elaborator.elaborate_expr_checked(explicit_call, proof_goal, ["p", "x"], proof_ctx, env)
             end)

    assert :ok = Kernel.check(proof_ctx, explicit_term, Eval.eval(proof_goal, Context.env(proof_ctx)))
  end

  test "different rigid application heads are converted at full saturation" do
    env = application_env()
    left = under_binder(app2(:first, {:var, 0}, {:ctor, :B, []}))
    right = under_binder(app2(:second, {:ctor, :B, []}, {:var, 0}))

    assert {:ok, _} = Normalise.with_fuel(2, fn -> Unify.unify(left, right, MetaCtx.new(), env) end)

    different = under_binder(app2(:second, {:ctor, :A, []}, {:ctor, :B, []}))
    assert {:error, _} = Unify.unify(left, different, MetaCtx.new(), env)
  end

  test "different alias heads still solve argument metavariables by congruence" do
    env = application_env()
    {metas, id} = MetaCtx.fresh(MetaCtx.new())
    left = under_binder(app2(:alias_second, {:meta, id}, {:var, 0}))
    right = under_binder(app2(:second, {:ctor, :B, []}, {:var, 0}))

    assert {:ok, solved} = Unify.unify(left, right, metas, env)
    assert {:ctor, :B, []} = MetaCtx.solution(solved, id)
  end

  defp app2(name, left, right), do: {:app, {:app, {:global, name}, left}, right}

  defp under_binder(body), do: {:lam, Grade.unrestricted(), {:data, :T, [], []}, body}

  defp application_env do
    type = {:data, :T, [], []}
    grade = Grade.unrestricted()
    function_type = {:pi, grade, type, {:pi, grade, type, type}}

    Env.empty()
    |> Env.declare(Inductive.family(:T, [], [], Sort.finite_closed(0)), [
      Inductive.ctor(:A, [], []),
      Inductive.ctor(:B, [], [])
    ])
    |> Env.add_def(:first, function_type, {:lam, grade, type, {:lam, grade, type, {:var, 1}}})
    |> Env.certify(:first)
    |> Env.add_def(:second, function_type, {:lam, grade, type, {:lam, grade, type, {:var, 0}}})
    |> Env.certify(:second)
    |> Env.add_def(:alias_second, function_type, {:global, :second})
    |> Env.certify(:alias_second)
  end
end
