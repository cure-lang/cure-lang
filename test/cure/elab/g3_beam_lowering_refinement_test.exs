defmodule Cure.Elab.G3BeamLoweringRefinementTest do
  @moduledoc """
  G3 (M8/M9/M10) BEAM runtime lowering refinement conformance suite.

  Cross-checks the live `Cure.Elab.Erase` + `Cure.Elab.Emit.compile_and_load/2`
  pipeline on the BEAM against the exact observable value representations
  proved in `proof/Core/TypedErasure.agda`, `proof/Core/BeamLowering.agda`,
  and `proof/Core/G3Refinement.agda`:
    * nullary constructors lower to bare Erlang atoms (`:Zero`)
    * n-ary constructors lower to tagged Erlang tuples (`{:Succ, :Zero}`)
    * `let x = v in x` administrative collapse preserves observable value
    * dependent `case` dispatch selects the matching atom/tagged-tuple branch
    * closures and application evaluate to the exact lowered result
    * unfilled holes are rejected before BEAM emission.
  """
  use ExUnit.Case, async: false

  alias Cure.Elab.{Emit, Program}

  @src """
  type Peano = Zero | Succ(Peano)

  fn mk_zero() -> Peano = Zero
  fn mk_one() -> Peano = Succ(Zero)

  fn let_collapse(n: Peano) -> Peano =
    let x = n
    x

  fn pred(n: Peano) -> Peano = match n
    Zero -> Zero
    Succ(k) -> k

  fn apply_pred(n: Peano) -> Peano =
    let f: Peano -> Peano = fn (x: Peano) -> pred(x)
    f(n)
  """

  test "nullary ctors, n-ary ctors, let collapse, case dispatch, and closures match G3 refinement" do
    {:ok, env} = Program.elaborate(@src)

    {:ok, mod} =
      Emit.compile_and_load(env,
        module: :"Cure.G3RefinementConformance",
        functions: [:mk_zero, :mk_one, :let_collapse, :pred, :apply_pred]
      )

    # Nullary constructor -> bare Erlang atom
    assert apply(mod, :mk_zero, []) == :Zero

    # N-ary constructor -> tagged Erlang tuple
    assert apply(mod, :mk_one, []) == {:Succ, :Zero}

    # `let x = v in x` collapse preserves observable value
    assert apply(mod, :let_collapse, [:Zero]) == :Zero
    assert apply(mod, :let_collapse, [{:Succ, :Zero}]) == {:Succ, :Zero}

    # Case dispatch on nullary atom & tagged tuple
    assert apply(mod, :pred, [:Zero]) == :Zero
    assert apply(mod, :pred, [{:Succ, :Zero}]) == :Zero
    assert apply(mod, :pred, [{:Succ, {:Succ, :Zero}}]) == {:Succ, :Zero}

    # Closure application
    assert apply(mod, :apply_pred, [{:Succ, :Zero}]) == :Zero
  end

  test "G3 emission firewall refuses unfilled holes before lowering" do
    src = @src <> "\nfn unfinished(n: Peano) -> Peano = ?g3_hole\n"
    {:ok, env} = Program.elaborate(src)

    assert {:error, {:unfilled_hole, %{definition: :"Main#unfinished"}}} =
             Emit.compile_and_load(env,
               module: :"Cure.G3RefinementHoleReject",
               functions: [:pred, :unfinished]
             )
  end
end
