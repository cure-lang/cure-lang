defmodule Cure.Elab.EnvSplitTest do
  use ExUnit.Case, async: true

  alias Cure.Core.{Context, Inductive}
  alias Cure.Core.Env, as: CoreEnv
  alias Cure.Elab.Env, as: ElabEnv

  @tcb_fields MapSet.new([
                :families,
                :ctors,
                :ctor_to_family,
                :defs,
                :direct_call_summaries,
                :totality_components,
                :totality_component_of,
                :certified,
                :totality_certified,
                :builtins,
                :primitives
              ])

  @elab_only_fields [
    :interfaces,
    :interface_methods,
    :coherence,
    :constrained,
    :import_modules,
    :bare_modules,
    :bare_bindings,
    :qualified_modules,
    :qualified_aliases,
    :lemmas,
    :equations,
    :totality_required,
    :module_owner,
    :current_def
  ]

  test "Cure.Core.Env contains only the minimal TCB signature fields" do
    core_fields =
      CoreEnv.empty()
      |> Map.from_struct()
      |> Map.keys()
      |> MapSet.new()

    assert core_fields == @tcb_fields

    for field <- @elab_only_fields do
      refute MapSet.member?(core_fields, field)
    end
  end

  test "to_core/1 strips elaborator metadata and merge_core/2 preserves it" do
    elab =
      ElabEnv.empty()
      |> ElabEnv.with_owner("Demo.Mod")
      |> ElabEnv.with_current_def(:"Demo.Mod#answer")
      |> ElabEnv.put_interface(:Show, %{methods: %{show: %{name: :show}}})
      |> ElabEnv.put_lemma(:Eq, %{name: :"Demo.Mod#lem"})
      |> ElabEnv.require_total(:answer)
      |> ElabEnv.add_def(:answer, {:atom_type}, {:atom_lit, :ok})

    core = ElabEnv.to_core(elab)
    assert %CoreEnv{} = core
    assert CoreEnv.get_def(core, :"Demo.Mod#answer").body == {:atom_lit, :ok}

    certified_core = CoreEnv.certify(core, :"Demo.Mod#answer")
    merged = ElabEnv.merge_core(elab, certified_core)

    assert %ElabEnv{} = merged
    assert ElabEnv.certified?(merged, :answer)
    assert ElabEnv.owner(merged) == "Demo.Mod"
    assert ElabEnv.current_def(merged) == :"Demo.Mod#answer"
    assert ElabEnv.get_interface(merged, :Show) != nil
    assert ElabEnv.lemmas(merged, :Eq) == [%{name: :"Demo.Mod#lem"}]
    assert ElabEnv.total_required?(merged, :answer)
  end

  test "TCB entry points reject Cure.Elab.Env directly" do
    elab = ElabEnv.empty()

    assert_raise FunctionClauseError, fn -> apply(Context, :empty, [elab]) end
    assert_raise FunctionClauseError, fn -> apply(Inductive, :get_family, [elab, :Nat]) end
    assert_raise FunctionClauseError, fn -> apply(CoreEnv, :get_def, [elab, :answer]) end
  end
end
