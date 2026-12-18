defmodule Cure.Core.M5bNbeEtaCorrespondenceTest do
  @moduledoc """
  Cross-checks `Cure.Core.Conv.conv?/5` η-equivalence and grade guards against
  the M5b theorems proved in `proof/Proof/NbeEtaCorrespondence.agda`.
  """
  use ExUnit.Case, async: true

  alias Cure.Core.{Conv, Env}

  test "lambda vs neutral satisfies eta in both directions" do
    env = Env.empty()
    nbe_env = [{:vneutral, {:nvar, 0}}]
    f_var = {:var, 0}
    eta_f = {:lam, :unrestricted, {:atom_type}, {:app, {:var, 1}, {:var, 0}}}

    assert Conv.conv?(eta_f, f_var, nbe_env, 1, env)
    assert Conv.conv?(f_var, eta_f, nbe_env, 1, env)
  end

  test "lambda grade mismatch and lambda vs atom are rejected" do
    env = Env.empty()
    lin_id = {:lam, :linear, {:atom_type}, {:var, 0}}
    unr_id = {:lam, :unrestricted, {:atom_type}, {:var, 0}}

    refute Conv.conv?(lin_id, unr_id, [], 0, env)
    refute Conv.conv?(unr_id, {:atom_lit, :ok}, [], 0, env)
  end
end
