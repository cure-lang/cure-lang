defmodule Cure.Core.M11DirectCallExtractionTest do
  @moduledoc """
  Cross-checks `Cure.Core.Certificate.direct_summary/3` against the M11
  direct-call extraction completeness laws proved in
  `proof/Core/DirectCallExtraction.agda`.
  """
  use ExUnit.Case, async: true

  alias Cure.Core.{Builtins, Certificate, Env}

  test "direct_summary extracts calls inside case branches and omits nothing" do
    env =
      Env.empty()
      |> Builtins.seed()
      |> Env.add_def(
        :"M#helper",
        {:pi, :unrestricted, {:int_type}, {:int_type}},
        {:lam, :unrestricted, {:int_type}, {:var, 0}}
      )

    body =
      {:lam, :unrestricted, {:data, :Nat, [], []},
       {:case, {:var, 0}, {:lam, :unrestricted, {:data, :Nat, [], []}, {:int_type}},
        [
          {:Z, 0, {:int_lit, 0}},
          {:S, 1, {:app, {:global, :"M#helper"}, {:int_lit, 1}}}
        ]}}

    summary = Certificate.direct_summary(:"M#f", body, env)
    callees = Enum.map(summary.calls, & &1.callee)

    assert :"M#helper" in callees
  end
end
