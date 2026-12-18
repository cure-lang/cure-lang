defmodule Cure.Core.M7aFloatPayloadsTest do
  @moduledoc """
  Cross-checks `Cure.Core.Normalise` and `Cure.Core.Conv` float payload
  behavior against the M7a laws proved in `proof/Core/FloatPayloads.agda`.
  """
  use ExUnit.Case, async: true

  alias Cure.Core.{Builtins, Context, Conv, Env, Normalise}

  test "finite float folding preserves distinct payloads and keeps 0.0 division stuck" do
    env = Builtins.seed(Env.empty())
    ctx = Context.empty(env)

    add = {:app, {:app, {:global, :float_add}, {:float_lit, 1.5}}, {:float_lit, 2.0}}
    assert Normalise.nf(ctx, add, delta: :certified) == {:float_lit, 3.5}

    assert Conv.conv?(add, {:float_lit, 3.5}, [], 0, env)
    refute Conv.conv?({:float_lit, 3.5}, {:float_lit, 3.6}, [], 0, env)

    div_zero = {:app, {:app, {:global, :float_div}, {:float_lit, 3.5}}, {:float_lit, 0.0}}
    assert Normalise.nf(ctx, div_zero, delta: :certified) == div_zero
  end
end
