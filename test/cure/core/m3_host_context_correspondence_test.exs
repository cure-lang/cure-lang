defmodule Cure.Core.M3HostContextCorrespondenceTest do
  @moduledoc """
  Cross-checks `Cure.Core.Context` against the Agda M3 host-context
  correspondence laws proved in `proof/Core/HostContextCorrespondence.agda`.
  """
  use ExUnit.Case, async: true

  alias Cure.Core.{Context, Env}

  test "opaque-only context matches neutral_env(length(ctx)) and preserves grades" do
    sig = Env.empty()

    ctx =
      sig
      |> Context.empty()
      |> Context.extend({:vatom_type}, :linear)
      |> Context.extend({:vatom_type}, :erased)

    assert Context.length(ctx) == 2
    assert Context.env(ctx) == Context.neutral_env(2)
    assert Context.env(ctx) == [{:vneutral, {:nvar, 1}}, {:vneutral, {:nvar, 0}}]
    assert Context.grade(ctx, 0) == :erased
    assert Context.grade(ctx, 1) == :linear
    assert Context.lookup(ctx, 0) == {:vatom_type}
    assert Context.lookup(ctx, 1) == {:vatom_type}
    assert Context.lookup(ctx, 2) == nil
    assert Context.lookup(ctx, -1) == nil
    assert Context.signature(ctx) == sig
  end

  test "extend_def preserves defined semantic value across later opaque extensions" do
    sig = Env.empty()
    def_val = {:vatom, :ok}

    ctx =
      sig
      |> Context.empty()
      |> Context.extend_def({:vatom_type}, def_val)
      |> Context.extend({:vatom_type}, :unrestricted)

    assert Context.length(ctx) == 2
    assert Enum.at(Context.env(ctx), 0) == {:vneutral, {:nvar, 1}}
    assert Enum.at(Context.env(ctx), 1) == def_val
    assert Context.grade(ctx, 1) == :unrestricted
    assert Context.lookup(ctx, 2) == nil
  end
end
