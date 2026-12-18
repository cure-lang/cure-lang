defmodule Cure.Core.M7aLevelTermsTest do
  @moduledoc """
  Cross-checks `Cure.Core.UniverseLevel` against the M7a first-class universe
  level algebra proved in `proof/Core/LevelTerms.agda`.
  """
  use ExUnit.Case, async: true

  alias Cure.Core.UniverseLevel

  test "canonical max deduplicates atoms and keeps the greatest offset" do
    u = UniverseLevel.atom({:var, 0})
    u1 = UniverseLevel.succ(u)
    u3 = u |> UniverseLevel.succ() |> UniverseLevel.succ() |> UniverseLevel.succ()

    assert UniverseLevel.max(u1, u3) == u3
    assert UniverseLevel.max(u3, u1) == u3
  end

  test "closed levels and successor obey strict predicative ordering" do
    l0 = UniverseLevel.closed(0)
    l1 = UniverseLevel.succ(l0)
    l2 = UniverseLevel.closed(2)

    assert l1 == UniverseLevel.closed(1)
    assert UniverseLevel.leq?(l0, l1, nil)
    assert UniverseLevel.leq?(l1, l2, nil)
    refute UniverseLevel.leq?(l2, l1, nil)
  end
end
