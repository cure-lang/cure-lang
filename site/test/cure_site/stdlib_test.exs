defmodule CureSite.StdlibTest do
  use ExUnit.Case, async: true

  alias CureSite.Stdlib

  test "modules/0 returns all standard library modules" do
    modules = Stdlib.modules()
    assert is_list(modules)

    # No hard-coded count: the stdlib grows, and a pinned number goes stale
    # silently (it did -- 91 while there were 93). Assert the invariants that
    # actually matter: non-empty, unique, sorted, and every entry named.
    refute Enum.empty?(modules)
    names = Enum.map(modules, & &1.module)
    assert names == Enum.uniq(names)
    assert names == Enum.sort(names)
    assert Enum.all?(names, &is_binary/1)

    assert "Std.Core" in names
    assert "Std.Actor" in names
    assert "Std.List" in names
    assert "Std.Math" in names
    assert "Std.Proof" in names
    assert "Std.Regex" in names
  end

  test "groups/0 categorizes all standard library modules with no leftover 'Other' group" do
    groups = Stdlib.groups()
    assert is_list(groups)

    group_names = Enum.map(groups, &elem(&1, 0))

    refute "Other" in group_names,
           "Expected no modules to fall into the fallback 'Other' bucket, but found leftover modules"

    expected_groups = [
      "Core & Type System",
      "Primitive Types",
      "Numeric & Math",
      "Collections & Iteration",
      "Protocols & Abstractions",
      "Control & Error Handling",
      "Concurrency & OTP",
      "System & I/O",
      "Trusted (unproved)",
      "Syntax & Metaprogramming",
      "Proofs & Formal Verification",
      "Regular Expressions",
      "Testing & Quality"
    ]

    assert group_names == expected_groups

    total_grouped_modules =
      groups
      |> Enum.flat_map(fn {_name, mods} -> mods end)
      |> Enum.map(& &1.module)

    # Every module `modules/0` reports must appear in exactly one group. That
    # is the real invariant `groups/0` has to satisfy; a pinned count only
    # restated the size of the stdlib and went stale the moment it grew.
    assert Enum.sort(total_grouped_modules) == Enum.sort(Enum.map(Stdlib.modules(), & &1.module))
    assert Enum.uniq(total_grouped_modules) == total_grouped_modules
  end

  test "module/1 fetches expected module docs" do
    core = Stdlib.module("Std.Core")
    assert core != nil
    assert core.module == "Std.Core"

    non_existent = Stdlib.module("Std.DoesNotExist")
    assert non_existent == nil
  end
end
