defmodule Cure.Stdlib.PbtTest do
  use ExUnit.Case, async: false

  # `Cure.Std.Gen` and `Cure.Std.Test` are loaded dynamically by
  # `Cure.Stdlib.Preload` in `setup_all` below; Elixir's compile-time
  # checker doesn't see them, so silence the otherwise correct "module
  # not available" warnings.
  @compile {:no_warn_undefined, [:"Cure.Std.Gen", :"Cure.Std.Test"]}

  setup_all do
    Cure.Stdlib.Preload.preload(examples: false, kind: :all)
    :ok
  end

  describe "Std.Gen basics" do
    test "int_in/2 stays within [lo, hi]" do
      for _ <- 1..50 do
        n = :"Cure.Std.Gen".int_in(10, 20)
        assert n >= 10
        assert n <= 20
      end
    end

    test "bool/0 returns a boolean" do
      sample = for _ <- 1..50, do: :"Cure.Std.Gen".bool()
      assert Enum.all?(sample, &is_boolean/1)
      assert Enum.any?(sample, &(&1 == true))
      assert Enum.any?(sample, &(&1 == false))
    end

    test "list_int/3 produces a list within length bound and element range" do
      for _ <- 1..20 do
        xs = :"Cure.Std.Gen".list_int(5, 0, 100)
        assert is_list(xs)
        assert length(xs) <= 5
        Enum.each(xs, fn v -> assert v >= 0 and v <= 100 end)
      end
    end
  end

  describe "Std.Test.forall" do
    test "passes when property holds on every sample" do
      # forall(gen, property, runs) -> :ok when property never fails.
      # `n + 0 == n` is trivially true for any Int.
      gen = fn _ -> :"Cure.Std.Gen".int_in(-1_000, 1_000) end
      property = fn n -> n + 0 == n end
      assert :"Cure.Std.Test".forall(gen, property, 50) == :unit
    end

    test "raises when property is false at some sample" do
      gen = fn _ -> :"Cure.Std.Gen".int_in(0, 0) end
      # property fails at 0 -> expect error raised
      property = fn _ -> false end

      assert_raise ErlangError, fn ->
        :"Cure.Std.Test".forall(gen, property, 5)
      end
    end
  end

  describe "Std.Gen polymorphic combinators" do
    test "non_neg/1 and pos/1 stay within bounds" do
      for _ <- 1..30 do
        n = :"Cure.Std.Gen".non_neg(5)
        assert n >= 0 and n <= 5
        p = :"Cure.Std.Gen".pos(5)
        assert p >= 1 and p <= 5
      end
    end

    test "one_of/2 works polymorphically on non-Int lists" do
      choices = [:red, :green, :blue]

      for _ <- 1..20 do
        assert :"Cure.Std.Gen".one_of(choices, :fallback) in choices
      end

      assert :"Cure.Std.Gen".one_of([], :fallback) == :fallback
    end

    test "list_of/2 and list/2 generate lists with custom element generators" do
      bool_gen = fn _ -> :"Cure.Std.Gen".bool() end
      xs = :"Cure.Std.Gen".list_of(4, bool_gen)
      assert length(xs) == 4
      assert Enum.all?(xs, &is_boolean/1)

      ys = :"Cure.Std.Gen".list(6, bool_gen)
      assert length(ys) <= 6
      assert Enum.all?(ys, &is_boolean/1)
    end

    test "map/2 and flat_map/2 compose generators" do
      g = :"Cure.Std.Gen".map(fn _ -> :"Cure.Std.Gen".int_in(1, 5) end, fn x -> x * 10 end)
      v = g.(:unit)
      assert v in [10, 20, 30, 40, 50]

      g2 =
        :"Cure.Std.Gen".flat_map(fn _ -> :"Cure.Std.Gen".int_in(1, 3) end, fn n ->
          fn _ -> :"Cure.Std.Gen".list_of_int(n, 0, 1) end
        end)

      xs = g2.(:unit)
      assert length(xs) in 1..3
    end

    test "option/1, tuple2/2, tuple3/3, frequency/2, such_that/3" do
      samples = for _ <- 1..40, do: :"Cure.Std.Gen".option(fn _ -> 7 end)
      assert Enum.all?(samples, fn s -> s == :none or s == {:some, 7} end)

      assert {a, b} = :"Cure.Std.Gen".tuple2(fn _ -> 1 end, fn _ -> true end)
      assert a == 1 and b == true

      assert {x, y, z} = :"Cure.Std.Gen".tuple3(fn _ -> 1 end, fn _ -> 2 end, fn _ -> 3 end)
      assert {x, y, z} == {1, 2, 3}

      weighted = [{0, fn _ -> :never end}, {10, fn _ -> :always end}]
      assert :"Cure.Std.Gen".frequency(weighted, :default) == :always
      assert :"Cure.Std.Gen".frequency([], :default) == :default

      assert {:some, even} =
               :"Cure.Std.Gen".such_that(
                 fn _ -> :"Cure.Std.Gen".int_in(0, 10) end,
                 fn n -> rem(n, 2) == 0 end,
                 50
               )

      assert rem(even, 2) == 0

      assert :none =
               :"Cure.Std.Gen".such_that(fn _ -> 1 end, fn n -> n == 2 end, 5)
    end
  end

  describe "Std.Test interface-driven & custom shrinking" do
    test "forall_shrunk_with/4 shrinks with a user-supplied shrinker" do
      gen = fn _ -> 42 end
      shrinker = fn n -> if n > 10, do: [div(n, 2), n - 1], else: [] end
      prop = fn n -> n < 15 end

      assert {:error, 15} = :"Cure.Std.Test".forall_shrunk_with(gen, shrinker, prop, 5)
      assert {:ok, :unit} = :"Cure.Std.Test".forall_shrunk_with(gen, shrinker, fn _ -> true end, 5)
    end

    test "forall_sized/5 ramps size from 1 to max_size and shrinks failures" do
      gen = fn sz -> sz end
      shrinker = fn n -> :"Cure.Std.Gen".shrink_int(n) end
      # Fails once size reaches 6; should shrink down to 6.
      assert {:error, 6} = :"Cure.Std.Test".forall_sized(gen, shrinker, fn n -> n < 6 end, 10, 10)
      assert {:ok, :unit} = :"Cure.Std.Test".forall_sized(gen, shrinker, fn n -> n <= 10 end, 10, 10)
    end

    test "assert_forall_with/4 raises {:property_failed, minimal} on failure" do
      gen = fn _ -> 50 end
      shrinker = fn n -> :"Cure.Std.Gen".shrink_int(n) end

      assert :"Cure.Std.Test".assert_forall_with(gen, shrinker, fn n -> n > 0 end, 5) == :unit

      err =
        assert_raise ErlangError, fn ->
          :"Cure.Std.Test".assert_forall_with(gen, shrinker, fn n -> n < 10 end, 5)
        end

      assert err.original == {:property_failed, 10}
    end

    test "Cure module calling assert_forall with Shrink(t) resolves through Unit -> t" do
      src = """
      mod PbtResolveCheck
        use Std.Test
        use Std.Gen
        use Std.Result
        use Std.Option

        rec Box
          val: Int

        implementation Shrink for Box
          fn shrink(b: Box) -> List(Box) =
            Std.List.map(shrink(b.val), fn(v) -> Box{val: v})

        local fn gen_int(_u: Unit) -> Int = int_in(0, 100)
        local fn gen_opt(_u: Unit) -> Option(Int) = option(fn(_) -> int_in(0, 20))
        local fn gen_list(_u: Unit) -> List(Int) = list_int(5, 0, 20)
        local fn gen_box(_u: Unit) -> Box = Box{val: int_in(10, 50)}

        fn test_int_prop() -> Unit =
          assert_forall(gen_int, fn(x: Int) -> x >= 0, 20)

        fn test_opt_prop() -> Unit =
          assert_forall(gen_opt, fn(o: Option(Int)) -> true, 20)

        fn test_list_shrink() -> Result(Unit, List(Int)) =
          forall_prop(gen_list, fn(xs: List(Int)) -> Std.List.length(xs) == 0, 50)

        fn test_box_shrink() -> Result(Unit, Box) =
          forall_prop(gen_box, fn(b: Box) -> b.val < 10, 20)
      """

      assert {:ok, mod} = Cure.Compiler.compile_and_load(src, emit_events: false)
      assert mod.test_int_prop() == :unit
      assert mod.test_opt_prop() == :unit
      # Shrinking a failing non-empty List(Int) via Shrink(List(Int)) minimises
      # both list length (to 1) and element value (to 0) -> [0]!
      assert {:error, [0]} = mod.test_list_shrink()
      # Custom Shrink for user-defined record `Box` shrinks `val` down to 10!
      assert {:error, {:Box, 10}} = mod.test_box_shrink()
    end
  end
end
