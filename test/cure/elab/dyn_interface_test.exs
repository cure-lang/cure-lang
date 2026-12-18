defmodule Cure.Elab.DynInterfaceTest do
  use ExUnit.Case, async: true

  alias Cure.Core.Grade
  alias Cure.Elab.{Env, Erase, Program}

  describe "dyn Interface existential polymorphism" do
    test "packs heterogeneous values into List(dyn Labelled) and dispatches methods" do
      src = """
      mod DynBasic
        use Std.List

        interface Labelled(a)
          fn label(x: a) -> Int

        implementation Labelled for Int
          fn label(x: Int) -> Int = x

        implementation Labelled for Bool
          fn label(x: Bool) -> Int =
            match x
              true -> 1
              false -> 0

        fn box_one(x: a) -> dyn Labelled requires Labelled(a) = x

        fn choose(flag: Bool) -> dyn Labelled =
          match flag
            true -> 42
            false -> false

        fn read_label(item: dyn Labelled) -> Int = label(item)
        fn read_label_qual(item: dyn Labelled) -> Int = Labelled.label(item)

        fn items() -> List(dyn Labelled) = [42, true, box_one(7)]

        fn sum_labels(xs: List(dyn Labelled)) -> Int =
          match xs
            [] -> 0
            [h | t] -> label(h) + sum_labels(t)

        fn total() -> Int = sum_labels(items())
      end
      """

      assert {:ok, env} = Program.elaborate(src, file: "dyn_basic.cure")

      # Existential constructor carries grade-0 type witness + runtime value + dictionary.
      dyn_key = Env.resolve_key(env, env.ctors, :__dyn_Labelled)
      assert Env.ctor_quantities(env, dyn_key) == [Grade.zero(), Grade.unrestricted(), Grade.unrestricted()]

      # Erasure drops the grade-0 type witness, leaving only {value, dict}.
      choose_def = Env.get_def(env, :"DynBasic#choose")
      erased_choose = Erase.erase(env, choose_def.body)
      assert has_two_arg_dyn_ctor?(erased_choose, dyn_key)
    end

    test "compiles and executes heterogeneous dyn Interface dispatch on the BEAM" do
      src = """
      mod DynBeamExec
        use Std.List

        interface Score(a)
          fn score(x: a) -> Int

        implementation Score for Int
          fn score(x: Int) -> Int = x

        implementation Score for Bool
          fn score(x: Bool) -> Int =
            match x
              true -> 10
              false -> 0

        fn sum_scores(xs: List(dyn Score)) -> Int =
          match xs
            [] -> 0
            [h | t] -> score(h) + sum_scores(t)

        fn run() -> Int =
          let xs : List(dyn Score) = [5, true, 3, false, true]
          sum_scores(xs)
      end
      """

      assert {:ok, module} = Cure.Compiler.compile_and_load(src, file: "dyn_beam_exec.cure")
      assert module.run() == 28
    end

    test "rejects non-object-safe interfaces in dyn position" do
      src = """
      mod DynNotObjectSafe
        interface BinEq(a)
          fn same(x: a, y: a) -> Bool

        fn bad(x: dyn BinEq) -> Bool = true
      end
      """

      assert {:error, error} = Program.elaborate(src, file: "dyn_not_object_safe.cure")

      assert {:interface_not_object_safe, %{interface: :BinEq, reason: {:method_multiple_head_positions, :same}}} =
               Program.semantic_error(error)
    end

    test "rejects packing a type with no implementation for the interface" do
      src = """
      mod DynNoInstance
        interface OnlyInt(a)
          fn metric(x: a) -> Int

        implementation OnlyInt for Int
          fn metric(x: Int) -> Int = x

        fn bad() -> dyn OnlyInt = true
      end
      """

      assert {:error, error} = Program.elaborate(src, file: "dyn_no_instance.cure")
      assert {:no_instance, :OnlyInt, _} = Program.semantic_error(error)
    end
  end

  defp has_two_arg_dyn_ctor?({:ctor, key, [_, _]}, key), do: true

  defp has_two_arg_dyn_ctor?(tuple, key) when is_tuple(tuple),
    do: tuple |> Tuple.to_list() |> Enum.any?(&has_two_arg_dyn_ctor?(&1, key))

  defp has_two_arg_dyn_ctor?(list, key) when is_list(list),
    do: Enum.any?(list, &has_two_arg_dyn_ctor?(&1, key))

  defp has_two_arg_dyn_ctor?(_other, _key), do: false
end
