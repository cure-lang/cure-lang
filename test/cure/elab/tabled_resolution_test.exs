defmodule Cure.Elab.TabledResolutionTest do
  use ExUnit.Case, async: true

  alias Cure.Core.Context

  alias Cure.Elab.Env
  alias Cure.Elab.{Coherence, Program, Resolve}

  describe "diamond coherence & outParam lookup in Cure.Elab.Coherence (P2.3)" do
    test "allows identical upstream instances imported along two diamond paths" do
      shared_ref = %{iface: :Show, head: :"Std.Nat#Nat", methods: %{show: :"Std.Show#show_nat"}, as: nil}
      {:ok, left} = Coherence.register_anon(Coherence.new(), :Show, :"Std.Nat#Nat", shared_ref)
      {:ok, right} = Coherence.register_anon(Coherence.new(), :Show, :"Std.Nat#Nat", shared_ref)

      assert [] == Coherence.diamond_conflicts(left, right)
      assert {:ok, merged} = Coherence.merge_checked(left, right)
      assert {:ok, ^shared_ref} = Coherence.lookup_anon(merged, :Show, :"Std.Nat#Nat")
    end

    test "rejects conflicting orphan instances for the same (interface, head) across diamond paths" do
      ref_a = %{iface: :Show, head: :"Std.Nat#Nat", methods: %{show: :"ModA#show_nat"}, as: nil}
      ref_b = %{iface: :Show, head: :"Std.Nat#Nat", methods: %{show: :"ModB#show_nat"}, as: nil}
      {:ok, left} = Coherence.register_anon(Coherence.new(), :Show, :"Std.Nat#Nat", ref_a)
      {:ok, right} = Coherence.register_anon(Coherence.new(), :Show, :"Std.Nat#Nat", ref_b)

      assert {:error, {:diamond_instance_conflict, [%{interface: :Show, head: :"Std.Nat#Nat"}]}} =
               Coherence.merge_checked(left, right)
    end

    test "out_param_lookup resolves unique matches and refuses missing or ambiguous ones" do
      ref_nat = %{iface: :Elem, head: :"Std.Nat#Nat", methods: %{elem: :"M#elem_nat"}, as: nil, out: :Nat}
      ref_bool = %{iface: :Elem, head: :"Std.Bool#Bool", methods: %{elem: :"M#elem_bool"}, as: nil, out: :Bool}

      {:ok, reg} = Coherence.register_anon(Coherence.new(), :Elem, :"Std.Nat#Nat", ref_nat)
      {:ok, reg} = Coherence.register_anon(reg, :Elem, :"Std.Bool#Bool", ref_bool)

      assert {:ok, ^ref_nat} = Coherence.out_param_lookup(reg, :Elem, fn head, _ref -> head == :"Std.Nat#Nat" end)
      assert {:error, {:no_instance, :Elem, :out_param}} = Coherence.out_param_lookup(reg, :Elem, fn _, _ -> false end)

      assert {:error, {:ambiguous_out_param, :Elem, [:"Std.Bool#Bool", :"Std.Nat#Nat"]}} =
               Coherence.out_param_lookup(reg, :Elem, fn _, _ -> true end)
    end
  end

  describe "tabled dictionary resolution & cycle detection in Cure.Elab.Resolve (P2.3)" do
    test "memoizes repeated subgoal dictionaries in a diamond constraint graph" do
      source = """
      mod TabledTest.Diamond
        use Std.Nat

        interface Tag(a)
          fn tag(x: a) -> Nat

        type Box(a) = MkBox(a)
        type Dual(a, b) = MkDual(a, b)

        implementation Tag for Nat
          fn tag(x: Nat) -> Nat = x

        implementation Tag for Box(a) requires Tag(a)
          fn tag(b: Box(a)) -> Nat = match b
            MkBox(x) -> tag(x)

        implementation Tag for Dual(a, b) requires Tag(a), Tag(b)
          fn tag(d: Dual(a, b)) -> Nat = match d
            MkDual(x, y) -> plus(tag(x), tag(y))

        fn run() -> Nat = tag(MkDual(MkBox(S(Z())), MkBox(S(Z()))))
      end
      """

      assert {:ok, env} = Program.elaborate(source)

      nat_val = {:vdata, :"Std.Nat#Nat", []}
      box_nat = {:vdata, :"TabledTest.Diamond#Box", [nat_val]}
      dual_box = {:vdata, :"TabledTest.Diamond#Dual", [box_nat, box_nat]}

      assert {:ok, _dict, %{hits: hits, misses: misses}} =
               Resolve.resolve_dict_tabled(
                 env,
                 :Tag,
                 :"TabledTest.Diamond#Dual",
                 dual_box,
                 [],
                 Context.empty(Cure.Elab.Env.to_core(env))
               )

      # `Tag(Box(Nat))` is required twice (left and right of `Dual`), so the
      # second branch is served directly from the resolution table.
      assert hits >= 1
      assert misses >= 2
    end

    test "detects cyclic instance dependencies cleanly instead of looping" do
      source = """
      mod TabledTest.Cycle
        use Std.Nat

        interface Loop(a)
          fn step(x: a) -> Nat

        type Wrap(a) = MkWrap(a)

        implementation Loop for Nat
          fn step(x: Nat) -> Nat = x
      end
      """

      assert {:ok, env} = Program.elaborate(source)

      # Inject a synthetic self-referential constraint on `Loop(Wrap(a))`
      # requiring `Loop(Wrap(a))` to test cycle detection deterministically.
      iface = :Loop
      head = :"TabledTest.Cycle#Wrap"

      cyclic_ref = %{
        iface: iface,
        head: head,
        for_type: {:function_call, [name: "Wrap"], [{:variable, [], "a"}]},
        constraints: [{:function_call, [name: Atom.to_string(iface)], [{:variable, [], "a"}]}],
        methods: %{step: :"TabledTest.Cycle#Loop_Wrap_step"},
        as: nil
      }

      {:ok, coh} = Coherence.register_anon(Env.coherence(env), iface, head, cyclic_ref)
      env = %{env | coherence: coh}

      # Resolve `Loop(Wrap(Wrap(a)))` with a self-referencing type value
      # where `a := Wrap(...)` — simulate direct cycle `Loop(Nat)` requiring `Loop(Nat)`:
      nat_head = :"Std.Nat#Nat"
      {:ok, nat_ref} = Coherence.lookup_anon(Env.coherence(env), iface, nat_head)

      cyclic_nat_ref =
        Map.merge(nat_ref, %{
          for_type: {:variable, [], "a"},
          constraints: [{:function_call, [name: Atom.to_string(iface)], [{:variable, [], "a"}]}]
        })

      coh2 = %{coh | anon: Map.put(coh.anon, {iface, nat_head}, cyclic_nat_ref)}
      env2 = %{env | coherence: coh2}

      assert {:error, {:cyclic_instance, ^iface, ^nat_head}} =
               Resolve.resolve_dict_tabled(
                 env2,
                 iface,
                 nat_head,
                 {:vdata, nat_head, []},
                 [],
                 Context.empty(Cure.Elab.Env.to_core(env2))
               )
    end
  end
end
