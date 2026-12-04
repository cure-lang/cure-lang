defmodule Cure.Std.ArithmeticIntTest do
  @moduledoc """
  `Std.Arithmetic.Int` — the named prefix integer arithmetic surface that makes
  propositions writable.

  Cure's `+`/`-`/`*` are *operators*, not names. A proposition is stated over
  names: `Std.Proof` proves the `Nat` laws over `Std.Nat.plus` for exactly that
  reason. Before this module existed there was no prefix `add`/`mul`/`sub` in
  the prelude, so an `Int` proposition mentioning arithmetic could not be
  written down at all — `add` reported `UNKNOWN VALUE [E091]`.

  Three things are pinned here:

    1. the wrappers COMPUTE the same values as the operators they wrap;
    2. they are AMBIENT — a module that imported nothing resolves `add`
       (the module is `@prelude`);
    3. they are usable as PROOF TERMS — a proposition whose endpoints are
       named arithmetic elaborates and is kernel-checked, rather than being
       rejected as unparseable or unresolvable.

  Harness: the real elaborate -> reachable -> emit -> apply pipeline, copied
  from `test/cure/std/arithmetic_interfaces_test.exs`. Each expression is
  wrapped in a fresh `mod` with a unique BEAM module atom per case.
  """
  use ExUnit.Case, async: true
  alias Cure.Elab.{Program, Emit}

  # Wrap `expr` (which must have type Int) in a module + nullary function, then
  # elaborate/emit/apply it, returning the plain Elixir integer.
  defp eval_int(expr, mod) do
    src = """
    mod T
      fn f() -> Int = #{expr}
    """

    {:ok, env} = Program.elaborate(src)
    fns = Program.reachable_def_names(env, [:f])
    {:ok, m} = Emit.compile_and_load(env, module: mod, functions: fns)
    apply(m, :f, [])
  end

  describe "the wrappers compute what the operators compute" do
    test "add/2" do
      assert eval_int("add(2, 3)", :"Cure.ArithIntAdd") == 5
      assert eval_int("add(-4, 1)", :"Cure.ArithIntAddNeg") == -3
    end

    test "sub/2" do
      assert eval_int("sub(2, 3)", :"Cure.ArithIntSub") == -1
      assert eval_int("sub(10, 4)", :"Cure.ArithIntSubPos") == 6
    end

    test "mul/2" do
      assert eval_int("mul(4, 5)", :"Cure.ArithIntMul") == 20
      assert eval_int("mul(-3, 7)", :"Cure.ArithIntMulNeg") == -21
    end
  end

  describe "the names are ambient" do
    test "a local arithmetic definition takes precedence" do
      src = """
      mod T
        fn add(a: Int, b: Int) -> Int = a - b
        fn f() -> Int = add(7, 2)
      """

      assert {:ok, env} = Program.elaborate(src)
      fns = Program.reachable_def_names(env, [:f])
      assert {:ok, m} = Emit.compile_and_load(env, module: :"Cure.ArithIntLocal", functions: fns)
      assert apply(m, :f, []) == 5
    end

    # `eval_int/2` above already writes `mod T` with NO `use` and resolves
    # `add`/`sub`/`mul`. This test states that fact
    # explicitly so a regression that drops `@prelude` fails here by name.
    test "resolve with no `use` at all" do
      src = """
      mod T
        fn f(a: Int, b: Int) -> Int = add(a, b)
      """

      assert {:ok, env} = Program.elaborate(src)
      fns = Program.reachable_def_names(env, [:f])
      {:ok, m} = Emit.compile_and_load(env, module: :"Cure.ArithIntAmbient", functions: fns)
      assert apply(m, :f, [20, 22]) == 42
    end
  end

  describe "the names are usable as proof terms" do
    # Reflexivity checks the surface; computed equalities below additionally
    # require the imported helpers to expose their bodies with @reducible.
    test "closed named arithmetic computes across the module boundary" do
      assert {:ok, _env} =
               Program.elaborate("""
               mod T
                 use Std.Equivalent
                 fn p() -> Equivalent(Int, add(mul(2, 3), sub(4, 1)), 9) = proof chain
                   add(mul(2, 3), sub(4, 1)) == 9
                   because simplify
               """)
    end

    test "a proposition over named arithmetic elaborates" do
      src = """
      mod T
        use Std.Equivalent

        fn plus_one_self(n: Int) -> Equivalent(Int, add(n, 1), add(n, 1)) =
          reflexive(add(n, 1))
      """

      assert {:ok, _env} = Program.elaborate(src)
    end

    test "a proposition over named arithmetic still rejects a false equality" do
      # The kernel must NOT be loosened by the new surface: `add(n, 1)` is not
      # definitionally `n`, so `reflexive` cannot close it.
      src = """
      mod T
        use Std.Equivalent

        fn wrong(n: Int) -> Equivalent(Int, n, add(n, 1)) = reflexive(n)
      """

      assert {:error, _} = Program.elaborate(src)
    end
  end
end
