defmodule Cure.Elab.EraseTest do
  use ExUnit.Case, async: true
  alias Cure.Core.{Eval, Grade}
  alias Cure.Elab.Env
  alias Cure.Elab.{Declarations, Erase, Subst}

  @src """
  type Dec = Dcoupled | Causal
  type Sig = CSig | ESig
  type SVDesc = SVNil | SVCons(Sig, SVDesc)
  fn andd(x: Dec, y: Dec) -> Dec = x
  type SF indices (as: SVDesc, bs: SVDesc, d: Dec)
    prim : SF(as, bs, Causal)
    seq : SF(as, bs, d1) -> SF(bs, cs, d2) -> SF(as, cs, andd(d1, d2))
  """

  defp build_env do
    alias Cure.Compiler.{Lexer, Parser}
    {:ok, toks} = Lexer.tokenize(@src, emit_events: false)
    {:ok, ast} = Parser.parse(toks, emit_events: false)

    items =
      case ast do
        {:block, _, xs} -> xs
        x -> [x]
      end

    Enum.reduce(items, Env.empty(), fn d, e ->
      {:ok, e2} = Declarations.elaborate(d, e)
      e2
    end)
  end

  defp beta_reduce({:app, {:lam, _grade, _domain, body}, argument}),
    do: Subst.instantiate(body, [argument])

  test "erases the erased index arguments from a seq value, keeping l and r" do
    env = build_env()
    nil_ = {:ctor, :SVNil, []}
    causal = {:ctor, :Causal, []}

    seq = {:ctor, :seq, [nil_, nil_, causal, nil_, causal, {:global, :l}, {:global, :r}]}
    assert Erase.erase(env, seq) == {:ctor, :seq, [{:global, :l}, {:global, :r}]}
  end

  test "erases prim to a nullary runtime constructor" do
    env = build_env()
    prim = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
    assert Erase.erase(env, prim) == {:ctor, :prim, []}
  end

  test "erases recursively inside nested constructors" do
    env = build_env()
    inner = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}

    seq =
      {:ctor, :seq,
       [
         {:ctor, :SVNil, []},
         {:ctor, :SVNil, []},
         {:ctor, :Causal, []},
         {:ctor, :SVNil, []},
         {:ctor, :Causal, []},
         inner,
         inner
       ]}

    assert Erase.erase(env, seq) ==
             {:ctor, :seq, [{:ctor, :prim, []}, {:ctor, :prim, []}]}
  end

  test "erase is idempotent: re-erasing an already-erased seq is a no-op" do
    env = build_env()
    nil_ = {:ctor, :SVNil, []}
    causal = {:ctor, :Causal, []}
    seq = {:ctor, :seq, [nil_, nil_, causal, nil_, causal, {:global, :l}, {:global, :r}]}

    once = Erase.erase(env, seq)
    assert Erase.erase(env, once) == once
  end

  test "erase is idempotent on an application-spine with an erased-before-present def" do
    # g : (@0 Int) -> Int -> Int  (param 0 erased, param 1 present)
    env =
      Env.add_def(
        Env.empty(),
        :g,
        {:pi, Cure.Core.Grade.unrestricted(), {:int_type},
         {:pi, Cure.Core.Grade.unrestricted(), {:int_type}, {:int_type}}},
        {:int_lit, 0},
        [:erased, :unrestricted]
      )

    app = {:app, {:app, {:global, :g}, {:int_lit, 1}}, {:int_lit, 2}}
    once = Erase.erase(env, app)
    assert Erase.erase(env, once) == once
  end

  describe "let-collapse idempotence" do
    test "collapses an identity let for every grade" do
      env = Env.empty()
      value = {:int_lit, 42}

      for grade <- Grade.all() do
        term = {:let, grade, {:int_type}, value, {:var, 0}}
        assert Erase.erase(env, term) == value
        assert Erase.erase(env, Erase.erase(env, term)) == value
      end
    end

    test "tests the erased body so nested identities collapse in one pass" do
      env = Env.empty()
      inner = {:let, Grade.one(), {:int_type}, {:var, 0}, {:var, 0}}
      term = {:let, Grade.affine(), {:int_type}, {:int_lit, 42}, inner}

      # The original body is not a variable, but its erasure is variable zero.
      assert Erase.erase(env, inner) == {:var, 0}
      assert Erase.erase(env, term) == {:int_lit, 42}
      assert Erase.erase(env, Erase.erase(env, term)) == {:int_lit, 42}
    end

    test "a nonzero variable body survives and its grade becomes unrestricted" do
      env = Env.empty()
      identity = fn value -> {:let, Grade.one(), {:int_type}, value, {:var, 0}} end

      for grade <- Grade.all(), index <- [1, 2] do
        term = {:let, grade, identity.({:int_type}), identity.({:int_lit, 42}), {:var, index}}
        expected = {:let, Grade.unrestricted(), {:int_type}, {:int_lit, 42}, {:var, index}}

        assert Erase.erase(env, term) == expected
        assert Erase.erase(env, expected) == expected
      end
    end

    test "recurses through a surviving let body and collapses its nested value" do
      env = Env.empty()
      identity = {:let, Grade.one(), {:int_type}, {:int_lit, 42}, {:var, 0}}
      body = {:effect_pure, identity}
      term = {:let, Grade.affine(), {:int_type}, identity, body}
      expected = {:let, Grade.unrestricted(), {:int_type}, {:int_lit, 42}, {:effect_pure, {:int_lit, 42}}}

      assert Erase.erase(env, term) == expected
      assert Erase.erase(env, expected) == expected
    end
  end

  test "detects holes in a term" do
    assert Erase.has_hole?(
             {:lam, Cure.Core.Grade.unrestricted(),
              {:type, {:finite, %Cure.Core.UniverseLevel{constant: 0, atoms: []}}}, {:hole, "body"}}
           )

    assert Erase.has_hole?({:ctor, :seq, [{:hole, "x"}]})
    refute Erase.has_hole?({:ctor, :prim, []})
  end

  test "detects a hole inside a builtin-op spine argument (K3 completeness; K2 re-spell)" do
    assert Erase.has_hole?({:app, {:app, {:global, :int_add}, {:hole, "x"}}, {:int_lit, 1}})
    refute Erase.has_hole?({:app, {:app, {:global, :int_add}, {:int_lit, 2}}, {:int_lit, 1}})
  end

  # ---------------------------------------------------------------------
  # §8.3 — erasure commutes with reduction.
  #
  # docs/SOUNDNESS.md §8.3 records that the soundness argument ASSUMES
  # `Erase.erase` drops only `:erased`-graded binders, but never proves that
  # erasure commutes with reduction. These tests turn that assumption into
  # executable evidence for the β case, which is the one that actually
  # substitutes into a body (and so the one where a dropped binder could be
  # captured or a kept one wrongly dropped).
  #
  # The property: erasing a β-redex and reducing it must give the same term
  # as reducing it and then erasing. Both sides are computed independently —
  # `Erase.erase/2` on the left, `Subst.instantiate/2` on the right — so a
  # disagreement is a real defect, not a tautology.
  # ---------------------------------------------------------------------

  describe "erasure commutes with β-reduction (§8.3)" do
    # The property under test: for a β-redex `(λx. body) arg`,
    #
    #     erase(reduce(redex))  ==  reduce(erase(redex))
    #
    # where `reduce` is `Subst.instantiate(body, [arg])` — the Core-level β
    # step. Both sides are computed independently, so a disagreement is a
    # real defect rather than a restatement.
    #
    # Two facts about `Erase.erase/2` that these tests pin down (both were
    # confirmed by running them, not assumed):
    #
    #   * erase RECURSES into an application's argument, so an erased-field
    #     constructor in argument position is already erased on both paths;
    #   * erase does NOT perform β — it preserves the `{:app, {:lam, …}}`
    #     shape, so the right-hand side still contains the redex.

    test "erased argument: both paths agree" do
      env = build_env()
      u = Grade.unrestricted()

      # (λ(@0 x : Dec). prim) Causal — the bound var is unused, so the body
      # is argument-independent.
      body = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      arg = {:ctor, :Causal, []}
      redex = {:app, {:lam, u, {:data, :Dec, [], []}, body}, arg}

      # erase(β-reduct): substitute, then erase.
      left = Erase.erase(env, Subst.instantiate(body, [arg]))
      # β-reduct(erase(redex)): erase the redex, then substitute its body.
      {:app, {:lam, _g, _dom, erased_body}, erased_arg} = Erase.erase(env, redex)
      right = Subst.instantiate(erased_body, [erased_arg])

      assert left == right
      assert left == {:ctor, :prim, []}
    end

    test "present argument: the argument survives erasure on both paths" do
      env = build_env()
      u = Grade.unrestricted()

      # (λ(x : SF). x) (prim …) — identity body, so the reduct IS the arg.
      arg = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      body = {:var, 0}
      redex = {:app, {:lam, u, {:data, :SF, [], []}, body}, arg}

      # erase(β-reduct): substitute, then erase — the reduct is the argument,
      # whose erased fields are dropped.
      left = Erase.erase(env, Subst.instantiate(body, [arg]))
      # β-reduct(erase(redex)): erase first (which also erases the argument in
      # place), then substitute.
      {:app, {:lam, _g, _dom, erased_body}, erased_arg} = Erase.erase(env, redex)
      right = Subst.instantiate(erased_body, [erased_arg])

      assert left == right
      assert left == {:ctor, :prim, []}
    end

    test "nested redex: erasing inside-out agrees with erasing once" do
      env = build_env()
      u = Grade.unrestricted()

      inner_arg = {:ctor, :Causal, []}
      inner_body = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      inner_redex = {:app, {:lam, u, {:data, :Dec, [], []}, inner_body}, inner_arg}

      # Reduce the inner redex first, then erase.
      left = Erase.erase(env, Subst.instantiate(inner_body, [inner_arg]))

      # Erase the inner redex (recursing into its argument), then reduce it.
      {:app, {:lam, _g, _dom, erased_body}, erased_arg} = Erase.erase(env, inner_redex)
      right = Subst.instantiate(erased_body, [erased_arg])

      assert left == right
      assert left == {:ctor, :prim, []}
    end
  end

  # ---------------------------------------------------------------------
  # §8.3 — ζ (let) commutation.
  #
  # ζ: `let x = v in b` reduces to `b[x := v]`, the same top substitution β
  # uses. Erasure has an extra rule here — the administrative identity
  # `let x = v in x` erases to `erase(v)` — so the interesting question is
  # whether that shortcut agrees with reducing first and then erasing.
  # ---------------------------------------------------------------------
  describe "erasure commutes with ζ-reduction (§8.3)" do
    test "let-identity: erasing the redex equals erasing the reduct" do
      env = build_env()
      u = Grade.unrestricted()
      val = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}

      # let x = prim(...) in x   —  the administrative identity.
      redex = {:let, u, {:data, :SF, [], []}, val, {:var, 0}}

      # Erasure's own shortcut: the whole let collapses to the erased value.
      assert Erase.erase(env, redex) == {:ctor, :prim, []}

      # Evaluate the erased original independently of the substituted reduct.
      reduced = Subst.instantiate({:var, 0}, [val])
      left = Eval.eval(Erase.erase(env, reduced), [])
      right = Eval.eval(Erase.erase(env, redex), [])
      assert left == right
      assert left == {:vctor, :prim, []}
    end

    test "non-identity let: the binder survives on both paths" do
      env = build_env()
      u = Grade.unrestricted()
      val = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}

      # let x = prim(...) in prim(...)  —  body ignores x, but is not `x`, so
      # erasure KEEPS the let (the value must still be evaluated once).
      body = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      redex = {:let, u, {:data, :SF, [], []}, val, body}

      erased = Erase.erase(env, redex)
      assert match?({:let, _, _, _, _}, erased)

      # The right path evaluates the surviving erased let, including ζ.
      reduced = Subst.instantiate(body, [val])
      left = Eval.eval(Erase.erase(env, reduced), [])
      right = Eval.eval(erased, [])
      assert left == right
      assert left == {:vctor, :prim, []}
    end
  end

  # ---------------------------------------------------------------------
  # §8.3 — ι (case) commutation.
  #
  # ι: `case (ctor c args) of …` reduces to the matching branch body with the
  # fields substituted. Note `Erase.erase/2` does NOT perform ι — it keeps a
  # `:runtime` case intact (only a COLLAPSIBLE case, whose sole constructor's
  # fields are all erased, is dropped). So the property here is the honest
  # one for these raw, non-collapsible fixtures: independently evaluate the
  # erased case and compare it with evaluation of the erased source reduct.
  # Kernel-checked source/runtime comparisons live in erasure_simulation_test.
  # ---------------------------------------------------------------------
  describe "erasure commutes with ι-reduction (§8.3)" do
    test "case on a constructor: evaluating the erased case agrees with its erased reduct" do
      env = build_env()

      # `Causal` is nullary, so the source ι reduct substitutes no fields.
      branch_body = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}

      redex =
        {:case, {:ctor, :Causal, []}, {:data, :Dec, [], []}, [{:Causal, 0, branch_body}, {:Dcoupled, 0, branch_body}]}

      reduced = Subst.instantiate(branch_body, [])
      left = Eval.eval(Erase.erase(env, reduced), [])
      right = Eval.eval(Erase.erase(env, redex), [])

      assert left == right
      # `prim`'s two fields are erased-graded in this env, so both sides drop
      # them — this assertion is what makes the test non-vacuous.
      assert left == {:vctor, :prim, []}
    end

    test "the case itself is preserved by erasure (not silently discharged)" do
      env = build_env()
      branch_body = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      branches = [{:Causal, 0, branch_body}]
      redex = {:case, {:ctor, :Causal, []}, {:data, :Dec, [], []}, branches}

      # Pins the behaviour the test above depends on: erase keeps the case
      # (erasing only inside it), so "erase then ι" and "ι then erase" are
      # related by the REDUCT, not by erasure performing ι.
      assert {:case, {:ctor, :Causal, []}, _motive, [{:Causal, 0, erased_body}]} =
               Erase.erase(env, redex)

      assert erased_body == {:ctor, :prim, []}
    end
  end

  # ---------------------------------------------------------------------
  # §8.3 — δ (certified global unfolding) commutation.
  #
  # δ: `global f` reduces to `body(f)` once `f` is certified total. Erasure
  # has NO clause for a bare `{:global, name}` — it falls through to the
  # identity catch-all — so erasure never performs δ itself.
  #
  # RAW-SYNTAX FIXTURE (not a typed simulation counterexample): δ does NOT
  # commute with erasure on these unchecked declarations. Erasure
  # drops an argument when the CALLEE's signature marks that position erased;
  # after δ the callee's signature is gone (the head is the body), so the
  # positions can no longer be identified. Here `certified_prim` takes two
  # ERASED parameters, so erasing the call drops both; but its body `prim` is
  # NULLARY, so erasing the unfolded form treats the two arguments as
  # over-application and keeps them.
  #
  # The body below is not a lambda despite its declared function type, and
  # the unfolded form over-applies a constructor. Do not infer a pipeline
  # ordering requirement from this ill-typed example: Emit erases supplied
  # bodies directly. The desired theorem relates a checked source program
  # to an erased program/signature, with matching runtime arities.
  # ---------------------------------------------------------------------
  describe "erasure and δ-reduction (§8.3)" do
    test "a global call: erasure drops the callee's erased args, δ destroys that information" do
      env = build_env()

      # `certified_prim` takes two ERASED parameters and returns a prim.
      body = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}

      env =
        Env.add_def(
          env,
          :certified_prim,
          {:pi, Grade.unrestricted(), {:data, :Sig, [], []},
           {:pi, Grade.unrestricted(), {:data, :Sig, [], []}, {:data, :SF, [], []}}},
          body,
          [:erased, :erased]
        )

      # `certified_prim(cs, es)` — both arguments occupy erased positions.
      call = {:app, {:app, {:global, :certified_prim}, {:ctor, :CSig, []}}, {:ctor, :ESig, []}}

      # Erase the CALL (the global is not unfolded).
      erased_call = Erase.erase(env, call)
      # Erase the same call after δ has replaced the head with the body.
      unfolded = {:app, {:app, body, {:ctor, :CSig, []}}, {:ctor, :ESig, []}}
      erased_unfolded = Erase.erase(env, unfolded)

      # Erasing the CALL drops both erased arguments, leaving the bare global.
      assert erased_call == {:global, :certified_prim}

      # Erasing the UNFOLDED form is different, and correctly so: `prim` is
      # NULLARY, so `prim(cs)(es)` is an over-application — the two arguments
      # apply to the RESULT and are always kept by this raw-syntax traversal.
      # This fixture is not accepted by Kernel.check_def.
      assert erased_unfolded ==
               {:app, {:app, {:ctor, :prim, []}, {:ctor, :CSig, []}}, {:ctor, :ESig, []}}
    end

    test "erasure does NOT unfold a bare global (δ stays a runtime reference)" do
      env = build_env()
      body = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      env = Env.add_def(env, :certified_prim2, {:data, :SF, [], []}, body, [])

      # Pins the behaviour the test above depends on: erase leaves a bare
      # global alone rather than substituting its body.
      assert Erase.erase(env, {:global, :certified_prim2}) == {:global, :certified_prim2}
    end
  end

  # ---------------------------------------------------------------------
  # §8.3 — congruence cases.
  #
  # The ξ-rules reduce a SUBTERM: `app f a` reduces under f or a, `lam` under
  # its domain or body, and so on. Erasure recurses structurally into exactly
  # those positions. The property: reducing a subterm and then erasing must
  # equal erasing the whole term and then reducing the corresponding erased
  # subterm. The erased subterm is reduced independently on the right.
  # These cover selected raw β-congruence examples, not every ξ-rule.
  # ---------------------------------------------------------------------
  describe "erasure is a homomorphism over the term formers (§8.3)" do
    test "app: reducing the argument commutes with erasure" do
      env = build_env()
      u = Grade.unrestricted()

      # f = λx. x, argument = a β-redex whose reduct is `prim`.
      prim = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      inner = {:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, prim}
      whole = {:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, inner}

      # Reduce the ARGUMENT (ξ-app₂), then erase.
      arg_reduct = Subst.instantiate({:var, 0}, [prim])
      left = Erase.erase(env, {:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, arg_reduct})

      # Erase the whole term, then reduce the erased argument.
      {:app, erased_fn, erased_arg} = Erase.erase(env, whole)
      right = {:app, erased_fn, beta_reduce(erased_arg)}

      assert left == right
      # Non-vacuous: erase does NOT perform β, so the erased argument is still
      # the redex — with its erased fields already dropped inside.
      assert erased_arg == {:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, {:ctor, :prim, []}}
    end

    test "lam: reducing the body commutes with erasure" do
      env = build_env()
      u = Grade.unrestricted()

      prim = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      # λx. ((λy. y) prim)  —  reduce the inner redex (a body step).
      inner = {:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, prim}
      whole = {:lam, u, {:data, :SF, [], []}, inner}

      body_reduct = Subst.instantiate({:var, 0}, [prim])
      left = Erase.erase(env, {:lam, u, {:data, :SF, [], []}, body_reduct})

      {:lam, g, erased_dom, erased_body} = Erase.erase(env, whole)
      right = {:lam, g, erased_dom, beta_reduce(erased_body)}

      assert left == right
      # `erase` keeps the inner redex (no β) but erases inside it.
      assert erased_body == {:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, {:ctor, :prim, []}}
    end

    test "data: reducing a spine element commutes with erasure" do
      env = build_env()
      u = Grade.unrestricted()

      prim = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      inner = {:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, prim}
      whole = {:data, :SF, [inner], []}

      elem_reduct = Subst.instantiate({:var, 0}, [prim])
      left = Erase.erase(env, {:data, :SF, [elem_reduct], []})

      {:data, name, erased_ps, erased_is} = Erase.erase(env, whole)
      assert [erased_elem] = erased_ps
      right = {:data, name, [beta_reduce(erased_elem)], erased_is}

      assert left == right
      # The spine element is erased in place, still a redex.
      assert erased_ps == [{:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, {:ctor, :prim, []}}]
    end

    test "effect_bind: reducing the effect commutes with erasure" do
      env = build_env()
      u = Grade.unrestricted()

      prim = {:ctor, :prim, [{:ctor, :SVNil, []}, {:ctor, :SVNil, []}]}
      inner = {:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, prim}
      k = {:lam, u, {:data, :SF, [], []}, {:var, 0}}
      whole = {:effect_bind, inner, k}

      elem_reduct = Subst.instantiate({:var, 0}, [prim])
      left = Erase.erase(env, {:effect_bind, elem_reduct, k})

      {:effect_bind, erased_e, erased_k} = Erase.erase(env, whole)
      right = {:effect_bind, beta_reduce(erased_e), erased_k}

      assert left == right
      # Erasure recurses into the effect's subterm but keeps the redex.
      assert erased_e == {:app, {:lam, u, {:data, :SF, [], []}, {:var, 0}}, {:ctor, :prim, []}}
    end
  end
end
