defmodule Cure.Elab.Ring do
  @moduledoc """
  Untrusted commutative-semiring normalizer behind `by ring` for `Std.Nat`
  equalities (`Equivalent(Nat, lhs, rhs)`).

  Normalizes both sides to a canonical sorted sum-of-products polynomial and
  reconstructs an ordinary `Std.Equivalent` Core proof term using the certified
  lemmas from `Std.Proof` (additive fragment) and `Std.Proof.Math` (full
  semiring with `multiply`). Every returned term is re-checked by
  `Cure.Core.Kernel` against the original goal in `Cure.Elab.Solver`.
  """

  alias Cure.Core.{Context, Normalise, UniverseLevel}
  alias Cure.Elab.Env

  @eq :"Std.Equivalent#Equivalent"
  @refl :"Std.Equivalent#reflexive"
  @sym :"Std.Equivalent#sym"
  @trans :"Std.Equivalent#trans"

  @nat :"Std.Nat#Nat"
  @zero :"Std.Nat#Z"
  @succ :"Std.Nat#S"
  @plus :"Std.Nat#plus"
  @multiply :"Std.Proof.Math#multiply"

  @plus_zero_right :"Std.Proof#plus_zero_right"
  @plus_comm :"Std.Proof#plus_comm"
  @plus_assoc :"Std.Proof#plus_assoc"
  @plus_left_comm :"Std.Proof#plus_left_comm"
  @plus_cong :"Std.Proof#plus_cong"

  @mul_zero_right :"Std.Proof.Math#multiply_zero_right"
  @mul_one_right :"Std.Proof.Math#multiply_one_right"
  @mul_comm :"Std.Proof.Math#multiply_comm"
  @mul_assoc :"Std.Proof.Math#multiply_assoc"
  @mul_left_comm :"Std.Proof.Math#multiply_left_comm"
  @mul_plus_left :"Std.Proof.Math#multiply_plus_left"
  @mul_plus_right :"Std.Proof.Math#multiply_plus_right"
  @mul_cong :"Std.Proof.Math#multiply_cong"

  @max_depth 32
  @max_terms 128

  @doc """
  Attempt to prove `expected` (`Equivalent(Nat, lhs, rhs)`) by commutative
  semiring normalization.
  """
  @spec solve(term(), Context.t(), Env.t()) :: {:ok, term()} | {:error, term()}
  def solve(expected, ctx, _env) do
    sig = Context.signature(ctx)

    with {:ok, lhs, rhs} <- extract_nat_equality(expected, ctx),
         :ok <- check_lemmas_available(sig, has_multiply?(lhs) or has_multiply?(rhs)) do
      {lhs_ast, atoms} = reify(lhs, %{}, 0)
      {rhs_ast, atoms} = reify(rhs, atoms, 0)
      atom_terms = Map.new(atoms, fn {term, id} -> {id, term} end)
      use_mul? = has_multiply?(lhs) or has_multiply?(rhs) or mult_in_scope?(sig)

      with {:ok, {lhs_poly, lhs_norm, lhs_proof}} <- normalize(lhs_ast, atom_terms, use_mul?),
           {:ok, {rhs_poly, rhs_norm, rhs_proof}} <- normalize(rhs_ast, atom_terms, use_mul?) do
        if lhs_poly == rhs_poly do
          {:ok, trans(lhs, lhs_norm, rhs, lhs_proof, sym(rhs, rhs_norm, rhs_proof))}
        else
          {:error, :ring_not_equal}
        end
      end
    end
  end

  # -- Goal extraction & lemma availability -----------------------------------

  defp extract_nat_equality(expected, ctx) do
    case unwrap_nat_eq(expected) do
      {:ok, _, _} = ok ->
        ok

      {:error, _} ->
        expected
        |> then(&Normalise.whnf(ctx, &1, delta: :certified, fuel: 256))
        |> unwrap_nat_eq()
    end
  end

  defp unwrap_nat_eq({:data, @eq, [_level, {:data, @nat, [], []}], [lhs, rhs]}), do: {:ok, lhs, rhs}
  defp unwrap_nat_eq({:data, @eq, [{:data, @nat, [], []}], [lhs, rhs]}), do: {:ok, lhs, rhs}
  defp unwrap_nat_eq(_), do: {:error, :ring_outside_fragment}

  defp check_lemmas_available(sig, needs_mul?) do
    additive = [@sym, @trans, @plus_zero_right, @plus_comm, @plus_assoc, @plus_left_comm, @plus_cong]

    multiplicative =
      if needs_mul?,
        do: [
          @mul_zero_right,
          @mul_one_right,
          @mul_comm,
          @mul_assoc,
          @mul_left_comm,
          @mul_plus_left,
          @mul_plus_right,
          @mul_cong
        ],
        else: []

    missing = Enum.reject(additive ++ multiplicative, &Map.has_key?(sig.defs, &1))

    if missing == [], do: :ok, else: {:error, {:ring_lemmas_not_in_scope, missing}}
  end

  defp mult_in_scope?(sig) do
    Enum.all?(
      [
        @mul_zero_right,
        @mul_one_right,
        @mul_comm,
        @mul_assoc,
        @mul_left_comm,
        @mul_plus_left,
        @mul_plus_right,
        @mul_cong
      ],
      &Map.has_key?(sig.defs, &1)
    )
  end

  defp has_multiply?({:app, {:app, {:global, @multiply}, _}, _}), do: true
  defp has_multiply?({:app, f, a}), do: has_multiply?(f) or has_multiply?(a)
  defp has_multiply?({:ctor, _, args}), do: Enum.any?(args, &has_multiply?/1)
  defp has_multiply?(_), do: false

  # -- Reification ------------------------------------------------------------

  defp reify(term, atoms, depth) when depth >= @max_depth, do: intern_atom(term, atoms)

  defp reify({:ctor, @zero, []}, atoms, _depth), do: {{:const, 0, {:ctor, @zero, []}}, atoms}
  defp reify({:nat_lit, n} = term, atoms, _depth) when is_integer(n) and n >= 0, do: {{:const, n, term}, atoms}

  defp reify({:ctor, @succ, [inner]} = term, atoms, depth) do
    case reify(inner, atoms, depth + 1) do
      {{:const, n, _}, atoms} ->
        {{:const, n + 1, term}, atoms}

      {inner_ast, atoms} ->
        # S(e) is definitionally `plus(S(Z), e)`.
        one = {:ctor, @succ, [{:ctor, @zero, []}]}
        {{:add, {:const, 1, one}, inner_ast, term}, atoms}
    end
  end

  defp reify({:app, {:app, {:global, @plus}, a}, b} = term, atoms, depth) do
    {a_ast, atoms} = reify(a, atoms, depth + 1)
    {b_ast, atoms} = reify(b, atoms, depth + 1)
    {{:add, a_ast, b_ast, term}, atoms}
  end

  defp reify({:app, {:app, {:global, @multiply}, a}, b} = term, atoms, depth) do
    {a_ast, atoms} = reify(a, atoms, depth + 1)
    {b_ast, atoms} = reify(b, atoms, depth + 1)
    {{:mul, a_ast, b_ast, term}, atoms}
  end

  defp reify(term, atoms, _depth), do: intern_atom(term, atoms)

  defp intern_atom(term, atoms) do
    case Map.fetch(atoms, term) do
      {:ok, id} ->
        {{:atom, id, term}, atoms}

      :error ->
        id = map_size(atoms)
        {{:atom, id, term}, Map.put(atoms, term, id)}
    end
  end

  # -- Normalization with proof reconstruction --------------------------------
  #
  # A canonical polynomial is a list of `{coeff :: pos_integer(), vars :: [non_neg_integer()]}`
  # sorted by `vars` (ascending; `[]` is the constant term and sorts first when
  # present, or actually let's sort `vars` with non-empty before `[]` or standard
  # Elixir term order: `[] < [0] < [0, 0] < [0, 1] < [1]`).
  #
  # Core term representation of a canonical polynomial:
  #   - `[]`         -> `Z`
  #   - `[m]`        -> `monomial_term(m)`
  #   - `[m | rest]` -> `plus(monomial_term(m), poly_term(rest))`
  #
  # Core term representation of a monomial `{c, vars}`:
  #   - `{c, []}`    -> `nat_term(c)`
  #   - `{1, vars}`  -> `vars_term(vars)` (when `not use_mul?`, only `c == 1` with `vars == [id]` or repeated atoms!)
  #   - `{c, vars}`  -> `multiply(nat_term(c), vars_term(vars))` (for `use_mul?` with `c >= 2`)
  #
  # Wait: to keep the additive-only fragment (`Std.Proof` without `Std.Proof.Math`)
  # working seamlessly, when `not use_mul?` we represent `{c, [id]}` as `c` copies
  # of `atom(id)` in the sum (a sorted multiset of atoms + optional constant)!
  # When `use_mul?`, we represent every non-constant monomial uniformly as
  # `multiply(nat_term(c), vars_term(vars))` (or `vars_term(vars)` when `c == 1`),
  # combining like monomials via `sym(multiply_plus_right(c1, c2, v))`!

  defp normalize(ast, atom_terms, false), do: norm_add_only(ast, atom_terms)
  defp normalize(ast, atom_terms, true), do: norm_semiring(ast, atom_terms)

  # ---------------------------------------------------------------------------
  # Additive-only fragment (`Std.Proof` without `Std.Proof.Math`):
  # Canonical form: `{sorted_atom_ids :: [non_neg_integer()], const :: non_neg_integer()}`
  # Core representation: right-associated sum of atoms, with `+ const` at the end
  # if `const > 0`, or `Z` if both empty and `const == 0`.
  # ---------------------------------------------------------------------------

  defp norm_add_only({:const, 0, orig}, _atoms), do: {:ok, {{[], 0}, zero(), refl(orig)}}
  defp norm_add_only({:const, n, orig}, _atoms), do: {:ok, {{[], n}, nat_term(n), refl(orig)}}
  defp norm_add_only({:atom, id, orig}, _atoms), do: {:ok, {{[id], 0}, orig, refl(orig)}}

  defp norm_add_only({:add, a, b, orig}, atoms) do
    with {:ok, {pa, ta, pf_a}} <- norm_add_only(a, atoms),
         {:ok, {pb, tb, pf_b}} <- norm_add_only(b, atoms),
         {:ok, {pc, tc, pf_merge}} <- merge_add_only(pa, ta, pb, tb, atoms) do
      # orig == plus(ta, tb) via plus_cong (for `S(e)` orig is definitionally `plus(1, e)`!)
      pf_cong = plus_cong(ast_orig(a), ta, ast_orig(b), tb, pf_a, pf_b)
      {:ok, {pc, tc, trans(orig, plus(ta, tb), tc, pf_cong, pf_merge)}}
    end
  end

  defp norm_add_only({:mul, _, _, _}, _atoms), do: {:error, :ring_lemmas_not_in_scope}

  defp merge_add_only({ids_a, ca}, ta, {ids_b, cb}, tb, atoms) do
    if length(ids_a) + length(ids_b) > @max_terms do
      {:error, :ring_term_limit_exceeded}
    else
      do_merge_add_only({ids_a, ca}, ta, {ids_b, cb}, tb, atoms)
    end
  end

  defp do_merge_add_only({[], 0}, _ta, pb, tb, _atoms), do: {:ok, {pb, tb, refl(tb)}}

  defp do_merge_add_only(pa, ta, {[], 0}, _tb, _atoms),
    do: {:ok, {pa, ta, app1(@plus_zero_right, ta)}}

  defp do_merge_add_only({[], ca}, _ta, {[], cb}, _tb, _atoms) do
    c = ca + cb
    {:ok, {{[], c}, nat_term(c), refl(nat_term(c))}}
  end

  defp do_merge_add_only({[], ca}, ta, {[hb | tb_ids], cb}, tb, atoms) do
    # plus(ca, plus(hb, rest)) -> plus(hb, plus(ca, rest))
    h_term = Map.fetch!(atoms, hb)

    if tb_ids == [] and cb == 0 do
      # plus(ca, hb) -> plus(hb, ca)
      res_term = plus(h_term, ta)
      {:ok, {{[hb], ca}, res_term, app2(@plus_comm, ta, h_term)}}
    else
      rest_poly = {tb_ids, cb}
      rest_term = add_only_term(rest_poly, atoms)
      # plus(ca, plus(hb, rest)) == plus(hb, plus(ca, rest))
      pf1 = app3(@plus_left_comm, ta, h_term, rest_term)

      with {:ok, {merged_poly, merged_term, pf_rec}} <- do_merge_add_only({[], ca}, ta, rest_poly, rest_term, atoms) do
        pf2 = plus_cong(h_term, h_term, plus(ta, rest_term), merged_term, refl(h_term), pf_rec)
        final_term = plus(h_term, merged_term)
        {m_ids, m_c} = merged_poly

        {:ok,
         {{[hb | m_ids], m_c}, final_term, trans(plus(ta, tb), plus(h_term, plus(ta, rest_term)), final_term, pf1, pf2)}}
      end
    end
  end

  defp do_merge_add_only({[ha | ta_ids], ca}, ta, pb, tb, atoms) do
    h_term = Map.fetch!(atoms, ha)

    if ta_ids == [] and ca == 0 do
      insert_atom_add_only(ha, h_term, pb, tb, atoms)
    else
      rest_poly = {ta_ids, ca}
      rest_term = add_only_term(rest_poly, atoms)
      # plus(plus(ha, rest), tb) == plus(ha, plus(rest, tb))
      pf1 = app3(@plus_assoc, h_term, rest_term, tb)

      with {:ok, {merged_poly, merged_term, pf_rec}} <- do_merge_add_only(rest_poly, rest_term, pb, tb, atoms),
           {:ok, {final_poly, final_term, pf_ins}} <- insert_atom_add_only(ha, h_term, merged_poly, merged_term, atoms) do
        pf2 = plus_cong(h_term, h_term, plus(rest_term, tb), merged_term, refl(h_term), pf_rec)
        mid1 = plus(h_term, plus(rest_term, tb))
        mid2 = plus(h_term, merged_term)

        {:ok,
         {final_poly, final_term,
          trans(plus(ta, tb), mid2, final_term, trans(plus(ta, tb), mid1, mid2, pf1, pf2), pf_ins)}}
      end
    end
  end

  defp insert_atom_add_only(id, id_term, {[], 0}, _tb, _atoms),
    do: {:ok, {{[id], 0}, id_term, app1(@plus_zero_right, id_term)}}

  defp insert_atom_add_only(id, id_term, {[], cb}, tb, _atoms),
    do: {:ok, {{[id], cb}, plus(id_term, tb), refl(plus(id_term, tb))}}

  defp insert_atom_add_only(id, id_term, {[hb | tb_ids] = b_ids, cb}, tb, atoms) do
    if id <= hb do
      {:ok, {{[id | b_ids], cb}, plus(id_term, tb), refl(plus(id_term, tb))}}
    else
      hb_term = Map.fetch!(atoms, hb)

      if tb_ids == [] and cb == 0 do
        res = plus(hb_term, id_term)
        {:ok, {{[hb, id], 0}, res, app2(@plus_comm, id_term, hb_term)}}
      else
        rest_poly = {tb_ids, cb}
        rest_term = add_only_term(rest_poly, atoms)
        pf1 = app3(@plus_left_comm, id_term, hb_term, rest_term)

        with {:ok, {{m_ids, m_c}, merged_term, pf_rec}} <-
               insert_atom_add_only(id, id_term, rest_poly, rest_term, atoms) do
          pf2 = plus_cong(hb_term, hb_term, plus(id_term, rest_term), merged_term, refl(hb_term), pf_rec)
          final_term = plus(hb_term, merged_term)
          mid = plus(hb_term, plus(id_term, rest_term))
          {:ok, {{[hb | m_ids], m_c}, final_term, trans(plus(id_term, tb), mid, final_term, pf1, pf2)}}
        end
      end
    end
  end

  defp add_only_term({[], 0}, _atoms), do: zero()
  defp add_only_term({[], c}, _atoms), do: nat_term(c)
  defp add_only_term({[id], 0}, atoms), do: Map.fetch!(atoms, id)
  defp add_only_term({[id], c}, atoms), do: plus(Map.fetch!(atoms, id), nat_term(c))
  defp add_only_term({[id | rest], c}, atoms), do: plus(Map.fetch!(atoms, id), add_only_term({rest, c}, atoms))

  # ---------------------------------------------------------------------------
  # Full commutative semiring (`Std.Proof` + `Std.Proof.Math`):
  # Canonical polynomial: `[{coeff :: pos_integer(), vars :: [non_neg_integer()]}]`
  # sorted strictly ascending by `vars` (`[]` < `[0]` < `[0, 0]` < `[0, 1]` < `[1]`).
  #
  # Core term of `{c, []}`: `nat_term(c)`
  # Core term of `{1, vars}`: `vars_term(vars)`
  # Core term of `{c, vars}` (c >= 2): `multiply(nat_term(c), vars_term(vars))`
  # ---------------------------------------------------------------------------

  defp norm_semiring({:const, 0, orig}, _atoms), do: {:ok, {[], zero(), refl(orig)}}
  defp norm_semiring({:const, n, orig}, _atoms), do: {:ok, {[{n, []}], nat_term(n), refl(orig)}}
  defp norm_semiring({:atom, id, orig}, _atoms), do: {:ok, {[{1, [id]}], orig, refl(orig)}}

  defp norm_semiring({:add, a, b, orig}, atoms) do
    with {:ok, {pa, ta, pf_a}} <- norm_semiring(a, atoms),
         {:ok, {pb, tb, pf_b}} <- norm_semiring(b, atoms),
         {:ok, {pc, tc, pf_merge}} <- poly_add(pa, ta, pb, tb, atoms) do
      pf_cong = plus_cong(ast_orig(a), ta, ast_orig(b), tb, pf_a, pf_b)
      {:ok, {pc, tc, trans(orig, plus(ta, tb), tc, pf_cong, pf_merge)}}
    end
  end

  defp norm_semiring({:mul, a, b, orig}, atoms) do
    with {:ok, {pa, ta, pf_a}} <- norm_semiring(a, atoms),
         {:ok, {pb, tb, pf_b}} <- norm_semiring(b, atoms),
         {:ok, {pc, tc, pf_mul}} <- poly_mul(pa, ta, pb, tb, atoms) do
      pf_cong = mul_cong(ast_orig(a), ta, ast_orig(b), tb, pf_a, pf_b)
      {:ok, {pc, tc, trans(orig, mul(ta, tb), tc, pf_cong, pf_mul)}}
    end
  end

  # -- Polynomial addition (sorted merge with like-term combination) ----------

  defp poly_add(pa, _ta, pb, _tb, _atoms) when length(pa) + length(pb) > @max_terms,
    do: {:error, :ring_term_limit_exceeded}

  defp poly_add([], _ta, pb, tb, _atoms), do: {:ok, {pb, tb, refl(tb)}}
  defp poly_add(pa, ta, [], _tb, _atoms), do: {:ok, {pa, ta, app1(@plus_zero_right, ta)}}

  defp poly_add([ma], ta, pb, tb, atoms), do: poly_insert_mono(ma, ta, pb, tb, atoms)

  defp poly_add([ma | ra], ta, pb, tb, atoms) do
    ma_t = mono_term(ma, atoms)
    ra_t = poly_term(ra, atoms)
    pf1 = app3(@plus_assoc, ma_t, ra_t, tb)

    with {:ok, {pm, tm, pf_rec}} <- poly_add(ra, ra_t, pb, tb, atoms),
         {:ok, {pf_poly, pf_t, pf_ins}} <- poly_insert_mono(ma, ma_t, pm, tm, atoms) do
      pf2 = plus_cong(ma_t, ma_t, plus(ra_t, tb), tm, refl(ma_t), pf_rec)
      mid1 = plus(ma_t, plus(ra_t, tb))
      mid2 = plus(ma_t, tm)
      {:ok, {pf_poly, pf_t, trans(plus(ta, tb), mid2, pf_t, trans(plus(ta, tb), mid1, mid2, pf1, pf2), pf_ins)}}
    end
  end

  defp poly_insert_mono(ma, ma_t, [], _tb, _atoms),
    do: {:ok, {[ma], ma_t, app1(@plus_zero_right, ma_t)}}

  defp poly_insert_mono({ca, va} = ma, ma_t, [{cb, vb} = mb | rb] = pb, tb, atoms) do
    cond do
      va < vb ->
        {:ok, {[ma | pb], plus(ma_t, tb), refl(plus(ma_t, tb))}}

      va == vb ->
        {mc, mc_t, pf_comb} = combine_like_monos(ca, cb, va, ma_t, mono_term(mb, atoms), atoms)

        if rb == [] do
          {:ok, {[mc], mc_t, pf_comb}}
        else
          mb_t = mono_term(mb, atoms)
          rb_t = poly_term(rb, atoms)
          # plus(ma, plus(mb, rb)) == plus(plus(ma, mb), rb) == plus(mc, rb)
          pf1 = sym(plus(plus(ma_t, mb_t), rb_t), plus(ma_t, tb), app3(@plus_assoc, ma_t, mb_t, rb_t))
          pf2 = plus_cong(plus(ma_t, mb_t), mc_t, rb_t, rb_t, pf_comb, refl(rb_t))
          final_t = plus(mc_t, rb_t)
          {:ok, {[mc | rb], final_t, trans(plus(ma_t, tb), plus(plus(ma_t, mb_t), rb_t), final_t, pf1, pf2)}}
        end

      true ->
        mb_t = mono_term(mb, atoms)

        if rb == [] do
          final_t = plus(mb_t, ma_t)
          {:ok, {[mb, ma], final_t, app2(@plus_comm, ma_t, mb_t)}}
        else
          rb_t = poly_term(rb, atoms)
          pf1 = app3(@plus_left_comm, ma_t, mb_t, rb_t)

          with {:ok, {pm, tm, pf_rec}} <- poly_insert_mono(ma, ma_t, rb, rb_t, atoms) do
            pf2 = plus_cong(mb_t, mb_t, plus(ma_t, rb_t), tm, refl(mb_t), pf_rec)
            final_t = plus(mb_t, tm)
            mid = plus(mb_t, plus(ma_t, rb_t))
            {:ok, {[mb | pm], final_t, trans(plus(ma_t, tb), mid, final_t, pf1, pf2)}}
          end
        end
    end
  end

  defp combine_like_monos(ca, cb, [], _ma_t, _mb_t, _atoms) do
    c = ca + cb
    {{c, []}, nat_term(c), refl(nat_term(c))}
  end

  defp combine_like_monos(ca, cb, vars, ma_t, mb_t, atoms) do
    v_t = vars_term(vars, atoms)
    c = ca + cb
    c_t = nat_term(c)
    mc_t = mul(c_t, v_t)

    # Lift `v_t` to `multiply(1, v_t)` if ca == 1 or cb == 1:
    # `multiply(S(Z), v) = plus(v, multiply(Z, v)) = plus(v, Z)` -> sym(plus_zero_right(v))!
    {la_t, pf_la} = lift_unit_coeff(ca, v_t, ma_t)
    {lb_t, pf_lb} = lift_unit_coeff(cb, v_t, mb_t)
    pf_lift = plus_cong(ma_t, la_t, mb_t, lb_t, pf_la, pf_lb)

    # plus(mul(ca, v), mul(cb, v)) == mul(plus(ca, cb), v) == mul(c, v) (defeq!)
    pf_dist =
      sym(
        mul(plus(nat_term(ca), nat_term(cb)), v_t),
        plus(la_t, lb_t),
        app3(@mul_plus_right, nat_term(ca), nat_term(cb), v_t)
      )

    {{c, vars}, mc_t, trans(plus(ma_t, mb_t), plus(la_t, lb_t), mc_t, pf_lift, pf_dist)}
  end

  defp lift_unit_coeff(1, v_t, _ma_t) do
    one_v = mul(nat_term(1), v_t)
    # mul(1, v) = plus(v, Z) == v by plus_zero_right(v), so v == mul(1, v) by sym!
    {one_v, sym(one_v, v_t, app1(@plus_zero_right, v_t))}
  end

  defp lift_unit_coeff(_c, _v_t, ma_t), do: {ma_t, refl(ma_t)}

  # -- Polynomial multiplication (distributive expansion + monomial product) --

  defp poly_mul([], _ta, _pb, _tb, _atoms), do: {:ok, {[], zero(), refl(zero())}}
  defp poly_mul(_pa, ta, [], _tb, _atoms), do: {:ok, {[], zero(), app1(@mul_zero_right, ta)}}

  defp poly_mul([ma], ta, pb, tb, atoms), do: mono_mul_poly(ma, ta, pb, tb, atoms)

  defp poly_mul([ma | ra], ta, pb, tb, atoms) do
    ma_t = mono_term(ma, atoms)
    ra_t = poly_term(ra, atoms)
    # mul(plus(ma, ra), tb) == plus(mul(ma, tb), mul(ra, tb))
    pf1 = app3(@mul_plus_right, ma_t, ra_t, tb)

    with {:ok, {p1, t1, pf_left}} <- mono_mul_poly(ma, ma_t, pb, tb, atoms),
         {:ok, {p2, t2, pf_right}} <- poly_mul(ra, ra_t, pb, tb, atoms),
         {:ok, {p_sum, t_sum, pf_sum}} <- poly_add(p1, t1, p2, t2, atoms) do
      pf2 = plus_cong(mul(ma_t, tb), t1, mul(ra_t, tb), t2, pf_left, pf_right)
      mid1 = plus(mul(ma_t, tb), mul(ra_t, tb))
      mid2 = plus(t1, t2)
      {:ok, {p_sum, t_sum, trans(mul(ta, tb), mid2, t_sum, trans(mul(ta, tb), mid1, mid2, pf1, pf2), pf_sum)}}
    end
  end

  defp mono_mul_poly(ma, ma_t, [mb], mb_t, atoms) do
    {mc, mc_t, pf} = mono_mul_mono(ma, ma_t, mb, mb_t, atoms)
    {:ok, {[mc], mc_t, pf}}
  end

  defp mono_mul_poly(ma, ma_t, [mb | rb], tb, atoms) do
    mb_t = mono_term(mb, atoms)
    rb_t = poly_term(rb, atoms)
    # mul(ma, plus(mb, rb)) == plus(mul(ma, mb), mul(ma, rb))
    pf1 = app3(@mul_plus_left, ma_t, mb_t, rb_t)
    {mc, mc_t, pf_left} = mono_mul_mono(ma, ma_t, mb, mb_t, atoms)

    with {:ok, {p2, t2, pf_right}} <- mono_mul_poly(ma, ma_t, rb, rb_t, atoms),
         {:ok, {p_sum, t_sum, pf_sum}} <- poly_insert_mono(mc, mc_t, p2, t2, atoms) do
      pf2 = plus_cong(mul(ma_t, mb_t), mc_t, mul(ma_t, rb_t), t2, pf_left, pf_right)
      mid1 = plus(mul(ma_t, mb_t), mul(ma_t, rb_t))
      mid2 = plus(mc_t, t2)
      {:ok, {p_sum, t_sum, trans(mul(ma_t, tb), mid2, t_sum, trans(mul(ma_t, tb), mid1, mid2, pf1, pf2), pf_sum)}}
    end
  end

  defp mono_mul_mono({ca, []}, _ma_t, {cb, []}, _mb_t, _atoms) do
    c = ca * cb
    {{c, []}, nat_term(c), refl(nat_term(c))}
  end

  defp mono_mul_mono({1, []}, _ma_t, mb, mb_t, _atoms) do
    # mul(1, mb) = plus(mb, Z) == mb by plus_zero_right(mb)
    {mb, mb_t, app1(@plus_zero_right, mb_t)}
  end

  defp mono_mul_mono(ma, ma_t, {1, []}, _mb_t, _atoms) do
    {ma, ma_t, app1(@mul_one_right, ma_t)}
  end

  defp mono_mul_mono({ca, []}, ca_t, {1, vb}, vb_t, _atoms) do
    {{ca, vb}, mul(ca_t, vb_t), refl(mul(ca_t, vb_t))}
  end

  defp mono_mul_mono({ca, []}, ca_t, {cb, vb}, _mb_t, atoms) do
    vb_t = vars_term(vb, atoms)
    cb_t = nat_term(cb)
    c = ca * cb
    c_t = nat_term(c)
    # mul(ca, mul(cb, vb)) == mul(mul(ca, cb), vb) == mul(c, vb)
    pf = sym(mul(mul(ca_t, cb_t), vb_t), mul(ca_t, mul(cb_t, vb_t)), app3(@mul_assoc, ca_t, cb_t, vb_t))
    {{c, vb}, mul(c_t, vb_t), pf}
  end

  defp mono_mul_mono({_, _} = ma, ma_t, {_cb, []} = mb, cb_t, atoms) do
    pf_comm = app2(@mul_comm, ma_t, cb_t)
    {mc, mc_t, pf_rest} = mono_mul_mono(mb, cb_t, ma, ma_t, atoms)
    {mc, mc_t, trans(mul(ma_t, cb_t), mul(cb_t, ma_t), mc_t, pf_comm, pf_rest)}
  end

  defp mono_mul_mono({1, va}, va_t, {1, vb}, vb_t, atoms) do
    {vc, vc_t, pf} = merge_vars(va, va_t, vb, vb_t, atoms)
    {{1, vc}, vc_t, pf}
  end

  defp mono_mul_mono({1, va}, va_t, {cb, vb}, _mb_t, atoms) do
    cb_t = nat_term(cb)
    vb_t = vars_term(vb, atoms)
    # mul(va, mul(cb, vb)) == mul(cb, mul(va, vb)) == mul(cb, vc)
    pf1 = app3(@mul_left_comm, va_t, cb_t, vb_t)
    {vc, vc_t, pf_v} = merge_vars(va, va_t, vb, vb_t, atoms)
    pf2 = mul_cong(cb_t, cb_t, mul(va_t, vb_t), vc_t, refl(cb_t), pf_v)
    final_t = mul(cb_t, vc_t)
    {{cb, vc}, final_t, trans(mul(va_t, mul(cb_t, vb_t)), mul(cb_t, mul(va_t, vb_t)), final_t, pf1, pf2)}
  end

  defp mono_mul_mono({ca, va}, _ma_t, {1, vb}, vb_t, atoms) do
    ca_t = nat_term(ca)
    va_t = vars_term(va, atoms)
    # mul(mul(ca, va), vb) == mul(ca, mul(va, vb)) == mul(ca, vc)
    pf1 = app3(@mul_assoc, ca_t, va_t, vb_t)
    {vc, vc_t, pf_v} = merge_vars(va, va_t, vb, vb_t, atoms)
    pf2 = mul_cong(ca_t, ca_t, mul(va_t, vb_t), vc_t, refl(ca_t), pf_v)
    final_t = mul(ca_t, vc_t)
    {{ca, vc}, final_t, trans(mul(mul(ca_t, va_t), vb_t), mul(ca_t, mul(va_t, vb_t)), final_t, pf1, pf2)}
  end

  defp mono_mul_mono({ca, va}, ma_t, {cb, vb}, mb_t, atoms) do
    ca_t = nat_term(ca)
    va_t = vars_term(va, atoms)
    cb_t = nat_term(cb)
    vb_t = vars_term(vb, atoms)
    c = ca * cb
    c_t = nat_term(c)

    # mul(mul(ca, va), mul(cb, vb))
    #   == mul(ca, mul(va, mul(cb, vb)))              [mul_assoc]
    #   == mul(ca, mul(cb, mul(va, vb)))              [mul_cong(refl, mul_left_comm)]
    #   == mul(mul(ca, cb), mul(va, vb))              [sym(mul_assoc)]
    #   == mul(c, vc)                                 [mul_cong(refl, pf_v)]
    m1 = mul(ca_t, mul(va_t, mb_t))
    m2 = mul(ca_t, mul(cb_t, mul(va_t, vb_t)))
    m3 = mul(mul(ca_t, cb_t), mul(va_t, vb_t))

    pf1 = app3(@mul_assoc, ca_t, va_t, mb_t)

    pf2 =
      mul_cong(
        ca_t,
        ca_t,
        mul(va_t, mb_t),
        mul(cb_t, mul(va_t, vb_t)),
        refl(ca_t),
        app3(@mul_left_comm, va_t, cb_t, vb_t)
      )

    pf3 = sym(m3, m2, app3(@mul_assoc, ca_t, cb_t, mul(va_t, vb_t)))
    {vc, vc_t, pf_v} = merge_vars(va, va_t, vb, vb_t, atoms)
    final_t = mul(c_t, vc_t)
    pf4 = mul_cong(mul(ca_t, cb_t), c_t, mul(va_t, vb_t), vc_t, refl(c_t), pf_v)

    pf12 = trans(mul(ma_t, mb_t), m1, m2, pf1, pf2)
    pf123 = trans(mul(ma_t, mb_t), m2, m3, pf12, pf3)
    {{c, vc}, final_t, trans(mul(ma_t, mb_t), m3, final_t, pf123, pf4)}
  end

  # -- Variable-product merge (sorted right-associated multiplication) --------

  defp merge_vars([ha], ha_t, vb, vb_t, atoms), do: insert_var(ha, ha_t, vb, vb_t, atoms)

  defp merge_vars([ha | ra], ta, vb, vb_t, atoms) do
    ha_t = Map.fetch!(atoms, ha)
    ra_t = vars_term(ra, atoms)
    pf1 = app3(@mul_assoc, ha_t, ra_t, vb_t)
    {vm, vm_t, pf_rec} = merge_vars(ra, ra_t, vb, vb_t, atoms)
    pf2 = mul_cong(ha_t, ha_t, mul(ra_t, vb_t), vm_t, refl(ha_t), pf_rec)
    {vf, vf_t, pf_ins} = insert_var(ha, ha_t, vm, vm_t, atoms)
    mid1 = mul(ha_t, mul(ra_t, vb_t))
    mid2 = mul(ha_t, vm_t)
    {vf, vf_t, trans(mul(ta, vb_t), mid2, vf_t, trans(mul(ta, vb_t), mid1, mid2, pf1, pf2), pf_ins)}
  end

  defp insert_var(id, id_t, [hb | rb] = vb, vb_t, atoms) do
    if id <= hb do
      {[id | vb], mul(id_t, vb_t), refl(mul(id_t, vb_t))}
    else
      hb_t = Map.fetch!(atoms, hb)

      if rb == [] do
        final_t = mul(hb_t, id_t)
        {[hb, id], final_t, app2(@mul_comm, id_t, hb_t)}
      else
        rb_t = vars_term(rb, atoms)
        pf1 = app3(@mul_left_comm, id_t, hb_t, rb_t)
        {vm, vm_t, pf_rec} = insert_var(id, id_t, rb, rb_t, atoms)
        pf2 = mul_cong(hb_t, hb_t, mul(id_t, rb_t), vm_t, refl(hb_t), pf_rec)
        final_t = mul(hb_t, vm_t)
        mid = mul(hb_t, mul(id_t, rb_t))
        {[hb | vm], final_t, trans(mul(id_t, vb_t), mid, final_t, pf1, pf2)}
      end
    end
  end

  # -- Core term builders -----------------------------------------------------

  defp poly_term([], _atoms), do: zero()
  defp poly_term([m], atoms), do: mono_term(m, atoms)
  defp poly_term([m | rest], atoms), do: plus(mono_term(m, atoms), poly_term(rest, atoms))

  defp mono_term({c, []}, _atoms), do: nat_term(c)
  defp mono_term({1, vars}, atoms), do: vars_term(vars, atoms)
  defp mono_term({c, vars}, atoms), do: mul(nat_term(c), vars_term(vars, atoms))

  defp vars_term([id], atoms), do: Map.fetch!(atoms, id)
  defp vars_term([id | rest], atoms), do: mul(Map.fetch!(atoms, id), vars_term(rest, atoms))

  defp ast_orig({:const, _, orig}), do: orig
  defp ast_orig({:atom, _, orig}), do: orig
  defp ast_orig({:add, _, _, orig}), do: orig
  defp ast_orig({:mul, _, _, orig}), do: orig

  defp zero, do: {:ctor, @zero, []}
  defp nat_term(0), do: zero()
  defp nat_term(n), do: {:nat_lit, n}
  defp nat_type, do: {:data, @nat, [], []}
  defp level_zero, do: {:level_value, UniverseLevel.zero()}

  defp plus(a, b), do: {:app, {:app, {:global, @plus}, a}, b}
  defp mul(a, b), do: {:app, {:app, {:global, @multiply}, a}, b}

  defp refl(x), do: {:ctor, @refl, [x]}

  defp sym(x, y, p), do: app_spine({:global, @sym}, [level_zero(), nat_type(), x, y, p])
  defp trans(x, y, z, p, q), do: app_spine({:global, @trans}, [level_zero(), nat_type(), x, y, z, p, q])

  defp plus_cong(a1, a2, b1, b2, p, q), do: app_spine({:global, @plus_cong}, [a1, a2, b1, b2, p, q])
  defp mul_cong(a1, a2, b1, b2, p, q), do: app_spine({:global, @mul_cong}, [a1, a2, b1, b2, p, q])

  defp app1(name, a), do: {:app, {:global, name}, a}
  defp app2(name, a, b), do: {:app, {:app, {:global, name}, a}, b}
  defp app3(name, a, b, c), do: {:app, {:app, {:app, {:global, name}, a}, b}, c}
  defp app_spine(head, args), do: Enum.reduce(args, head, fn arg, acc -> {:app, acc, arg} end)
end
