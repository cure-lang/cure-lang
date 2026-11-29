------------------------------------------------------------------------
-- M10 (G3): Erlang Abstract-Form lowering and BEAM runtime refinement.
--
-- Formalises the emitted Erlang abstract-form subset of
-- `lib/cure/elab/emit.ex`:
--   * nullary constructors lower to bare Erlang atoms (`:Zero`, `:True`)
--   * n-ary constructors lower to tagged Erlang tuples (`{:Succ, X}`)
--   * lambdas lower to single-argument Erlang closures (`fun(X) -> ... end`)
--   * applications lower to Erlang function application (`F(Arg)`)
--   * lets lower to sequential variable binding (`X = V, Body`)
--   * `case` lowers to Erlang `case` with atom patterns for arity-0
--     branches and tagged tuple patterns for arity-(n+1) branches.
--
-- UNIVERSAL THEOREM PROVED (zero postulates):
--   `lower-refines`: for EVERY erased term `e`, environment `env`,
--   fuel `n`, and value `v`:
--     `eval-erased n env e ≡ edone v`
--     → `eval-erl n (lower-env env) (lower e) ≡ erl-done (lower-val v)`.
--
-- EXPLICIT BEAM TRUST BOUNDARY (per `proof/PLAN.md` §15):
--   This proves semantic refinement down to Erlang abstract forms
--   (`ErlExpr`). Compilation from Erlang abstract forms to `.beam`
--   bytecode via OTP `:compile.forms/2` and execution on the BEAM VM
--   remain the explicit external compiler/runtime TCB, cross-checked
--   end-to-end by `test/cure/elab/g3_beam_lowering_refinement_test.exs`.
------------------------------------------------------------------------
module Core.BeamLowering where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; reverse; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
import Data.Nat.Properties as Nat
open import Data.Product using (_×_; _,_)
open import Data.String.Properties using (_≟_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)

open import Core.Syntax using (Name)
open import Core.TypedErasure
  using ( ErasedTerm; e-var; e-atom; e-lam; e-let; e-app; e-ctor; e-case
        ; ErasedBranch
        ; ErasedVal; ev-atom; ev-lam; ev-ctor
        ; EResult; edone; estop; edone-inj; edone≠estop
        ; elookup; find-ebranch
        ; eval-erased; apply-erased; spine-erased; case-erased )

------------------------------------------------------------------------
-- 1. Erlang Abstract-Form subset (`ErlExpr`, `ErlPat`, `ErlVal`).
------------------------------------------------------------------------

data ErlPat : Set where
  pat-atom  : Name → ErlPat
  pat-tuple : Name → ℕ → ErlPat

mutual
  data ErlExpr : Set where
    erl-var   : ℕ → ErlExpr
    erl-atom  : Name → ErlExpr
    erl-tuple : Name → List ErlExpr → ErlExpr
    erl-fun   : ErlExpr → ErlExpr
    erl-let   : ErlExpr → ErlExpr → ErlExpr
    erl-app   : ErlExpr → ErlExpr → ErlExpr
    erl-case  : ErlExpr → List ErlBranch → ErlExpr

  ErlBranch : Set
  ErlBranch = ErlPat × ErlExpr

data ErlVal : Set where
  erl-v-atom  : Name → ErlVal
  erl-v-tuple : Name → List ErlVal → ErlVal
  erl-v-fun   : List ErlVal → ErlExpr → ErlVal

data ErlFailure : Set where
  erlf-exhausted     : ErlFailure
  erlf-unbound       : ErlFailure
  erlf-badfun        : ErlFailure
  erlf-case-clause   : ErlFailure

data ErlResult (A : Set) : Set where
  erl-done : A → ErlResult A
  erl-stop : ErlFailure → ErlResult A

------------------------------------------------------------------------
-- 2. Operational semantics of the Erlang Abstract-Form subset.
------------------------------------------------------------------------

erl-lookup : List ErlVal → ℕ → Maybe ErlVal
erl-lookup [] _ = nothing
erl-lookup (v ∷ _) zero = just v
erl-lookup (_ ∷ vs) (suc k) = erl-lookup vs k

match-erl-clause : ErlVal → List ErlBranch → Maybe (List ErlVal × ErlExpr)
match-erl-clause _ [] = nothing
match-erl-clause (erl-v-atom tag) ((pat-atom cn , body) ∷ rest) with tag ≟ cn
... | yes _ = just ([] , body)
... | no _  = match-erl-clause (erl-v-atom tag) rest
match-erl-clause (erl-v-atom tag) ((pat-tuple _ _ , _) ∷ rest) =
  match-erl-clause (erl-v-atom tag) rest
match-erl-clause (erl-v-tuple tag vs) ((pat-tuple cn ar , body) ∷ rest) with tag ≟ cn
... | no _ = match-erl-clause (erl-v-tuple tag vs) rest
... | yes _ with length vs Nat.≟ ar
...   | yes _ = just (vs , body)
...   | no _  = match-erl-clause (erl-v-tuple tag vs) rest
match-erl-clause (erl-v-tuple tag vs) ((pat-atom _ , _) ∷ rest) =
  match-erl-clause (erl-v-tuple tag vs) rest
match-erl-clause (erl-v-fun _ _) _ = nothing

mutual
  eval-erl : ℕ → List ErlVal → ErlExpr → ErlResult ErlVal
  eval-erl zero _ _ = erl-stop erlf-exhausted
  eval-erl (suc fuel) env (erl-var k) with erl-lookup env k
  ... | nothing = erl-stop erlf-unbound
  ... | just v  = erl-done v
  eval-erl (suc fuel) env (erl-atom a) = erl-done (erl-v-atom a)
  eval-erl (suc fuel) env (erl-tuple tag args) with eval-erl-list fuel env args
  ... | erl-stop f = erl-stop f
  ... | erl-done vs = erl-done (erl-v-tuple tag vs)
  eval-erl (suc fuel) env (erl-fun body) = erl-done (erl-v-fun env body)
  eval-erl (suc fuel) env (erl-let val body) with eval-erl fuel env val
  ... | erl-stop f = erl-stop f
  ... | erl-done v = eval-erl fuel (v ∷ env) body
  eval-erl (suc fuel) env (erl-app fn arg) with eval-erl fuel env fn
  ... | erl-stop f = erl-stop f
  ... | erl-done vf with eval-erl fuel env arg
  ... | erl-stop f = erl-stop f
  ... | erl-done va = apply-erl fuel vf va
  eval-erl (suc fuel) env (erl-case scrut brs) with eval-erl fuel env scrut
  ... | erl-stop f = erl-stop f
  ... | erl-done sv = case-erl fuel env brs sv

  apply-erl : ℕ → ErlVal → ErlVal → ErlResult ErlVal
  apply-erl zero _ _ = erl-stop erlf-exhausted
  apply-erl (suc fuel) (erl-v-fun cenv body) arg = eval-erl fuel (arg ∷ cenv) body
  apply-erl (suc fuel) _ _ = erl-stop erlf-badfun

  eval-erl-list : ℕ → List ErlVal → List ErlExpr → ErlResult (List ErlVal)
  eval-erl-list zero _ _ = erl-stop erlf-exhausted
  eval-erl-list (suc fuel) env [] = erl-done []
  eval-erl-list (suc fuel) env (e ∷ es) with eval-erl fuel env e
  ... | erl-stop f = erl-stop f
  ... | erl-done v with eval-erl-list fuel env es
  ... | erl-stop f = erl-stop f
  ... | erl-done vs = erl-done (v ∷ vs)

  case-erl : ℕ → List ErlVal → List ErlBranch → ErlVal → ErlResult ErlVal
  case-erl zero _ _ _ = erl-stop erlf-exhausted
  case-erl (suc fuel) env brs sv with match-erl-clause sv brs
  ... | nothing = erl-stop erlf-case-clause
  ... | just (bound , body) = eval-erl fuel (reverse bound ++ env) body

------------------------------------------------------------------------
-- 3. Lowering from `ErasedTerm` / `ErasedVal` to Erlang Abstract Forms
--    (matching `lib/cure/elab/emit.ex`).
------------------------------------------------------------------------

lower-pat : Name → ℕ → ErlPat
lower-pat cn zero = pat-atom cn
lower-pat cn (suc ar) = pat-tuple cn (suc ar)

mutual
  lower : ErasedTerm → ErlExpr
  lower (e-var k) = erl-var k
  lower (e-atom a) = erl-atom a
  lower (e-lam body) = erl-fun (lower body)
  lower (e-let val body) = erl-let (lower val) (lower body)
  lower (e-app fn arg) = erl-app (lower fn) (lower arg)
  lower (e-ctor cname []) = erl-atom cname
  lower (e-ctor cname (a ∷ as)) = erl-tuple cname (lower a ∷ lower-list as)
  lower (e-case scrut brs) = erl-case (lower scrut) (lower-branches brs)

  lower-list : List ErasedTerm → List ErlExpr
  lower-list [] = []
  lower-list (e ∷ es) = lower e ∷ lower-list es

  lower-branches : List ErasedBranch → List ErlBranch
  lower-branches [] = []
  lower-branches ((cn , ar , body) ∷ bs) = (lower-pat cn ar , lower body) ∷ lower-branches bs

mutual
  lower-val : ErasedVal → ErlVal
  lower-val (ev-atom a) = erl-v-atom a
  lower-val (ev-lam env body) = erl-v-fun (lower-env env) (lower body)
  lower-val (ev-ctor cname []) = erl-v-atom cname
  lower-val (ev-ctor cname (v ∷ vs)) = erl-v-tuple cname (lower-val v ∷ lower-env vs)

  lower-env : List ErasedVal → List ErlVal
  lower-env [] = []
  lower-env (v ∷ vs) = lower-val v ∷ lower-env vs

------------------------------------------------------------------------
-- 4. Structural lemmas for lowering.
------------------------------------------------------------------------

lower-env-lookup : ∀ env k v
  → elookup env k ≡ just v
  → erl-lookup (lower-env env) k ≡ just (lower-val v)
lower-env-lookup [] k v ()
lower-env-lookup (x ∷ xs) zero v refl = refl
lower-env-lookup (x ∷ xs) (suc k) v eq = lower-env-lookup xs k v eq

lower-env-length : ∀ vs → length (lower-env vs) ≡ length vs
lower-env-length [] = refl
lower-env-length (v ∷ vs) = cong suc (lower-env-length vs)

lower-env-++ : ∀ xs ys → lower-env (xs ++ ys) ≡ lower-env xs ++ lower-env ys
lower-env-++ [] ys = refl
lower-env-++ (x ∷ xs) ys = cong (lower-val x ∷_) (lower-env-++ xs ys)

lower-env-reverse : ∀ xs → lower-env (reverse xs) ≡ reverse (lower-env xs)
lower-env-reverse xs = go xs []
  where
    go : ∀ as acc
      → lower-env (Data.List.foldl (λ a x → x ∷ a) acc as)
        ≡ Data.List.foldl (λ a x → x ∷ a) (lower-env acc) (lower-env as)
    go [] acc = refl
    go (a ∷ as) acc = go as (a ∷ acc)

match-nullary-refines : ∀ cname brs body
  → find-ebranch cname brs ≡ just (cname , zero , body)
  → match-erl-clause (erl-v-atom cname) (lower-branches brs) ≡ just ([] , lower body)
match-nullary-refines cname [] body ()
match-nullary-refines cname ((c , zero , b) ∷ rest) body eq with cname ≟ c
... | yes _ with eq
...   | refl = refl
match-nullary-refines cname ((c , zero , b) ∷ rest) body eq | no _ =
  match-nullary-refines cname rest body eq
match-nullary-refines cname ((c , suc ar , b) ∷ rest) body eq with cname ≟ c
... | yes _ with eq
...   | ()
match-nullary-refines cname ((c , suc ar , b) ∷ rest) body eq | no _ =
  match-nullary-refines cname rest body eq

match-nary-refines : ∀ cname v vs brs ar body
  → find-ebranch cname brs ≡ just (cname , suc ar , body)
  → length (v ∷ vs) ≡ suc ar
  → match-erl-clause (erl-v-tuple cname (lower-val v ∷ lower-env vs)) (lower-branches brs)
    ≡ just ((lower-val v ∷ lower-env vs) , lower body)
match-nary-refines cname v vs [] ar body () _
match-nary-refines cname v vs ((c , zero , b) ∷ rest) ar body eq len with cname ≟ c
... | yes _ with eq
...   | ()
match-nary-refines cname v vs ((c , zero , b) ∷ rest) ar body eq len | no _ =
  match-nary-refines cname v vs rest ar body eq len
match-nary-refines cname v vs ((c , suc ar' , b) ∷ rest) ar body eq len with cname ≟ c
... | yes _ with eq
...   | refl with suc (length (lower-env vs)) Nat.≟ suc ar
...     | yes _ = refl
...     | no neq = ⊥-elim (neq (trans (cong suc (lower-env-length vs)) len))
match-nary-refines cname v vs ((c , suc ar' , b) ∷ rest) ar body eq len | no _ =
  match-nary-refines cname v vs rest ar body eq len

------------------------------------------------------------------------
-- 5. G3 Universal Lowering Refinement Theorem (zero postulates).
------------------------------------------------------------------------

mutual
  lower-refines : ∀ fuel env term v
    → eval-erased fuel env term ≡ edone v
    → eval-erl fuel (lower-env env) (lower term) ≡ erl-done (lower-val v)
  lower-refines zero env term v eq = ⊥-elim (edone≠estop (sym eq))
  lower-refines (suc fuel) env (e-var k) v eq with elookup env k in found
  ... | nothing = ⊥-elim (edone≠estop (sym eq))
  ... | just val with edone-inj eq
  ...   | refl rewrite lower-env-lookup env k val found = refl
  lower-refines (suc fuel) env (e-atom a) v eq with edone-inj eq
  ... | refl = refl
  lower-refines (suc fuel) env (e-lam body) v eq with edone-inj eq
  ... | refl = refl
  lower-refines (suc fuel) env (e-let val body) v eq with eval-erased fuel env val in ev
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone av rewrite lower-refines fuel env val av ev =
    lower-refines fuel (av ∷ env) body v eq
  lower-refines (suc fuel) env (e-app fn arg) v eq with eval-erased fuel env fn in ef
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone vf with eval-erased fuel env arg in ea
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone va
    rewrite lower-refines fuel env fn vf ef
          | lower-refines fuel env arg va ea =
    apply-lower-refines fuel vf va v eq
  lower-refines (suc fuel) env (e-ctor cname []) v eq with fuel
  ... | zero = ⊥-elim (edone≠estop (sym eq))
  ... | suc f with edone-inj eq
  ...   | refl = refl
  lower-refines (suc fuel) env (e-ctor cname (a ∷ as)) v eq
    with spine-erased fuel env (a ∷ as) in esp
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone [] with fuel
  ...   | zero = ⊥-elim (edone≠estop (sym esp))
  ...   | suc f with eval-erased f env a
  ...     | estop _ = ⊥-elim (edone≠estop (sym esp))
  ...     | edone _ with spine-erased f env as
  ...       | estop _ = ⊥-elim (edone≠estop (sym esp))
  ...       | edone _ = ⊥-elim (helper esp)
            where
              helper : ∀ {x : ErasedVal} {xs : List ErasedVal} → edone (x ∷ xs) ≡ edone [] → ⊥
              helper ()
  lower-refines (suc fuel) env (e-ctor cname (a ∷ as)) v eq | edone (vh ∷ vt)
    with edone-inj eq
  ... | refl rewrite spine-lower-refines fuel env (a ∷ as) (vh ∷ vt) esp = refl
  lower-refines (suc fuel) env (e-case scrut brs) v eq with eval-erased fuel env scrut in esc
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone sv rewrite lower-refines fuel env scrut sv esc =
    case-lower-refines fuel env brs sv v eq

  apply-lower-refines : ∀ fuel vf va v
    → apply-erased fuel vf va ≡ edone v
    → apply-erl fuel (lower-val vf) (lower-val va) ≡ erl-done (lower-val v)
  apply-lower-refines zero _ _ _ eq = ⊥-elim (edone≠estop (sym eq))
  apply-lower-refines (suc fuel) (ev-lam cenv body) va v eq =
    lower-refines fuel (va ∷ cenv) body v eq
  apply-lower-refines (suc fuel) (ev-atom _) _ _ eq = ⊥-elim (edone≠estop (sym eq))
  apply-lower-refines (suc fuel) (ev-ctor _ _) _ _ eq = ⊥-elim (edone≠estop (sym eq))

  spine-lower-refines : ∀ fuel env ts vs
    → spine-erased fuel env ts ≡ edone vs
    → eval-erl-list fuel (lower-env env) (lower-list ts) ≡ erl-done (lower-env vs)
  spine-lower-refines zero _ _ _ eq = ⊥-elim (edone≠estop (sym eq))
  spine-lower-refines (suc fuel) env [] vs eq with edone-inj eq
  ... | refl = refl
  spine-lower-refines (suc fuel) env (t ∷ ts) vs eq with eval-erased fuel env t in eh
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone vh with spine-erased fuel env ts in et
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone vt with edone-inj eq
  ...   | refl
    rewrite lower-refines fuel env t vh eh
          | spine-lower-refines fuel env ts vt et = refl

  case-lower-refines : ∀ fuel env brs sv v
    → case-erased fuel env brs sv ≡ edone v
    → case-erl fuel (lower-env env) (lower-branches brs) (lower-val sv) ≡ erl-done (lower-val v)
  case-lower-refines zero _ _ _ _ eq = ⊥-elim (edone≠estop (sym eq))
  case-lower-refines (suc fuel) env brs (ev-ctor cname []) v eq
    with find-ebranch cname brs in found
  ... | nothing = ⊥-elim (edone≠estop (sym eq))
  ... | just (cn , ar , body) with cname ≟ cn
  ... | no _ = ⊥-elim (edone≠estop (sym eq))
  ... | yes refl with zero Nat.≟ ar
  ... | no _ = ⊥-elim (edone≠estop (sym eq))
  ... | yes refl rewrite match-nullary-refines cname brs body found =
    lower-refines fuel env body v eq
  case-lower-refines (suc fuel) env brs (ev-ctor cname (vh ∷ vt)) v eq
    with find-ebranch cname brs in found
  ... | nothing = ⊥-elim (edone≠estop (sym eq))
  ... | just (cn , zero , body) with cname ≟ cn
  ... | no _ = ⊥-elim (edone≠estop (sym eq))
  ... | yes refl = ⊥-elim (edone≠estop (sym eq))
  case-lower-refines (suc fuel) env brs (ev-ctor cname (vh ∷ vt)) v eq
    | just (cn , suc ar , body) with cname ≟ cn
  ... | no _ = ⊥-elim (edone≠estop (sym eq))
  ... | yes refl with suc (length vt) Nat.≟ suc ar
  ... | no _ = ⊥-elim (edone≠estop (sym eq))
  ... | yes len
    rewrite match-nary-refines cname vh vt brs ar body found len
          | sym (lower-env-reverse (vh ∷ vt))
          | sym (lower-env-++ (reverse (vh ∷ vt)) env) =
    lower-refines fuel (reverse (vh ∷ vt) ++ env) body v eq
  case-lower-refines (suc fuel) _ _ (ev-atom _) _ eq = ⊥-elim (edone≠estop (sym eq))
  case-lower-refines (suc fuel) _ _ (ev-lam _ _) _ eq = ⊥-elim (edone≠estop (sym eq))
