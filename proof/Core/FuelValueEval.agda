------------------------------------------------------------------------
-- M4b: Fuel-indexed value-only evaluator and `unbound` impossibility.
--
-- `Core.ClosureEval.run-config` returns `Result (Σ Value (Evaluates ...))`,
-- which forces `with lookup-value env k in found` in the variable clause;
-- that `in found` makes the clause irreducible at abstract de Bruijn
-- indices (see `proof/PLAN.md` §9 and `proof/M4B-PLAN.md` §8).
--
-- This module separates the two concerns:
--   1. `eval-val` / `apply-val` / `spine-val` / `case-val` return plain
--      `Result Value` (no `in found` anywhere in the workers).
--   2. `eval-val-sound` proves that every `done v` result satisfies
--      `Core.ClosureEval.Evaluates env term v`.
--   3. `eval-val-var-done`, `eval-val-var-not-unbound`, and
--      `eval-val-var-safe` prove that for ANY in-bounds variable
--      `k < length env`, `eval-val` reduces directly to `done v` and
--      CANNOT stop with `unbound`.
--   4. `eval-val-var-out-of-bounds-unbound` provides the negative control
--      showing out-of-bounds indices DO stop with `unbound`.
------------------------------------------------------------------------
module Core.FuelValueEval where

open import Data.Bool using (Bool; false; true)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; reverse; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; s≤s; z<s)
import Data.Nat.Properties as Nat
import Data.String.Properties
open import Data.Product using (∃; _,_)
open import Data.Unit using (tt)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans)

open import Core.Syntax using (Name; Term; Branch; tm-type; tm-atom_type; tm-atom_lit; tm-global;
  tm-var; tm-pi; tm-lam; tm-app; tm-let; tm-ctor; tm-case; tm-data;
  tm-int_type; tm-int_lit; tm-nat_lit; tm-bounded_lit; tm-float_type; tm-float_lit;
  tm-binary_type; tm-effect_type; tm-effect_pure; tm-effect_bind; tm-hole; tm-absurd)
open import Core.Signature using (IndEnv)
import Core.DataSpine as Layout
open import Core.Reduction using (findBranch)
open import Core.ClosureEval
  using ( Value; v-type; v-atom-type; v-atom; v-pi; v-lam; v-ctor; v-data; v-neutral
        ; Neutral; n-global; n-app; n-case
        ; lookup-value
        ; Evaluates; e-type; e-atom-type; e-atom; e-global; e-var; e-pi; e-lam
        ; e-ctor; e-data; e-app; e-let; e-case; e-neutral-case
        ; Applies; a-closure; a-neutral
        ; EvaluatesSpine; e[]; e∷
        ; Failure; exhausted; unsupported; unbound; non-function; missing-branch
        ; arity-mismatch; neutral-scrutinee; non-constructor; data-layout
        ; Result; done; stop )
open import Core.FailureImpossibility using (FailureSafe; done≠stop)

done-inj : ∀ {A : Set} {x y : A} → done x ≡ done y → x ≡ y
done-inj refl = refl

------------------------------------------------------------------------
-- 1. Value-only fuel-indexed evaluator (no `in found` in any worker).
------------------------------------------------------------------------

mutual
  eval-val : (residual : Bool) → (mode : Maybe IndEnv) → (fuel : ℕ) → Term → List Value → Result Value
  eval-val residual mode zero term env = stop exhausted
  eval-val residual mode (suc fuel) (tm-type l) env = done (v-type l)
  eval-val residual mode (suc fuel) tm-atom_type env = done v-atom-type
  eval-val residual mode (suc fuel) (tm-atom_lit name) env = done (v-atom name)
  eval-val residual mode (suc fuel) (tm-global name) env = done (v-neutral (n-global name))
  eval-val residual mode (suc fuel) (tm-var k) env with lookup-value env k
  ... | nothing = stop unbound
  ... | just value = done value
  eval-val residual mode (suc fuel) (tm-pi g domain codomain) env with eval-val residual mode fuel domain env
  ... | stop reason = stop reason
  ... | done value = done (v-pi g value env codomain)
  eval-val residual mode (suc fuel) (tm-lam g domain body) env with eval-val residual mode fuel domain env
  ... | stop reason = stop reason
  ... | done value = done (v-lam g value env body)
  eval-val residual mode (suc fuel) (tm-ctor name args) env with spine-val residual mode fuel args env
  ... | stop reason = stop reason
  ... | done values = done (v-ctor name values)
  eval-val residual nothing (suc fuel) (tm-data name ps is) env = stop unsupported
  eval-val residual (just ind) (suc fuel) (tm-data name ps is) env with Layout.check-source ind name ps is
  ... | Layout.rejected reason = stop (data-layout reason)
  ... | Layout.accepted layout with spine-val residual (just ind) fuel ps env
  ... | stop reason = stop reason
  ... | done pvs with spine-val residual (just ind) fuel is env
  ... | stop reason = stop reason
  ... | done ivs = done (v-data name pvs ivs)
  eval-val residual mode (suc fuel) (tm-app function argument) env with eval-val residual mode fuel function env
  ... | stop reason = stop reason
  ... | done vf with eval-val residual mode fuel argument env
  ... | stop reason = stop reason
  ... | done va = apply-val residual mode fuel vf va
  eval-val residual mode (suc fuel) (tm-let g ty value body) env with eval-val residual mode fuel value env
  ... | stop reason = stop reason
  ... | done actual = eval-val residual mode fuel body (actual ∷ env)
  eval-val residual mode (suc fuel) (tm-case scrutinee motive branches) env
    with eval-val residual mode fuel scrutinee env
  ... | stop reason = stop reason
  ... | done value = case-val residual mode fuel env motive branches value
  eval-val residual mode (suc fuel) other env = stop unsupported

  apply-val : (residual : Bool) → (mode : Maybe IndEnv) → (fuel : ℕ) → Value → Value → Result Value
  apply-val residual mode zero function argument = stop exhausted
  apply-val residual mode (suc fuel) (v-lam g domain env body) argument =
    eval-val residual mode fuel body (argument ∷ env)
  apply-val residual mode (suc fuel) (v-neutral neutral) argument =
    done (v-neutral (n-app neutral argument))
  apply-val residual mode (suc fuel) other argument = stop non-function

  spine-val : (residual : Bool) → (mode : Maybe IndEnv) → (fuel : ℕ) → List Term → List Value → Result (List Value)
  spine-val residual mode zero terms env = stop exhausted
  spine-val residual mode (suc fuel) [] env = done []
  spine-val residual mode (suc fuel) (term ∷ terms) env with eval-val residual mode fuel term env
  ... | stop reason = stop reason
  ... | done value with spine-val residual mode fuel terms env
  ... | stop reason = stop reason
  ... | done values = done (value ∷ values)

  case-val : (residual : Bool) → (mode : Maybe IndEnv) → (fuel : ℕ)
    → List Value → Term → List Branch → Value → Result Value
  case-val residual mode zero env motive branches value = stop exhausted
  case-val residual mode (suc fuel) env motive branches (v-ctor name values) with findBranch name branches
  ... | nothing = stop missing-branch
  ... | just (cn , ar , body) with name Data.String.Properties.≟ cn
  ... | no _ = stop missing-branch
  ... | yes refl with length values Nat.≟ ar
  ... | no _ = stop arity-mismatch
  ... | yes _ = eval-val residual mode fuel body (reverse values ++ env)
  case-val false mode (suc fuel) env motive branches (v-neutral head) = stop neutral-scrutinee
  case-val true mode (suc fuel) env motive branches (v-neutral head) =
    done (v-neutral (n-case head env motive branches))
  case-val residual mode (suc fuel) env motive branches other = stop non-constructor

------------------------------------------------------------------------
-- 2. Soundness: every `done v` result satisfies `Core.ClosureEval.Evaluates`.
------------------------------------------------------------------------

mutual
  eval-val-sound : ∀ residual mode fuel term env v
    → eval-val residual mode fuel term env ≡ done v
    → Evaluates env term v
  eval-val-sound residual mode zero term env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) (tm-type l) env v eq with done-inj eq
  ... | refl = e-type
  eval-val-sound residual mode (suc fuel) tm-atom_type env v eq with done-inj eq
  ... | refl = e-atom-type
  eval-val-sound residual mode (suc fuel) (tm-atom_lit name) env v eq with done-inj eq
  ... | refl = e-atom
  eval-val-sound residual mode (suc fuel) (tm-global name) env v eq with done-inj eq
  ... | refl = e-global
  eval-val-sound residual mode (suc fuel) (tm-var k) env v eq with lookup-value env k in found
  ... | nothing = ⊥-elim (done≠stop (sym eq))
  ... | just val with done-inj eq
  ... | refl = e-var found
  eval-val-sound residual mode (suc fuel) (tm-pi g domain codomain) env v eq
    with eval-val residual mode fuel domain env in dom-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done dv with done-inj eq
  ... | refl = e-pi (eval-val-sound residual mode fuel domain env dv dom-eq)
  eval-val-sound residual mode (suc fuel) (tm-lam g domain body) env v eq
    with eval-val residual mode fuel domain env in dom-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done dv with done-inj eq
  ... | refl = e-lam (eval-val-sound residual mode fuel domain env dv dom-eq)
  eval-val-sound residual mode (suc fuel) (tm-ctor name args) env v eq
    with spine-val residual mode fuel args env in sp-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done vs with done-inj eq
  ... | refl = e-ctor (spine-val-sound residual mode fuel args env vs sp-eq)
  eval-val-sound residual nothing (suc fuel) (tm-data name ps is) env v eq =
    ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual (just ind) (suc fuel) (tm-data name ps is) env v eq
    with Layout.check-source ind name ps is
  ... | Layout.rejected _ = ⊥-elim (done≠stop (sym eq))
  ... | Layout.accepted _ with spine-val residual (just ind) fuel ps env in p-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done pvs with spine-val residual (just ind) fuel is env in i-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done ivs with done-inj eq
  ... | refl = e-data
    (spine-val-sound residual (just ind) fuel ps env pvs p-eq)
    (spine-val-sound residual (just ind) fuel is env ivs i-eq)
  eval-val-sound residual mode (suc fuel) (tm-app function argument) env v eq
    with eval-val residual mode fuel function env in f-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done vf with eval-val residual mode fuel argument env in a-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done va = e-app
    (eval-val-sound residual mode fuel function env vf f-eq)
    (eval-val-sound residual mode fuel argument env va a-eq)
    (apply-val-sound residual mode fuel vf va v eq)
  eval-val-sound residual mode (suc fuel) (tm-let g ty value body) env v eq
    with eval-val residual mode fuel value env in v-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done actual = e-let
    (eval-val-sound residual mode fuel value env actual v-eq)
    (eval-val-sound residual mode fuel body (actual ∷ env) v eq)
  eval-val-sound residual mode (suc fuel) (tm-case scrutinee motive branches) env v eq
    with eval-val residual mode fuel scrutinee env in s-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done sv = case-val-sound residual mode fuel env scrutinee motive branches sv
    (eval-val-sound residual mode fuel scrutinee env sv s-eq) v eq
  eval-val-sound residual mode (suc fuel) tm-int_type env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) (tm-int_lit _) env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) (tm-nat_lit _) env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) (tm-bounded_lit _) env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) tm-float_type env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) tm-float_lit env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) tm-binary_type env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) (tm-effect_type _) env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) (tm-effect_pure _) env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) (tm-effect_bind _ _) env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) (tm-hole _) env v eq = ⊥-elim (done≠stop (sym eq))
  eval-val-sound residual mode (suc fuel) tm-absurd env v eq = ⊥-elim (done≠stop (sym eq))

  apply-val-sound : ∀ residual mode fuel fn-val arg-val v
    → apply-val residual mode fuel fn-val arg-val ≡ done v
    → Applies fn-val arg-val v
  apply-val-sound residual mode zero fn-val arg-val v eq = ⊥-elim (done≠stop (sym eq))
  apply-val-sound residual mode (suc fuel) (v-lam g domain env body) arg-val v eq =
    a-closure (eval-val-sound residual mode fuel body (arg-val ∷ env) v eq)
  apply-val-sound residual mode (suc fuel) (v-neutral neutral) arg-val v eq with done-inj eq
  ... | refl = a-neutral
  apply-val-sound residual mode (suc fuel) (v-type _) arg-val v eq = ⊥-elim (done≠stop (sym eq))
  apply-val-sound residual mode (suc fuel) v-atom-type arg-val v eq = ⊥-elim (done≠stop (sym eq))
  apply-val-sound residual mode (suc fuel) (v-atom _) arg-val v eq = ⊥-elim (done≠stop (sym eq))
  apply-val-sound residual mode (suc fuel) (v-pi _ _ _ _) arg-val v eq = ⊥-elim (done≠stop (sym eq))
  apply-val-sound residual mode (suc fuel) (v-ctor _ _) arg-val v eq = ⊥-elim (done≠stop (sym eq))
  apply-val-sound residual mode (suc fuel) (v-data _ _ _) arg-val v eq = ⊥-elim (done≠stop (sym eq))

  spine-val-sound : ∀ residual mode fuel terms env vs
    → spine-val residual mode fuel terms env ≡ done vs
    → EvaluatesSpine env terms vs
  spine-val-sound residual mode zero terms env vs eq = ⊥-elim (done≠stop (sym eq))
  spine-val-sound residual mode (suc fuel) [] env vs eq with done-inj eq
  ... | refl = e[]
  spine-val-sound residual mode (suc fuel) (term ∷ terms) env vs eq
    with eval-val residual mode fuel term env in h-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done hv with spine-val residual mode fuel terms env in t-eq
  ... | stop _ = ⊥-elim (done≠stop (sym eq))
  ... | done tv with done-inj eq
  ... | refl = e∷
    (eval-val-sound residual mode fuel term env hv h-eq)
    (spine-val-sound residual mode fuel terms env tv t-eq)

  case-val-sound : ∀ residual mode fuel env scrutinee motive branches scrut-val
    → Evaluates env scrutinee scrut-val
    → ∀ v → case-val residual mode fuel env motive branches scrut-val ≡ done v
    → Evaluates env (tm-case scrutinee motive branches) v
  case-val-sound residual mode zero env scrutinee motive branches scrut-val scrut-ev v eq =
    ⊥-elim (done≠stop (sym eq))
  case-val-sound residual mode (suc fuel) env scrutinee motive branches (v-ctor name values) scrut-ev v eq
    with findBranch name branches in found
  ... | nothing = ⊥-elim (done≠stop (sym eq))
  ... | just (cn , ar , body) with name Data.String.Properties.≟ cn
  ... | no _ = ⊥-elim (done≠stop (sym eq))
  ... | yes refl with length values Nat.≟ ar
  ... | no _ = ⊥-elim (done≠stop (sym eq))
  ... | yes exact = e-case scrut-ev found exact
    (eval-val-sound residual mode fuel body (reverse values ++ env) v eq)
  case-val-sound false mode (suc fuel) env scrutinee motive branches (v-neutral head) scrut-ev v eq =
    ⊥-elim (done≠stop (sym eq))
  case-val-sound true mode (suc fuel) env scrutinee motive branches (v-neutral head) scrut-ev v eq
    with done-inj eq
  ... | refl = e-neutral-case scrut-ev
  case-val-sound residual mode (suc fuel) env scrutinee motive branches (v-type _) scrut-ev v eq =
    ⊥-elim (done≠stop (sym eq))
  case-val-sound residual mode (suc fuel) env scrutinee motive branches v-atom-type scrut-ev v eq =
    ⊥-elim (done≠stop (sym eq))
  case-val-sound residual mode (suc fuel) env scrutinee motive branches (v-atom _) scrut-ev v eq =
    ⊥-elim (done≠stop (sym eq))
  case-val-sound residual mode (suc fuel) env scrutinee motive branches (v-pi _ _ _ _) scrut-ev v eq =
    ⊥-elim (done≠stop (sym eq))
  case-val-sound residual mode (suc fuel) env scrutinee motive branches (v-lam _ _ _ _) scrut-ev v eq =
    ⊥-elim (done≠stop (sym eq))
  case-val-sound residual mode (suc fuel) env scrutinee motive branches (v-data _ _ _) scrut-ev v eq =
    ⊥-elim (done≠stop (sym eq))

------------------------------------------------------------------------
-- 3. M4b: `unbound` impossibility for any in-bounds de Bruijn index.
------------------------------------------------------------------------

lookup-in-bounds : ∀ env k → k < length env → ∃ λ v → lookup-value env k ≡ just v
lookup-in-bounds [] k ()
lookup-in-bounds (v ∷ env) zero z<s = v , refl
lookup-in-bounds (v ∷ env) (suc k) (s≤s inside) = lookup-in-bounds env k inside

eval-val-var-done : ∀ residual mode fuel env k → k < length env
  → ∃ λ v → eval-val residual mode (suc fuel) (tm-var k) env ≡ done v
eval-val-var-done residual mode fuel env k inside with lookup-in-bounds env k inside
... | v , found rewrite found = v , refl

eval-val-var-not-unbound : ∀ residual mode fuel env k → k < length env
  → eval-val residual mode (suc fuel) (tm-var k) env ≢ stop unbound
eval-val-var-not-unbound residual mode fuel env k inside eq
  with eval-val-var-done residual mode fuel env k inside
... | v , ok = done≠stop (trans (sym ok) eq)

eval-val-var-safe : ∀ residual mode fuel env k → k < length env
  → FailureSafe (eval-val residual mode (suc fuel) (tm-var k) env)
eval-val-var-safe residual mode fuel env k inside
  with eval-val-var-done residual mode fuel env k inside
... | v , ok rewrite ok = tt

-- Negative control: out-of-bounds index `length env` DOES stop with `unbound`.
lookup-out-of-bounds : ∀ env → lookup-value env (length env) ≡ nothing
lookup-out-of-bounds [] = refl
lookup-out-of-bounds (v ∷ env) = lookup-out-of-bounds env

eval-val-var-out-of-bounds-unbound : ∀ residual mode fuel env
  → eval-val residual mode (suc fuel) (tm-var (length env)) env ≡ stop unbound
eval-val-var-out-of-bounds-unbound residual mode fuel env rewrite lookup-out-of-bounds env = refl
