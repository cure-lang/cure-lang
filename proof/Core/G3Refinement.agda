------------------------------------------------------------------------
-- G3 End-to-End Compiler Refinement:
--   Core (`Core.FuelValueEval`) → Erased Core (`Core.TypedErasure`)
--   → Erlang Abstract Forms (`Core.BeamLowering`).
--
-- Composes M9 (`erase-simulates`) and M10 (`lower-refines`) into a
-- single compositional theorem: for EVERY runtime-fragment Core term
-- `t`, related environment `env`/`eenv`, fuel `n`, and evaluated Core
-- value `v`:
--   1. `eval-val false nothing n t env ≡ done v` implies
--   2. there exists an erased value `ev` with `ValRel v ev`,
--   3. `eval-erased n eenv (erase-term t) ≡ edone ev`, AND
--   4. `eval-erl n (lower-env eenv) (lower (erase-term t)) ≡ erl-done (lower-val ev)`.
--
-- For closed runtime programs (`env = []`), `closed-core-to-erl-refines`
-- specializes this directly to the empty environment.
--
-- TRUST BOUNDARY (per `proof/PLAN.md` §15):
--   Refinement is proved unconditionally to Erlang Abstract Forms
--   (`ErlExpr`). OTP `:compile.forms/2`, `.beam` loading, and BEAM VM
--   execution remain the documented external compiler/runtime TCB.
--   No new postulate, hole, or checking override is introduced.
------------------------------------------------------------------------
module Core.G3Refinement where

open import Data.Bool using (false)
open import Data.List using ([])
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Core.Syntax using (Term)
import Core.ClosureEval as CE
import Core.FuelValueEval as FV
import Core.TypedErasure as TE
import Core.BeamLowering as BL

-- Combined lowering pipeline: Core Term → Erlang Abstract Form.
compile-to-erl : Term → BL.ErlExpr
compile-to-erl t = BL.lower (TE.erase-term t)

-- THEOREM (G3 End-to-End Refinement, open environments).
core-to-erl-refines : ∀ fuel {term env eenv v}
  → TE.RuntimeTerm term
  → TE.EnvRel env eenv
  → FV.eval-val false nothing fuel term env ≡ CE.done v
  → ∃ λ ev → TE.ValRel v ev
           × (TE.eval-erased fuel eenv (TE.erase-term term) ≡ TE.edone ev)
           × (BL.eval-erl fuel (BL.lower-env eenv) (compile-to-erl term) ≡ BL.erl-done (BL.lower-val ev))
core-to-erl-refines fuel {term = term} {eenv = eenv} rt er core-ok with TE.erase-simulates fuel rt er core-ok
... | ev , erased-ok , vr =
  ev , (vr , (erased-ok , BL.lower-refines fuel eenv (TE.erase-term term) ev erased-ok))

-- COROLLARY (G3 End-to-End Refinement, closed programs).
closed-core-to-erl-refines : ∀ fuel {term v}
  → TE.RuntimeTerm term
  → FV.eval-val false nothing fuel term [] ≡ CE.done v
  → ∃ λ ev → TE.ValRel v ev
           × (BL.eval-erl fuel [] (compile-to-erl term) ≡ BL.erl-done (BL.lower-val ev))
closed-core-to-erl-refines fuel rt core-ok with core-to-erl-refines fuel rt TE.er[] core-ok
... | ev , vr , _ , erl-ok = ev , (vr , erl-ok)
