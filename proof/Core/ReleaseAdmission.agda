{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- M6 (G1): Bounded source-bound release-admission theorem and driver.
--
-- Composes:
--   * `Core.CheckedAdmission`       (source/payload/certificate replay)
--   * `Core.ClosureContextTyping`   (M3b closure-valued semantic frames)
--   * `Core.FuelValueEval`          (M4b value-only eval soundness & unbound safety)
--   * `Core.FailureImpossibility`   (M4a failure safety predicate)
--
-- SCOPE (G1, not universal G2):
--   Every accepted `ReleaseReceipt` is bound to one immutable `source`,
--   `table`, and `characters` certificate, preserves the ORIGINAL
--   declared goal `I.GlobalInput.type (Selected.entry selection)`
--   without replacing it by a normal form, and supplies:
--     1. native `Admitted` and `Eligible` derivations at the original goal;
--     2. native `trace-safe`, `run`, `tree`, and `budgets-agree` soundness;
--     3. value-only evaluator soundness (`eval-sound`) to `Evaluates`;
--     4. `unbound` impossibility (`in-bounds-var-safe`) for all in-bounds
--        de Bruijn indices `k < length env`.
--
--   Universal Elixir-producer correspondence (M2 obligation 2) and
--   backend/BEAM semantic lowering (G3) remain outside this G1 claim.
--   No new postulate, hole, or checking override is introduced.
------------------------------------------------------------------------
module Core.ReleaseAdmission where

open import Data.Bool using (Bool)
open import Data.Char using (Char)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _<_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Core.Syntax using (Name; Term; tm-var)
open import Core.Typing using (⟨⟩)
open import Core.Reduction using (_⇝*_)
open import Core.Signature using (IndEnv)
import Core.ExecutableSnapshot as I
import Core.CheckedAdmission as Admission
import Core.ClosureEval as E
import Core.FuelValueEval as FuelEval
import Core.FailureImpossibility as FI
import Core.ClosureContextTyping as CCT

record ReleaseReceipt
    (source : I.Input) (table : List Name) (characters : List Char) (name : Name) : Set where
  field
    checked : Admission.Checked source table characters
    body : Admission.Bodies.Body checked name
  module C = Admission.Checked checked
  module B = Admission.Bodies.Body body
  module ContextReplay = CCT.Replay checked

  -- The ORIGINAL declared goal is preserved intact.
  original-goal : Term
  original-goal = B.goal

  -- 1. Native admission & eligibility at the original goal.
  native-admitted : C.W.N.Admitted ⟨⟩ B.term original-goal
  native-admitted = B.admitted

  native-eligible : C.W.G.C.A.Eligible ⟨⟩ B.term original-goal
  native-eligible = B.eligible

  -- 2. Native trace safety & arbitrary fuel/tree agreement.
  trace-safe : ∀ {endpoint} → _⇝*_ C.W.sig B.term endpoint → C.Sound.SafeState endpoint original-goal
  trace-safe = B.trace-safe

  budgets-agree : ∀ fuel → B.run fuel ≡ C.Sound.truncate fuel B.tree
  budgets-agree = B.budgets-agree

  -- 3. M4b value-only evaluator soundness.
  eval-sound : ∀ residual mode fuel term env v
    → FuelEval.eval-val residual mode fuel term env ≡ E.done v
    → E.Evaluates env term v
  eval-sound = FuelEval.eval-val-sound

  -- 4. M4b `unbound` impossibility for every in-bounds variable.
  in-bounds-var-safe : ∀ residual mode fuel env k → k < length env
    → FI.FailureSafe (FuelEval.eval-val residual mode (suc fuel) (tm-var k) env)
  in-bounds-var-safe = FuelEval.eval-val-var-safe

-- Fail-closed bounded release-admission driver: rejects if source
-- metadata, payload replay, certificate decode/replay, or body lookup
-- fails.
admit-release : (source : I.Input) (table : List Name) (characters : List Char) (name : Name)
  → Maybe (ReleaseReceipt source table characters name)
admit-release source table characters name with Admission.verify source table characters
... | nothing = nothing
... | just checked with Admission.Bodies.admit checked name
... | nothing = nothing
... | just body = just record { checked = checked ; body = body }

-- Negative control: selecting any name from an empty global list fails closed.
empty-globals-select-nothing : ∀ name → Admission.select [] name ≡ nothing
empty-globals-select-nothing name = refl
