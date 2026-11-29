{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- G2 Release Admission: Composing M2 producer correspondence
-- (`Core.ProducerCorrespondence`) with M6 bounded release admission
-- (`Core.ReleaseAdmission`).
--
-- A `G2Receipt` binds:
--   1. an arbitrary host registry `env : ElixirEnv` passing
--      `capture-env` (discharging M2 obligations 3, 4, 5, 6, 7, 8 and
--      obligation 2 for the modeled `ProofSnapshot.capture/1` producer);
--   2. a canonical `source : I.Input`, `table`, `characters`, and
--      target global `name` passing `ReleaseAdmission.admit-release`;
--   3. a witness that `name` is present in `env.defs` (binding the
--      admitted global directly to the host registry).
--
-- From a `G2Receipt`, a consumer obtains:
--   * host-to-snapshot lookup correspondence (`host-global-matches`);
--   * native `Admitted` and `Eligible` derivations at `original-goal`;
--   * native `trace-safe` and `budgets-agree` soundness;
--   * M4b value-only evaluator soundness (`eval-sound`) and `unbound`
--     impossibility (`in-bounds-var-safe`).
--
-- No new postulate, hole, or checking override is introduced.
------------------------------------------------------------------------
module Core.G2Admission where

open import Data.Char using (Char)
open import Data.List using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _<_)
open import Data.Product using (_×_; _,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Core.Syntax using (Name; Term; tm-var)
open import Core.Typing using (⟨⟩)
open import Core.Reduction using (_⇝*_)
import Core.ExecutableSnapshot as I
import Core.HostTable as HT
import Core.ClosureEval as E
import Core.FuelValueEval as FuelEval
import Core.FailureImpossibility as FI
import Core.ProducerCorrespondence as PC
import Core.ReleaseAdmission as RA

record G2Receipt
    (env : PC.ElixirEnv)
    (source : I.Input)
    (table : List Name)
    (characters : List Char)
    (name : Name) : Set where
  field
    captured : PC.CapturedSnapshot env
    in-host  : name ∈ PC.keys (PC.defs env)
    receipt  : RA.ReleaseReceipt source table characters name

  module R = RA.ReleaseReceipt receipt

  original-goal : Term
  original-goal = R.original-goal

  host-global-matches : ∀ k → HT.host-lookup k (PC.global-table captured) ≡ PC.env-lookup-global k env
  host-global-matches = PC.capture-preserves-global-lookup env captured

  host-family-matches : ∀ k → HT.host-lookup k (PC.family-table captured) ≡ PC.env-lookup-family k env
  host-family-matches = PC.capture-preserves-family-lookup env captured

  native-admitted : R.C.W.N.Admitted ⟨⟩ R.B.term original-goal
  native-admitted = R.native-admitted

  native-eligible : R.C.W.G.C.A.Eligible ⟨⟩ R.B.term original-goal
  native-eligible = R.native-eligible

  trace-safe : ∀ {endpoint} → _⇝*_ R.C.W.sig R.B.term endpoint → R.C.Sound.SafeState endpoint original-goal
  trace-safe = R.trace-safe

  budgets-agree : ∀ fuel → R.B.run fuel ≡ R.C.Sound.truncate fuel R.B.tree
  budgets-agree = R.budgets-agree

  eval-sound : ∀ residual mode fuel term env' v
    → FuelEval.eval-val residual mode fuel term env' ≡ E.done v
    → E.Evaluates env' term v
  eval-sound = R.eval-sound

  in-bounds-var-safe : ∀ residual mode fuel env' k → k < Data.List.length env'
    → FI.FailureSafe (FuelEval.eval-val residual mode (suc fuel) (tm-var k) env')
  in-bounds-var-safe = R.in-bounds-var-safe

-- Fail-closed G2 driver: refuses if host capture fails, if `name` is
-- not in `env.defs`, or if bounded release admission fails.
admit-g2 : (env : PC.ElixirEnv)
  → (source : I.Input) (table : List Name) (characters : List Char) (name : Name)
  → Maybe (G2Receipt env source table characters name)
admit-g2 env source table characters name with PC.capture-env env
... | nothing = nothing
... | just cap with PC.mem? name (PC.keys (PC.defs env))
...   | no _ = nothing
...   | yes present with RA.admit-release source table characters name
...     | nothing = nothing
...     | just r = just record { captured = cap ; in-host = present ; receipt = r }
