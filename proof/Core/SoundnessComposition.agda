{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- M12: Unified Top-Level Soundness Composition (G1 + G2 + G3 + M11).
--
-- Composes the completed, compatible Cure soundness claims into a single
-- fail-closed receipt (`ComposedSoundnessReceipt`) and driver
-- (`admit-composed`):
--
--   * G1 / G2 (`Core.G2Admission`, `Core.ReleaseAdmission`,
--     `Core.ProducerCorrespondence`):
--       - Host-to-snapshot family & global lookup correspondence;
--       - Native `Admitted` and `Eligible` derivations at `original-goal`;
--       - Native `trace-safe` and `budgets-agree` safety;
--       - Value-only evaluator soundness (`eval-sound`) and `unbound`
--         impossibility (`in-bounds-var-safe`).
--   * G3 (`Core.G3Refinement`, `Core.TypedErasure`, `Core.BeamLowering`):
--       - Universal Core → Erased Core → Erlang Abstract Forms lowering
--         refinement (`runtime-core-to-erl`, `closed-core-to-erl`).
--   * M11 (`Core.StrictPositivity`, `Core.SCCCertificate`,
--     `Core.TotalityCertificate`, `Core.DeltaPolicy`):
--       - Semantic strict positivity (`FamilyPositive`) for all checked
--         inductive families in `pos-env`;
--       - Verified two-tree SCC partition & condensation-DAG acyclicity;
--       - Constructive cycle-fixpoint impossibility for all call cycles
--         in the verified totality closure (`totality-no-cycle-fixpoint`);
--       - Certified δ-unfolding soundness (`certified-unfold-sound`).
--
-- EXPLICIT TRUST BOUNDARY & EXCLUSIONS (per `proof/PLAN.md` §17):
--   * Postulate surface: pinned globally to `Core.Syntax.funext` and
--     `Proof.Soundness.tree-decides` (this composition does not depend
--     on `tree-decides`).
--   * External compiler/runtime TCB: OTP `:compile.forms/2`, `.beam`
--     loading, BEAM VM execution, and Elixir-side syntactic transcription
--     of `ProofSnapshot.capture/1`, direct-call extraction, and primitive
--     totality policies.
--   * Explicit exclusions (remaining M7/M5/M3 slices): first-class
--     universe level terms (`{:level_type}`/`{:level_value, _}`), indexed
--     `Bounded`/Float payloads, opaque `Any`/directed subtyping, GADT
--     indexed branch refinement, and joint η-enabled `Conversion` record
--     migration.
------------------------------------------------------------------------
module Core.SoundnessComposition where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Char using (Char)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc; _<_)
open import Data.Product using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no; ¬_)

open import Core.Syntax using (Name; Term; tm-var; tm-global)
open import Core.Typing using (⟨⟩)
open import Core.Reduction using (Signature; _⇝_; _⇝*_)
import Core.ExecutableSnapshot as I
import Core.HostTable as HT
import Core.ClosureEval as CE
import Core.FuelValueEval as FV
import Core.FailureImpossibility as FI
import Core.ProducerCorrespondence as PC
import Core.G2Admission as G2
import Core.TypedErasure as TE
import Core.BeamLowering as BL
import Core.G3Refinement as G3
import Core.StrictPositivity as SP
import Core.SizeChange as SC
import Core.SCCCertificate as SCC
import Core.TotalityCertificate as TC
import Core.DeltaPolicy as DP

------------------------------------------------------------------------
-- Multi-family strict positivity checker & soundness
------------------------------------------------------------------------

private
  ∧-true : ∀ {a b : Bool} → (a ∧ b) ≡ true → a ≡ true × b ≡ true
  ∧-true {true}  {true}  refl = refl , refl
  ∧-true {true}  {false} ()
  ∧-true {false} {_}     ()

check-families-positive : ℕ → SP.PosEnv → List Name → Bool
check-families-positive _ _ [] = true
check-families-positive fuel env (f ∷ fs) =
  SP.check-family-positive fuel env f ∧ check-families-positive fuel env fs

check-families-positive-sound :
    ∀ fuel env families
  → check-families-positive fuel env families ≡ true
  → ∀ {fam} → fam ∈ families → SP.FamilyPositive env fam
check-families-positive-sound _ _ [] _ ()
check-families-positive-sound fuel env (f ∷ fs) ok (here refl) with ∧-true ok
... | f-ok , _ = SP.check-family-positive-sound fuel env f f-ok
check-families-positive-sound fuel env (f ∷ fs) ok (there p) with ∧-true ok
... | _ , rest = check-families-positive-sound fuel env fs rest p

------------------------------------------------------------------------
-- Unified Composed Soundness Receipt (G1 + G2 + G3 + M11)
------------------------------------------------------------------------

record ComposedSoundnessReceipt
    (env : PC.ElixirEnv)
    (source : I.Input)
    (table : List Name)
    (characters : List Char)
    (name : Name)
    (pos-fuel : ℕ)
    (pos-env : SP.PosEnv)
    (families : List Name)
    (tot-binding : TC.CertifiedBinding) : Set where
  field
    g2-receipt    : G2.G2Receipt env source table characters name
    families-ok   : check-families-positive pos-fuel pos-env families ≡ true
    binding-name  : TC.global-name tot-binding ≡ name
    binding-ok    : TC.binding-valid tot-binding ≡ true

  module G2R = G2.G2Receipt g2-receipt

  -- G1 / G2 projections:
  original-goal : Term
  original-goal = G2R.original-goal

  host-global-matches : ∀ k → HT.host-lookup k (PC.global-table G2R.captured) ≡ PC.env-lookup-global k env
  host-global-matches = G2R.host-global-matches

  host-family-matches : ∀ k → HT.host-lookup k (PC.family-table G2R.captured) ≡ PC.env-lookup-family k env
  host-family-matches = G2R.host-family-matches

  native-admitted : G2R.R.C.W.N.Admitted ⟨⟩ G2R.R.B.term original-goal
  native-admitted = G2R.native-admitted

  trace-safe : ∀ {endpoint} → _⇝*_ G2R.R.C.W.sig G2R.R.B.term endpoint
    → G2R.R.C.Sound.SafeState endpoint original-goal
  trace-safe = G2R.trace-safe

  budgets-agree : ∀ fuel → G2R.R.B.run fuel ≡ G2R.R.C.Sound.truncate fuel G2R.R.B.tree
  budgets-agree = G2R.budgets-agree

  eval-sound : ∀ residual mode fuel term env' v
    → FV.eval-val residual mode fuel term env' ≡ CE.done v
    → CE.Evaluates env' term v
  eval-sound = G2R.eval-sound

  in-bounds-var-safe : ∀ residual mode fuel env' k → k < Data.List.length env'
    → FI.FailureSafe (FV.eval-val residual mode (suc fuel) (tm-var k) env')
  in-bounds-var-safe = G2R.in-bounds-var-safe

  -- G3 projections (Core → Erased Core → Erlang Abstract Forms):
  runtime-core-to-erl : ∀ fuel {term env' eenv v}
    → TE.RuntimeTerm term
    → TE.EnvRel env' eenv
    → FV.eval-val false nothing fuel term env' ≡ CE.done v
    → ∃ λ ev → TE.ValRel v ev
             × (TE.eval-erased fuel eenv (TE.erase-term term) ≡ TE.edone ev)
             × (BL.eval-erl fuel (BL.lower-env eenv) (G3.compile-to-erl term)
                  ≡ BL.erl-done (BL.lower-val ev))
  runtime-core-to-erl = G3.core-to-erl-refines

  closed-core-to-erl : ∀ fuel {term v}
    → TE.RuntimeTerm term
    → FV.eval-val false nothing fuel term [] ≡ CE.done v
    → ∃ λ ev → TE.ValRel v ev
             × (BL.eval-erl fuel [] (G3.compile-to-erl term) ≡ BL.erl-done (BL.lower-val ev))
  closed-core-to-erl = G3.closed-core-to-erl-refines

  -- M11 projections (Strict Positivity + SCC + Totality + DeltaPolicy):
  families-positive : ∀ {fam} → fam ∈ families → SP.FamilyPositive pos-env fam
  families-positive = check-families-positive-sound pos-fuel pos-env families families-ok

  scc-verified : SCC.verify-scc (TC.scc-cert tot-binding) ≡ true
  scc-verified = TC.binding-valid-scc tot-binding binding-ok

  totality-verified : TC.verify-totality (TC.tot-cert tot-binding) ≡ true
  totality-verified = TC.binding-valid-totality tot-binding binding-ok

  totality-no-cycle-fixpoint :
      ∀ {f M}
    → TC.CallPath (TC.arity-fn tot-binding) (TC.base-keys (TC.tot-cert tot-binding)) f f M
    → ∀ (v : Fin (TC.arity-fn tot-binding f) → ℕ)
    → ¬ SC.MatrixHolds M v v
  totality-no-cycle-fixpoint =
    TC.totality-certificate-no-cycle-fixpoint (TC.tot-cert tot-binding) totality-verified

  certified-unfold-sound :
      ∀ {allow sig target body}
    → DP.Agrees (TC.certified-policy (tot-binding ∷ [])) sig
    → DP.policy-unfold DP.mode-certified allow (TC.certified-policy (tot-binding ∷ [])) target ≡ just body
    → _⇝_ sig (tm-global target) body
  certified-unfold-sound {allow} {sig} {target} {body} =
    TC.certified-unfold-sound {tot-binding ∷ []} {allow} {sig} {target} {body}

------------------------------------------------------------------------
-- Fail-closed top-level driver
------------------------------------------------------------------------

admit-composed :
    (env : PC.ElixirEnv)
  → (source : I.Input) (table : List Name) (characters : List Char) (name : Name)
  → (pos-fuel : ℕ) (pos-env : SP.PosEnv) (families : List Name)
  → (tot-binding : TC.CertifiedBinding)
  → Maybe (ComposedSoundnessReceipt env source table characters name pos-fuel pos-env families tot-binding)
admit-composed env source table characters name pos-fuel pos-env families tot-binding
  with G2.admit-g2 env source table characters name
... | nothing = nothing
... | just g2r with check-families-positive pos-fuel pos-env families in fam-ok
... | false = nothing
... | true with TC.global-name tot-binding ≟ name
... | no _ = nothing
... | yes name-eq with TC.binding-valid tot-binding in bind-ok
... | false = nothing
... | true = just record
  { g2-receipt   = g2r
  ; families-ok  = fam-ok
  ; binding-name = name-eq
  ; binding-ok   = bind-ok
  }
