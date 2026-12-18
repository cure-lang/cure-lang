{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- M12 End-to-End Composed Instance & Negative Controls
--
-- Instantiates `Core.SoundnessComposition` on a nonempty composed
-- witness combining:
--   * G1/G2 (`Proof.G2CorrespondenceExamples.g2-positive` for `Loop#loop`),
--   * G3 (`Core.G3Refinement` on a closed runtime constructor/let term),
--   * M11 strict positivity (`Nat` and nested `Rose` via `List Rose`),
--   * M11 SCC + size-change totality (`Loop#loop` structural descent).
--
-- Negative controls verify that `admit-composed` fails closed when:
--   1. a non-strictly-positive family (`Bad`) is included,
--   2. the totality binding name does not match the admitted global,
--   3. the totality binding has a stale body hash, or
--   4. the target global is absent from the host registry.
------------------------------------------------------------------------
module Proof.SoundnessCompositionExamples where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Core.Syntax using (Name; Term; tm-nat_lit; tm-ctor)
import Core.ClosureEval as CE
import Core.G2Admission as G2
import Core.G3Refinement as G3
import Core.SizeChange as SC
import Core.SCCCertificate as SCC
import Core.TotalityCertificate as TC
import Core.StrictPositivity as SP
import Core.TypedErasure as TE
import Core.BeamLowering as BL
import Core.SoundnessComposition as Comp
import Fixtures.ExecutableCertificate as Produced
import Proof.CheckedAdmissionExamples as CA
import Proof.G2CorrespondenceExamples as G2E
import Proof.StrictPositivityExamples as SPE
import Proof.TotalityExamples as TOTE

------------------------------------------------------------------------
-- Valid totality binding for `"Loop#loop"` (structural descent on arg 0)
------------------------------------------------------------------------

loop-arity : Name → ℕ
loop-arity _ = 1

loop-call : TC.CallEdge loop-arity
loop-call = TC.call-edge "Loop#loop" "Loop#loop" (TOTE.mat1 SC.smaller)

loop-scc : SCC.SCCCert
loop-scc =
  SCC.scc-cert
    ("Loop#loop" ∷ [])
    (λ _ → just "Loop#loop")
    (λ _ → just 0)
    (SCC.component-cert "Loop#loop" "Loop#loop" ("Loop#loop" ∷ []) [] [] ∷ [])
    (SCC.direct-edge 0 "Loop#loop" "Loop#loop" ∷ [])
    []

loop-tot : TC.TotalityCert loop-arity
loop-tot =
  TC.totality-cert
    ("Loop#loop" ∷ [])
    (loop-call ∷ [])
    (TC.cert-edge 0 loop-call (TC.deriv-base loop-call) ∷ [])
    1 77 88

loop-binding : TC.CertifiedBinding
loop-binding =
  TC.certified-binding "Loop#loop" (tm-nat_lit 0) 77 88 1 loop-scc loop-arity loop-tot

------------------------------------------------------------------------
-- Positive End-to-End Composed Receipt (G1 + G2 + G3 + M11)
------------------------------------------------------------------------

composed-families : Data.List.List Name
composed-families = "Nat" ∷ "Rose" ∷ []

composed-positive :
  Comp.ComposedSoundnessReceipt
    G2E.valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#loop"
    5 SPE.pos-env composed-families loop-binding
composed-positive = record
  { g2-receipt   = G2E.g2-positive
  ; families-ok  = refl
  ; binding-name = refl
  ; binding-ok   = refl
  }

module CP = Comp.ComposedSoundnessReceipt composed-positive

-- Derived M11 positivity witness for nested `Rose` from the composed receipt:
composed-rose-positive : SP.FamilyPositive SPE.pos-env "Rose"
composed-rose-positive = CP.families-positive (there (here refl))

-- Derived M11 cycle-fixpoint impossibility from the composed receipt:
composed-loop-no-fixpoint : ∀ v → ¬ SC.MatrixHolds (TOTE.mat1 SC.smaller) v v
composed-loop-no-fixpoint = CP.totality-no-cycle-fixpoint (TC.cp-single (here refl))

-- Derived G3 closed lowering refinement witness on `Succ (Zero)`:
composed-g3-succ-zero :
  ∃ λ ev → TE.ValRel (CE.v-ctor "Succ" (CE.v-ctor "Zero" [] ∷ [])) ev
         × (BL.eval-erl 5 [] (G3.compile-to-erl (tm-ctor "Succ" (tm-ctor "Zero" [] ∷ [])))
              ≡ BL.erl-done (BL.lower-val ev))
composed-g3-succ-zero =
  CP.closed-core-to-erl 5 (TE.rt-ctor (TE.rt∷ (TE.rt-ctor TE.rt[]) TE.rt[])) refl

------------------------------------------------------------------------
-- Fail-Closed Negative Controls
------------------------------------------------------------------------

-- 1. Rejects when a non-strictly-positive family (`Bad`) is in the list:
rejects-bad-family :
  Comp.admit-composed
    G2E.valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#loop"
    5 SPE.neg-env ("Bad" ∷ []) loop-binding
  ≡ nothing
rejects-bad-family with G2.admit-g2 G2E.valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#loop"
... | nothing = refl
... | just _  = refl

-- 2. Rejects when the totality binding's global name mismatches:
mismatched-binding : TC.CertifiedBinding
mismatched-binding =
  TC.certified-binding "Other#fn" (tm-nat_lit 0) 77 88 1 loop-scc loop-arity loop-tot

rejects-mismatched-binding :
  Comp.admit-composed
    G2E.valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#loop"
    5 SPE.pos-env composed-families mismatched-binding
  ≡ nothing
rejects-mismatched-binding with G2.admit-g2 G2E.valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#loop"
... | nothing = refl
... | just _  = refl

-- 3. Rejects when the totality binding has a stale body hash:
stale-loop-binding : TC.CertifiedBinding
stale-loop-binding =
  TC.certified-binding "Loop#loop" (tm-nat_lit 0) 999 88 1 loop-scc loop-arity loop-tot

rejects-stale-binding :
  Comp.admit-composed
    G2E.valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#loop"
    5 SPE.pos-env composed-families stale-loop-binding
  ≡ nothing
rejects-stale-binding with G2.admit-g2 G2E.valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#loop"
... | nothing = refl
... | just _  = refl

-- 4. Rejects when the target global is absent from the host registry:
rejects-absent-global :
  Comp.admit-composed
    G2E.valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#absent"
    5 SPE.pos-env composed-families loop-binding
  ≡ nothing
rejects-absent-global = refl
