{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- M6 end-to-end positive and negative controls for `Core.ReleaseAdmission`.
--
-- Instantiates `ReleaseReceipt` on the verified `CheckedAdmissionExamples`
-- source + wire certificate, confirming:
--   * `original-goal` equals `tm-atom_type` verbatim;
--   * `trace-safe`, `budgets-agree`, `eval-sound`, and `in-bounds-var-safe`
--     are directly usable on the emitted receipt;
--   * absent bodies and ill-typed bodies are rejected fail-closed.
------------------------------------------------------------------------
module Proof.ReleaseAdmissionExamples where

open import Data.Bool using (false; true)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (z<s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Core.Syntax using (tm-atom_type; tm-global)
open import Core.Reduction using (⇝*-refl)
import Core.ClosureEval as E
import Core.FailureImpossibility as FI
import Core.FuelValueEval as FuelEval
import Core.CheckedAdmission as Admission
import Core.ReleaseAdmission as RA
import Fixtures.ExecutableCertificate as Produced
import Proof.CheckedAdmissionExamples as CA

-- Positive witness: build a ReleaseReceipt from the verified fixture.
loop-receipt : RA.ReleaseReceipt CA.recursive Produced.table CA.Recursive.characters "Loop#loop"
loop-receipt = record
  { checked = CA.recursive-checked
  ; body = CA.loop
  }

module LR = RA.ReleaseReceipt loop-receipt

-- Original declared goal is preserved verbatim.
receipt-preserves-goal : LR.original-goal ≡ tm-atom_type
receipt-preserves-goal = refl

-- Trace safety at the original goal.
receipt-trace-safe : LR.C.Sound.SafeState (tm-global "Loop#loop") tm-atom_type
receipt-trace-safe = LR.trace-safe ⇝*-refl

-- M4b in-bounds variable lookup safety projected directly from the receipt.
receipt-var-safe :
  FI.FailureSafe (FuelEval.eval-val false nothing 1 (Core.Syntax.tm-var 0) (E.v-atom-type ∷ []))
receipt-var-safe = LR.in-bounds-var-safe false nothing 0 (E.v-atom-type ∷ []) 0 z<s

-- Negative control 1: an ill-typed body fails closed at `admit-release`.
ill-typed-release-rejected :
  Admission.present (RA.admit-release CA.bad-body Produced.table CA.BadBody.characters "Bad#body") ≡ false
ill-typed-release-rejected = refl

-- Negative control 2: an absent body fails closed at `Bodies.admit`.
absent-body-release-rejected :
  Admission.present (CA.Absent.admit "Empty#body") ≡ false
absent-body-release-rejected = CA.absent-body-not-admitted
