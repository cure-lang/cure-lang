------------------------------------------------------------------------
-- M5b Executable NbE η Correspondence: Positive & Negative Controls
------------------------------------------------------------------------
module Proof.NbeEtaCorrespondenceExamples where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Core.Grade using (linear; unrestricted)
open import Core.Universe using (l0)
open import Core.Syntax using (tm-var; tm-lam; tm-app; tm-atom_type)
open import Core.Typing using (Conversion)
import Core.ClosureEval as CE
open import Proof.JointEtaConversionModel using (eta-conversion)
open import Proof.NbeEtaCorrespondence
  using (nbe-conv; nbe-grade-mismatch-rejected; nbe-lam-atom-rejected;
         nbe-lam-type-rejected; nbe-eta-neutral-complete;
         nbe-eta-neutral-complete-sym; nbe-eta-matches-joint-model)

-- Positive 1: Executable `nbe-conv` and formal `eta-conversion` agree on `λ x. f x ≈ f`:
eta-agrees-at-depth-1 :
  (nbe-conv 3 1
     (CE.v-lam unrestricted CE.v-atom-type (CE.v-neutral (CE.n-var 0) ∷ []) (tm-app (tm-var 1) (tm-var 0)))
     (CE.v-neutral (CE.n-var 0))
   ≡ true)
  × (Conversion._≈_ eta-conversion
       (tm-lam unrestricted tm-atom_type (tm-app (tm-var 1) (tm-var 0)))
       (tm-var 0))
eta-agrees-at-depth-1 =
  nbe-eta-matches-joint-model 1 unrestricted CE.v-atom-type tm-atom_type 0

-- Positive 2: Symmetric direction (`f ≈ λ x. f x`):
eta-sym-at-depth-1 :
  nbe-conv 3 1
    (CE.v-neutral (CE.n-var 0))
    (CE.v-lam unrestricted CE.v-atom-type (CE.v-neutral (CE.n-var 0) ∷ []) (tm-app (tm-var 1) (tm-var 0)))
  ≡ true
eta-sym-at-depth-1 =
  nbe-eta-neutral-complete-sym 1 unrestricted CE.v-atom-type 0

-- Negative 1: Linear λ vs unrestricted λ is rejected:
grade-mismatch-refused :
  nbe-conv 3 0
    (CE.v-lam linear CE.v-atom-type [] (tm-var 0))
    (CE.v-lam unrestricted CE.v-atom-type [] (tm-var 0))
  ≡ false
grade-mismatch-refused =
  nbe-grade-mismatch-rejected 3 0 linear unrestricted CE.v-atom-type CE.v-atom-type [] [] (tm-var 0) (tm-var 0) (λ ())

-- Negative 2: λ vs atom value is rejected:
lam-vs-atom-refused :
  nbe-conv 3 0
    (CE.v-lam unrestricted CE.v-atom-type [] (tm-var 0))
    (CE.v-atom "ok")
  ≡ false
lam-vs-atom-refused =
  nbe-lam-atom-rejected 3 0 unrestricted CE.v-atom-type [] (tm-var 0) "ok"

-- Negative 3: λ vs universe is rejected:
lam-vs-type-refused :
  nbe-conv 3 0
    (CE.v-lam unrestricted CE.v-atom-type [] (tm-var 0))
    (CE.v-type l0)
  ≡ false
lam-vs-type-refused =
  nbe-lam-type-rejected 3 0 unrestricted CE.v-atom-type [] (tm-var 0) l0
