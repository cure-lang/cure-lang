------------------------------------------------------------------------
-- M7b Fresh-Value vs Ordinary Curried Motive Correspondence: Controls
------------------------------------------------------------------------
module Proof.MotiveCorrespondenceExamples where

open import Data.Empty using (⊥)
open import Data.List using ([])
open import Data.Maybe using (nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Core.Grade using (unrestricted)
open import Core.Universe using (l0; l1)
open import Core.Syntax
  using (Term; wk; rename; tm-type; tm-var; tm-pi; tm-lam; tm-app;
         tm-int_type; tm-atom_type)
open import Core.TypeHeads using (ty-int; ty-atom; h-int; h-atom)
open import Core.Signature using (IndEnv)
open import Core.Reduction using (Signature)
open import Core.Typing using (⟨⟩; extend; Conversion)
import Core.DependentTyping as DT
open import Proof.JointEtaConversionModel using (eta-conversion)
open import Proof.MotiveCorrespondence

empty-ind : IndEnv
empty-ind = record { families = [] ; builtins = λ _ → nothing }

empty-sig : Signature
empty-sig = record { body = λ _ → nothing ; type-of = λ _ → nothing }

open DT.Typing empty-ind empty-sig eta-conversion
open Correspondence empty-ind empty-sig eta-conversion

-- Positive 1: Fresh-value body `tm-int_type : Type 0` under `extend ⟨⟩ tm-atom_type`
-- yields a curried motive `λ (_ : Atom) → Int : Atom → Type 0`.
const-motive-curried :
  CurriedMotiveChecked ⟨⟩ tm-atom_type (tm-lam unrestricted tm-atom_type tm-int_type) l0
const-motive-curried =
  fresh-lam-body-to-curried ⇒-atom_type
    (⇐-infer ⇒-int_type (Conversion.≈-refl eta-conversion))

-- Positive 2: Any fresh-value motive `m` applied to `tm-var 0` lifts to
-- a curried η-expansion that is definitionally equal to `m` in `eta-conversion`.
motive-eta-eq : ∀ {m} →
  Conversion._≈_ eta-conversion
    (tm-lam unrestricted tm-atom_type (tm-app (rename wk m) (tm-var 0)))
    m
motive-eta-eq {m} = fresh-eta-expansion-converts {D = tm-atom_type} {m = m}

-- Negative control: a misannotated motive `Int → Type 0` CANNOT satisfy
-- the curried motive type `Atom → Type 0`.
misannotated-motive-rejected :
  ¬ Conversion._≈_ eta-conversion
      (tm-pi unrestricted tm-int_type (tm-type l0))
      (tm-pi unrestricted tm-atom_type (tm-type l0))
misannotated-motive-rejected = misannotated-domain-impossible ty-int ty-atom (λ ())
