------------------------------------------------------------------------
-- M5b Joint η-Enabled `Conversion` Model: Positive & Negative Controls
------------------------------------------------------------------------
module Proof.JointEtaConversionExamples where

open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Core.Grade using (unrestricted)
open import Core.Syntax
  using (Term; wk; rename; tm-var; tm-lam; tm-app; tm-pi; tm-global;
         tm-int_type; tm-atom_type; tm-nat_lit; tm-ctor)
open import Core.TypeHeads using (ty-int; ty-atom)
open import Core.Typing using (Conversion)
open import Proof.JointEtaConversionModel using (eta-conversion; ≈ηₘ-eta)

open Conversion eta-conversion

-- Positive 1: Open neutral variable function satisfies η (`λ x. f x ≈ f`):
eta-open-var :
  tm-lam unrestricted tm-int_type (tm-app (tm-var 1) (tm-var 0)) ≈ tm-var 0
eta-open-var = ≈ηₘ-eta {f = tm-var 0}

-- Positive 2: Global function satisfies η (`λ x. g x ≈ g`):
eta-global :
  tm-lam unrestricted tm-int_type (tm-app (tm-global "M#f") (tm-var 0)) ≈ tm-global "M#f"
eta-global = ≈ηₘ-eta {f = tm-global "M#f"}

-- Positive 3: Compact literals still convert with their constructor forms:
nat-zero-converts : tm-ctor "Z" [] ≈ tm-nat_lit 0
nat-zero-converts = ≈-nat-zero

-- Negative control: rigid type heads remain strictly separated (`Int ≉ Atom`)!
int-not-atom : ¬ (tm-int_type ≈ tm-atom_type)
int-not-atom eq = h-neq (≈-heads ty-int ty-atom eq)
  where
    h-neq : Core.TypeHeads.h-int ≡ Core.TypeHeads.h-atom → ⊥
    h-neq ()
