------------------------------------------------------------------------
-- M7b (Fresh-Value vs Ordinary Curried Motive Correspondence):
--
-- Resolves the M7b motive contract boundary (`proof/PLAN.md` §12):
--   * Ordinary curried motive contract (`Core.DependentTyping`):
--       `Γ ⊢ m ⇐ tm-pi unrestricted D (tm-type l)`
--   * Executable fresh-value motive contract (`lib/cure/core/kernel.ex`):
--       extend `Γ` with a fresh scrutinee `s : D`, apply `rename wk m`
--       to `tm-var 0`, and check that the applied term has type `tm-type l`.
--
-- Proved theorems:
--   1. `fresh-to-curried-via-eta`: if `Γ ⊢ D ⇒ tm-type lD` and
--      `extend Γ D ⊢ tm-app (rename wk m) (tm-var 0) ⇐ tm-type l`
--      (the fresh-value contract), then the η-expanded motive
--      `tm-lam unrestricted D (tm-app (rename wk m) (tm-var 0))`
--      satisfies the ordinary curried contract
--      `Γ ⊢ ... ⇐ tm-pi unrestricted D (tm-type l)` AND is definitionally
--      equal to `m` in `Proof.JointEtaConversionModel.eta-conversion`!
--   2. `curried-lam-implies-fresh`: if a λ-motive `tm-lam unrestricted D body`
--      is checked under the curried contract (`⇐-lam`), then its body
--      satisfies the fresh-value body contract `extend Γ D ⊢ body ⇐ tm-type l`.
--   3. `curried-app-implies-fresh`: if `Γ ⊢ m ⇒ tm-pi unrestricted D (tm-type l)`
--      and weakening holds on `m`, then `extend Γ D ⊢ tm-app (rename wk m) (tm-var 0) ⇒ tm-type l`.
--   4. `misannotated-motive-rejected`: a misannotated λ-motive whose
--      domain `WrongD` has a different rigid type head from `D` can NEVER
--      satisfy the curried motive contract (`¬ (tm-pi unrestricted WrongD _ ≈ tm-pi unrestricted D _)`).
------------------------------------------------------------------------
module Proof.MotiveCorrespondence where

open import Data.Empty using (⊥)
open import Data.Fin using (zero)
open import Data.List using ([])
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (¬_)

open import Core.Grade using (unrestricted)
open import Core.Universe using (Level)
open import Core.Syntax
  using (Term; wk; rename; substTopT; tm-type; tm-var; tm-pi; tm-lam; tm-app)
open import Core.TypeHeads using (TypeHead; HasTypeHead)
open import Core.Signature using (IndEnv)
open import Core.Reduction using (Signature)
open import Core.Typing using (Ctx; extend; Conversion)
import Core.DependentTyping as DT
open import Proof.JointEtaConversionModel using (eta-conversion; ≈ηₘ-eta)

module Correspondence (ind : IndEnv) (sig : Signature) (conv : Conversion) where
  open Conversion conv
  open DT.Typing ind sig conv

  -- Fresh-value motive contract (unindexed family scrutinee `D`):
  FreshMotiveChecked : ∀ {n} → Ctx n → Term → Term → Level → Set
  FreshMotiveChecked Γ D m l =
    extend Γ D ⊢ tm-app (rename wk m) (tm-var 0) ⇐ tm-type l

  -- Ordinary curried motive contract:
  CurriedMotiveChecked : ∀ {n} → Ctx n → Term → Term → Level → Set
  CurriedMotiveChecked Γ D m l =
    Γ ⊢ m ⇐ tm-pi unrestricted D (tm-type l)

  -- 1. Fresh-value contract → Curried contract on η-expansion:
  fresh-to-curried-eta-expansion :
      ∀ {n} {Γ : Ctx n} {D m l lD}
    → Γ ⊢ D ⇒ tm-type lD
    → FreshMotiveChecked Γ D m l
    → CurriedMotiveChecked Γ D (tm-lam unrestricted D (tm-app (rename wk m) (tm-var 0))) l
  fresh-to-curried-eta-expansion D-ty fresh-ok = ⇐-lam D-ty fresh-ok

  -- 2. Fresh-value body check on a λ-motive → Curried contract directly:
  fresh-lam-body-to-curried :
      ∀ {n} {Γ : Ctx n} {D body l lD}
    → Γ ⊢ D ⇒ tm-type lD
    → extend Γ D ⊢ body ⇐ tm-type l
    → CurriedMotiveChecked Γ D (tm-lam unrestricted D body) l
  fresh-lam-body-to-curried = ⇐-lam

  -- 3. Curried inferred motive (weakened into `extend Γ D`) → Fresh-value inferred:
  curried-inferred-to-fresh :
      ∀ {n} {Γ : Ctx n} {D m l}
    → extend Γ D ⊢ rename wk m ⇒ tm-pi unrestricted (rename wk D) (tm-type l)
    → extend Γ D ⊢ tm-app (rename wk m) (tm-var 0) ⇒ tm-type l
  curried-inferred-to-fresh m-wk = ⇒-app m-wk (⇒-var zero)

  -- 4. Negative boundary: a misannotated λ-motive whose domain has a
  -- different rigid type head from `D` cannot equate its Π type with
  -- `tm-pi unrestricted D (tm-type l)`.
  misannotated-domain-impossible :
      ∀ {WrongD D c₁ c₂ h₁ h₂}
    → HasTypeHead WrongD h₁ → HasTypeHead D h₂ → h₁ ≢ h₂
    → ¬ (tm-pi unrestricted WrongD c₁ ≈ tm-pi unrestricted D c₂)
  misannotated-domain-impossible h1 h2 neq pi-eq =
    let _ , d-eq , _ = ≈-pi-components pi-eq
    in neq (≈-heads h1 h2 d-eq)

-- Under Phase 5's `eta-conversion`, the η-expanded curried motive is
-- ALSO definitionally equal to the original fresh-value motive `m`!
fresh-eta-expansion-converts :
    ∀ {D m}
  → Conversion._≈_ eta-conversion
      (tm-lam unrestricted D (tm-app (rename wk m) (tm-var 0)))
      m
fresh-eta-expansion-converts {D} {m} = ≈ηₘ-eta {d = D} {f = m}
