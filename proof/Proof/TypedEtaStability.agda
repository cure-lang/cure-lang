------------------------------------------------------------------------
-- M5b continuation: renaming and substitution stability for typed eta
-- (`Core.TypedEta._≈η_` and `Core.TypedEta.EtaStep`).
--
-- `Core.TypedEta` could not import `Proof.Substitution` (which imports
-- `Core.Typing`). This module bridges them cleanly without circularity:
--   * `has-pi-head-rename` / `has-pi-head-subst`: Pi heads are preserved
--     under arbitrary renamings and substitutions.
--   * `≈η-rename` / `≈η-subst`: full renaming and substitution stability
--     of `_≈η_` using `Core.Syntax.ext-wk-rename` and
--     `Proof.Substitution.subst-extSub-wk`.
--   * `eta-step-rename` / `eta-step-subst`: single-step eta stability.
--   * Non-vacuity witnesses (`eta-at-pi-renamed`, `eta-at-pi-substed`).
--
-- Zero new postulates, holes, or checking overrides.
------------------------------------------------------------------------
module Proof.TypedEtaStability where

open import Data.Nat using (zero)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; cong; subst)

open import Core.Syntax
open import Core.TypeHeads using (HasTypeHead; ty-pi; h-pi)
open import Core.Typing using (Conversion)
open import Core.TypedEta using (_≈η_; η-conv; η-refl; η-sym; η-trans; η-rule; EtaStep; step-conv; step-eta; eta-at-pi)
open import Proof.Substitution using (subst-extSub-wk)

has-pi-head-rename : ∀ ρ {f} → HasTypeHead f h-pi → HasTypeHead (rename ρ f) h-pi
has-pi-head-rename ρ ty-pi = ty-pi

has-pi-head-subst : ∀ σ {f} → HasTypeHead f h-pi → HasTypeHead (substS σ f) h-pi
has-pi-head-subst σ ty-pi = ty-pi

≈η-rename : ∀ {conv t u} (ρ : Ren) → _≈η_ conv t u → _≈η_ conv (rename ρ t) (rename ρ u)
≈η-rename {conv} ρ (η-conv p) = η-conv (Conversion.≈-rename conv ρ p)
≈η-rename ρ η-refl = η-refl
≈η-rename ρ (η-sym p) = η-sym (≈η-rename ρ p)
≈η-rename ρ (η-trans p q) = η-trans (≈η-rename ρ p) (≈η-rename ρ q)
≈η-rename {conv} ρ (η-rule {g} {d} {f} pi-head) =
  subst
    (λ body-fn → _≈η_ conv (tm-lam g (rename ρ d) (tm-app body-fn (tm-var zero))) (rename ρ f))
    (ext-wk-rename ρ f)
    (η-rule (has-pi-head-rename ρ pi-head))

≈η-subst : ∀ {conv t u} (σ : Sub) → _≈η_ conv t u → _≈η_ conv (substS σ t) (substS σ u)
≈η-subst {conv} σ (η-conv p) = η-conv (Conversion.≈-subst conv σ p)
≈η-subst σ η-refl = η-refl
≈η-subst σ (η-sym p) = η-sym (≈η-subst σ p)
≈η-subst σ (η-trans p q) = η-trans (≈η-subst σ p) (≈η-subst σ q)
≈η-subst {conv} σ (η-rule {g} {d} {f} pi-head) =
  subst
    (λ body-fn → _≈η_ conv (tm-lam g (substS σ d) (tm-app body-fn (tm-var zero))) (substS σ f))
    (sym (subst-extSub-wk σ f))
    (η-rule (has-pi-head-subst σ pi-head))

eta-step-rename : ∀ {conv t u} (ρ : Ren) → EtaStep conv t u → EtaStep conv (rename ρ t) (rename ρ u)
eta-step-rename {conv} ρ (step-conv p) = step-conv (Conversion.≈-rename conv ρ p)
eta-step-rename {conv} ρ (step-eta {g} {d} {f} pi-head) =
  subst
    (λ body-fn → EtaStep conv (tm-lam g (rename ρ d) (tm-app body-fn (tm-var zero))) (rename ρ f))
    (ext-wk-rename ρ f)
    (step-eta (has-pi-head-rename ρ pi-head))

eta-step-subst : ∀ {conv t u} (σ : Sub) → EtaStep conv t u → EtaStep conv (substS σ t) (substS σ u)
eta-step-subst {conv} σ (step-conv p) = step-conv (Conversion.≈-subst conv σ p)
eta-step-subst {conv} σ (step-eta {g} {d} {f} pi-head) =
  subst
    (λ body-fn → EtaStep conv (tm-lam g (substS σ d) (tm-app body-fn (tm-var zero))) (substS σ f))
    (sym (subst-extSub-wk σ f))
    (step-eta (has-pi-head-subst σ pi-head))

-- Non-vacuity witnesses: eta rule survives concrete weakening and substitution.
eta-at-pi-renamed : ∀ {conv g d c} → _≈η_ conv
  (rename wk (tm-lam g (tm-pi g d c) (tm-app (rename wk (tm-pi g d c)) (tm-var zero))))
  (rename wk (tm-pi g d c))
eta-at-pi-renamed = ≈η-rename wk eta-at-pi

eta-at-pi-substed : ∀ {conv g d c} (σ : Sub) → _≈η_ conv
  (substS σ (tm-lam g (tm-pi g d c) (tm-app (rename wk (tm-pi g d c)) (tm-var zero))))
  (substS σ (tm-pi g d c))
eta-at-pi-substed {conv} {g} {d} {c} σ = ≈η-subst σ (eta-at-pi {conv} {g} {d} {c})
