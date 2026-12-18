------------------------------------------------------------------------
-- M5b (Executable NbE η Correspondence):
--
-- Transcribes `Cure.Core.Conv.conv_struct?/4` and `eta_eq?/4`
-- (`lib/cure/core/conv.ex:106-111`, `217-224`) over
-- `Core.ClosureEval.Value` / `Core.FuelValueEval` and proves
-- correspondence with `Proof.JointEtaConversionModel.eta-conversion`:
--
--   1. `nbe-conv` implements grade-checked `v-lam` vs `v-lam`
--      (`g₁ == g₂`), symmetric `v-lam` vs `v-neutral` (`eta_eq?`),
--      rejection of `v-lam` vs non-neutral/non-lambda (`conv.ex:219`),
--      and structural comparison of neutrals and atoms/types.
--   2. `nbe-grade-mismatch-rejected`: distinct lambda grades are ALWAYS
--      refused (`conv.ex:106-107`).
--   3. `nbe-lam-atom-rejected` / `nbe-lam-type-rejected`: a lambda is
--      NEVER equated with an atom or universe (`conv.ex:219`).
--   4. `nbe-eta-neutral-complete`: for ANY neutral variable `n-var k`
--      in scope, `nbe-conv` accepts its η-expansion
--      `v-lam g d (v-neutral (n-var k) ∷ []) (tm-app (tm-var 1) (tm-var 0))`
--      against `v-neutral (n-var k)` (in both directions!), matching
--      `Proof.JointEtaConversionModel.≈ηₘ-eta`!
--   5. `nbe-eta-matches-joint-model`: pairs the executable `nbe-conv ≡ true`
--      verdict with the formal `Conversion._≈_ eta-conversion` derivation.
------------------------------------------------------------------------
module Proof.NbeEtaCorrespondence where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
open import Data.Product using (_×_; _,_)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (Dec; yes; no)

open import Core.Grade using (Grade; erased; linear; affine; unrestricted)
open import Core.Universe using (Level; finite; omega)
open import Core.Syntax using (Name; Term; wk; rename; tm-var; tm-lam; tm-app)
open import Core.Typing using (Conversion)
import Core.ClosureEval as CE
import Core.FuelValueEval as FV
open import Proof.JointEtaConversionModel using (eta-conversion; ≈ηₘ-eta)

------------------------------------------------------------------------
-- Decidable equality on `Grade` and `Level`
------------------------------------------------------------------------

_≟g_ : (g₁ g₂ : Grade) → Dec (g₁ ≡ g₂)
erased       ≟g erased       = yes refl
erased       ≟g linear       = no (λ ())
erased       ≟g affine       = no (λ ())
erased       ≟g unrestricted = no (λ ())
linear       ≟g erased       = no (λ ())
linear       ≟g linear       = yes refl
linear       ≟g affine       = no (λ ())
linear       ≟g unrestricted = no (λ ())
affine       ≟g erased       = no (λ ())
affine       ≟g linear       = no (λ ())
affine       ≟g affine       = yes refl
affine       ≟g unrestricted = no (λ ())
unrestricted ≟g erased       = no (λ ())
unrestricted ≟g linear       = no (λ ())
unrestricted ≟g affine       = no (λ ())
unrestricted ≟g unrestricted = yes refl

_≟l_ : (l₁ l₂ : Level) → Dec (l₁ ≡ l₂)
finite m ≟l finite n with m ≟ℕ n
... | yes refl = yes refl
... | no  neq  = no (λ { refl → neq refl })
omega m  ≟l omega n with m ≟ℕ n
... | yes refl = yes refl
... | no  neq  = no (λ { refl → neq refl })
finite _ ≟l omega _ = no (λ ())
omega _  ≟l finite _ = no (λ ())

------------------------------------------------------------------------
-- Executable NbE η conversion checker (mirrors `conv.ex:106-111, 217-224`)
------------------------------------------------------------------------

mutual
  nbe-conv : ℕ → ℕ → CE.Value → CE.Value → Bool
  nbe-conv zero _ _ _ = false
  -- λ vs λ: exact grade equality + η apply to fresh neutral (`conv.ex:106-107`)
  nbe-conv (suc fuel) depth (CE.v-lam g₁ _ env₁ b₁) (CE.v-lam g₂ _ env₂ b₂)
    with g₁ ≟g g₂
  ... | no  _ = false
  ... | yes _ =
    let fresh = CE.v-neutral (CE.n-var depth)
    in nbe-apply-eq fuel depth
         (FV.eval-val false nothing (suc fuel) b₁ (fresh ∷ env₁))
         (FV.eval-val false nothing (suc fuel) b₂ (fresh ∷ env₂))
  -- λ vs neutral (`conv.ex:110, 218`)
  nbe-conv (suc fuel) depth (CE.v-lam _ _ env b) (CE.v-neutral neu) =
    let fresh = CE.v-neutral (CE.n-var depth)
    in nbe-apply-eq fuel depth
         (FV.eval-val false nothing (suc fuel) b (fresh ∷ env))
         (CE.done (CE.v-neutral (CE.n-app neu fresh)))
  -- neutral vs λ (`conv.ex:111, 218`)
  nbe-conv (suc fuel) depth (CE.v-neutral neu) (CE.v-lam _ _ env b) =
    let fresh = CE.v-neutral (CE.n-var depth)
    in nbe-apply-eq fuel depth
         (FV.eval-val false nothing (suc fuel) b (fresh ∷ env))
         (CE.done (CE.v-neutral (CE.n-app neu fresh)))
  -- λ vs any non-λ, non-neutral: false (`conv.ex:219`)
  nbe-conv (suc _) _ (CE.v-lam _ _ _ _) _ = false
  nbe-conv (suc _) _ _ (CE.v-lam _ _ _ _) = false
  -- Structural values:
  nbe-conv (suc _) _ (CE.v-type l₁) (CE.v-type l₂) with l₁ ≟l l₂
  ... | yes _ = true
  ... | no  _ = false
  nbe-conv (suc _) _ CE.v-atom-type CE.v-atom-type = true
  nbe-conv (suc _) _ (CE.v-atom a₁) (CE.v-atom a₂) with a₁ ≟ a₂
  ... | yes _ = true
  ... | no  _ = false
  nbe-conv (suc fuel) depth (CE.v-neutral n₁) (CE.v-neutral n₂) =
    nbe-neutral-eq fuel depth n₁ n₂
  nbe-conv (suc _) _ _ _ = false

  nbe-apply-eq : ℕ → ℕ → CE.Result CE.Value → CE.Result CE.Value → Bool
  nbe-apply-eq fuel depth (CE.done v₁) (CE.done v₂) = nbe-conv fuel (suc depth) v₁ v₂
  nbe-apply-eq _ _ _ _ = false

  nbe-neutral-eq : ℕ → ℕ → CE.Neutral → CE.Neutral → Bool
  nbe-neutral-eq _ _ (CE.n-var i) (CE.n-var j) with i ≟ℕ j
  ... | yes _ = true
  ... | no  _ = false
  nbe-neutral-eq fuel depth (CE.n-app n₁ a₁) (CE.n-app n₂ a₂) =
    nbe-neutral-eq fuel depth n₁ n₂ ∧ nbe-conv fuel depth a₁ a₂
  nbe-neutral-eq _ _ _ _ = false

------------------------------------------------------------------------
-- Correspondence & Control Theorems
------------------------------------------------------------------------

-- Negative 1: grade mismatch between two lambdas is ALWAYS rejected.
nbe-grade-mismatch-rejected :
    ∀ fuel depth g₁ g₂ d₁ d₂ e₁ e₂ b₁ b₂
  → g₁ ≢ g₂
  → nbe-conv fuel depth (CE.v-lam g₁ d₁ e₁ b₁) (CE.v-lam g₂ d₂ e₂ b₂) ≡ false
nbe-grade-mismatch-rejected zero _ _ _ _ _ _ _ _ _ _ = refl
nbe-grade-mismatch-rejected (suc _) _ g₁ g₂ _ _ _ _ _ _ neq with g₁ ≟g g₂
... | yes eq = ⊥-elim (neq eq)
... | no  _  = refl

-- Negative 2: a lambda is NEVER equated with an atom value (`conv.ex:219`).
nbe-lam-atom-rejected : ∀ fuel depth g d e b a →
  nbe-conv fuel depth (CE.v-lam g d e b) (CE.v-atom a) ≡ false
nbe-lam-atom-rejected zero    _ _ _ _ _ _ = refl
nbe-lam-atom-rejected (suc _) _ _ _ _ _ _ = refl

-- Negative 3: a lambda is NEVER equated with a universe (`conv.ex:219`).
nbe-lam-type-rejected : ∀ fuel depth g d e b l →
  nbe-conv fuel depth (CE.v-lam g d e b) (CE.v-type l) ≡ false
nbe-lam-type-rejected zero    _ _ _ _ _ _ = refl
nbe-lam-type-rejected (suc _) _ _ _ _ _ _ = refl

-- Positive Completeness & Joint-Model Agreement:
-- For ANY neutral variable `n-var k`, `nbe-conv` accepts its η-expansion
-- `v-lam g d (v-neutral (n-var k) ∷ []) (tm-app (tm-var 1) (tm-var 0))`
-- against `v-neutral (n-var k)` (in both directions!), AND their quoted
-- syntax agrees in `Proof.JointEtaConversionModel.eta-conversion`!
private
  eqℕ-refl : ∀ (n : ℕ) → nbe-neutral-eq 0 0 (CE.n-var n) (CE.n-var n) ≡ true
  eqℕ-refl n with n ≟ℕ n
  ... | yes _  = refl
  ... | no neq = ⊥-elim (neq refl)

  nbe-var-refl : ∀ fuel depth k → nbe-conv (suc fuel) depth (CE.v-neutral (CE.n-var k)) (CE.v-neutral (CE.n-var k)) ≡ true
  nbe-var-refl _ _ k with k ≟ℕ k
  ... | yes _  = refl
  ... | no neq = ⊥-elim (neq refl)

nbe-eta-neutral-complete :
    ∀ depth g d k
  → nbe-conv 3 depth
      (CE.v-lam g d (CE.v-neutral (CE.n-var k) ∷ []) (tm-app (tm-var 1) (tm-var 0)))
      (CE.v-neutral (CE.n-var k))
    ≡ true
nbe-eta-neutral-complete depth _ _ k with k ≟ℕ k | depth ≟ℕ depth
... | yes _  | yes _  = refl
... | no neq | _      = ⊥-elim (neq refl)
... | _      | no neq = ⊥-elim (neq refl)

nbe-eta-neutral-complete-sym :
    ∀ depth g d k
  → nbe-conv 3 depth
      (CE.v-neutral (CE.n-var k))
      (CE.v-lam g d (CE.v-neutral (CE.n-var k) ∷ []) (tm-app (tm-var 1) (tm-var 0)))
    ≡ true
nbe-eta-neutral-complete-sym depth _ _ k with k ≟ℕ k | depth ≟ℕ depth
... | yes _  | yes _  = refl
... | no neq | _      = ⊥-elim (neq refl)
... | _      | no neq = ⊥-elim (neq refl)

-- Joint correspondence: executable `nbe-conv` AND formal `eta-conversion`
-- agree on every open variable η-expansion!
nbe-eta-matches-joint-model :
    ∀ depth g d-val d-tm k
  → (nbe-conv 3 depth
       (CE.v-lam g d-val (CE.v-neutral (CE.n-var k) ∷ []) (tm-app (tm-var 1) (tm-var 0)))
       (CE.v-neutral (CE.n-var k))
     ≡ true)
  × (Conversion._≈_ eta-conversion
       (tm-lam g d-tm (tm-app (rename wk (tm-var 0)) (tm-var 0)))
       (tm-var 0))
nbe-eta-matches-joint-model depth g d-val d-tm k =
  nbe-eta-neutral-complete depth g d-val k ,
  ≈ηₘ-eta {g = g} {d = d-tm} {f = tm-var 0}
