------------------------------------------------------------------------
-- M5a Operational Normalization Policy: Positive & Negative Controls
------------------------------------------------------------------------
module Proof.NormalizationPolicyExamples where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (proj₁)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)

open import Core.Syntax using (Name; Term; pos; tm-int_lit; tm-nat_lit; tm-global)
open import Core.Reduction using (Signature; _⇝_)
open import Core.DeltaPolicy
  using (mode-certified; mode-none; Policy; global-info; Agrees)
open import Core.BuiltinOps using (BuiltinTable; op-add; op-div)
open import Core.NormalizationPolicy
  using (Budget; FuelOutcome; fuel-ok; fuel-exhausted; spend-fuel;
         spend-fuel-zero-exhausts; with-nested-budget; nested-budget-restored;
         LazyOutcome; lazy-unfolded; lazy-folded; lazy-exhausted;
         lazy-unfold; lazy-unfold-sound; stuck-stays-folded;
         HeadStep; step-builtin; step-delta; step-stuck; step-exhausted;
         step-head; step-head-delta-sound)

------------------------------------------------------------------------
-- Fixtures
------------------------------------------------------------------------

btbl : BuiltinTable
btbl n with n ≟ "Std#add"
... | yes _ = just op-add
... | no  _ with n ≟ "Std#div"
... | yes _ = just op-div
... | no  _ = nothing

id-body : Term
id-body = tm-nat_lit 42

pol : Policy
pol n with n ≟ "M#f"
... | yes _ = just (global-info (just id-body) true)
... | no  _ = nothing

sig : Signature
sig = record { body = body-fn ; type-of = λ _ → nothing }
  where
    body-fn : Name → Maybe Term
    body-fn n with n ≟ "M#f"
    ... | yes _ = just id-body
    ... | no  _ = nothing

pol-agrees : Agrees pol sig
pol-agrees = record { body-agrees = prf }
  where
    prf : ∀ n t → Core.DeltaPolicy.visible-of pol n ≡ just t → Signature.body sig n ≡ just t
    prf n t eq with n ≟ "M#f"
    ... | yes _ = eq
    ... | no  _ with eq
    ... | ()

------------------------------------------------------------------------
-- Positive controls
------------------------------------------------------------------------

-- 1. Builtin op folds without spending δ fuel:
builtin-add-folds :
  step-head btbl mode-certified nothing pol (λ _ → false) (just 0)
    "Std#add" (tm-int_lit (pos 2) ∷ tm-int_lit (pos 3) ∷ [])
  ≡ step-builtin (tm-int_lit (pos 5)) (just 0)
builtin-add-folds = refl

-- 2. Certified δ-unfold spends 1 fuel and yields a native `_⇝_` step:
delta-unfolds-and-spends :
  step-head btbl mode-certified nothing pol (λ _ → false) (just 3) "M#f" []
  ≡ step-delta id-body (just 2)
delta-unfolds-and-spends = refl

delta-step-native : _⇝_ sig (tm-global "M#f") id-body
delta-step-native =
  step-head-delta-sound {btbl} {mode-certified} {nothing} {pol} {sig} {λ _ → false} {just 3} {"M#f"} {[]}
    pol-agrees delta-unfolds-and-spends

-- 3. Nested budget save/restore preserves outer budget:
nested-restores-3 :
  proj₁ (with-nested-budget (just 3) (just 0) spend-fuel) ≡ just 3
nested-restores-3 = nested-budget-restored (just 3) (just 0) spend-fuel

------------------------------------------------------------------------
-- Negative controls
------------------------------------------------------------------------

-- 1. Zero fuel exhausts on δ-unfold:
zero-fuel-exhausts :
  step-head btbl mode-certified nothing pol (λ _ → false) (just 0) "M#f" []
  ≡ step-exhausted
zero-fuel-exhausts = refl

-- 2. Stuck-fold predicate keeps global folded without spending fuel:
stuck-fold-keeps-budget :
  lazy-unfold mode-certified nothing pol (λ _ → true) (just 3) "M#f"
  ≡ lazy-folded (just 3)
stuck-fold-keeps-budget = stuck-stays-folded mode-certified nothing pol (λ _ → true) (just 3) "M#f" id-body refl refl

-- 3. Division by zero stays stuck:
div-zero-stays-stuck :
  step-head btbl mode-certified nothing pol (λ _ → false) (just 3)
    "Std#div" (tm-int_lit (pos 5) ∷ tm-int_lit (pos 0) ∷ [])
  ≡ step-stuck (just 3)
div-zero-stays-stuck = refl

-- 4. `mode-none` refuses δ-unfold:
mode-none-refuses :
  step-head btbl mode-none nothing pol (λ _ → false) (just 3) "M#f" []
  ≡ step-stuck (just 3)
mode-none-refuses = refl
