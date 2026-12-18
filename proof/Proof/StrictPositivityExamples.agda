------------------------------------------------------------------------
-- M11 Positive & Negative Controls: Semantic Strict Positivity
--
-- Exercises `Core.StrictPositivity` on:
--   * Positive: `Nat`, `List`, nested `Rose` via `List Rose`,
--     higher-order positive `(Nat → Rose)`, beta-redex normalization,
--     and covariant functoriality `sp-map`.
--   * Negative: direct negative `Bad → Empty` (both checker refusal
--     and semantic impossibility), self-argument occurrence
--     `BadArg (BadArg → Empty)`, nested negative `Neg NegBad`,
--     opaque/constructorless carrier `OpaqueWrap OpaqueBad`, and
--     through-constructor negative (`Wrap → Empty` where `Wrap` holds
--     `HiddenBad`).
------------------------------------------------------------------------
module Proof.StrictPositivityExamples where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; suc)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Core.Grade using (unrestricted)
open import Core.Syntax
  using (Term; tm-var; tm-pi; tm-lam; tm-app; tm-data; tm-int_type)
open import Core.StrictPositivity
  using (FamilySpec; family-spec; PosEnv;
         StrictlyPositive; FamilyPositive;
         check-strictly-positive; check-family-positive;
         check-family-positive-sound;
         pi-domain-self-impossible; opaque-nested-rejected;
         SimpleSP; ssp-self; ssp-const; ssp-arrow; ⟦_⟧; sp-map)

------------------------------------------------------------------------
-- Positive family fixtures
------------------------------------------------------------------------

nat-ty : Term
nat-ty = tm-data "Nat" [] []

empty-ty : Term
empty-ty = tm-data "Empty" [] []

fam-Empty : FamilySpec
fam-Empty = family-spec "Empty" 0 0 false []

fam-Nat : FamilySpec
fam-Nat = family-spec "Nat" 0 0 false ([] ∷ (nat-ty ∷ []) ∷ [])

-- `List A`: 1 parameter (index 0 in field 0, index 1 in field 1).
fam-List : FamilySpec
fam-List =
  family-spec "List" 1 0 false
    ( []
    ∷ (tm-var 0 ∷ tm-data "List" (tm-var 1 ∷ []) [] ∷ [])
    ∷ [] )

-- `Rose`: `Leaf Nat | Node (List Rose)` — nested strictly positive!
fam-Rose : FamilySpec
fam-Rose =
  family-spec "Rose" 0 0 false
    ( (nat-ty ∷ [])
    ∷ (tm-data "List" (tm-data "Rose" [] [] ∷ []) [] ∷ [])
    ∷ [] )

-- Higher-order positive: `HORose` with field `Nat → HORose`.
fam-HORose : FamilySpec
fam-HORose =
  family-spec "HORose" 0 0 false
    ( (tm-pi unrestricted nat-ty (tm-data "HORose" [] []) ∷ [])
    ∷ [] )

-- Beta-redex positive: `BetaFam` with field `((λ _ → BetaFam) Int)`.
fam-BetaFam : FamilySpec
fam-BetaFam =
  family-spec "BetaFam" 0 0 false
    ( (tm-app (tm-lam unrestricted tm-int_type (tm-data "BetaFam" [] [])) tm-int_type ∷ [])
    ∷ [] )

pos-env : PosEnv
pos-env = fam-Empty ∷ fam-Nat ∷ fam-List ∷ fam-Rose ∷ fam-HORose ∷ fam-BetaFam ∷ []

nat-check-ok : check-family-positive 5 pos-env "Nat" ≡ true
nat-check-ok = refl

nat-positive : FamilyPositive pos-env "Nat"
nat-positive = check-family-positive-sound 5 pos-env "Nat" nat-check-ok

rose-check-ok : check-family-positive 5 pos-env "Rose" ≡ true
rose-check-ok = refl

rose-positive : FamilyPositive pos-env "Rose"
rose-positive = check-family-positive-sound 5 pos-env "Rose" rose-check-ok

horose-check-ok : check-family-positive 5 pos-env "HORose" ≡ true
horose-check-ok = refl

horose-positive : FamilyPositive pos-env "HORose"
horose-positive = check-family-positive-sound 5 pos-env "HORose" horose-check-ok

betafam-check-ok : check-family-positive 5 pos-env "BetaFam" ≡ true
betafam-check-ok = refl

betafam-positive : FamilyPositive pos-env "BetaFam"
betafam-positive = check-family-positive-sound 5 pos-env "BetaFam" betafam-check-ok

-- Covariant functoriality witness on `Nat → Self`:
ho-simple-sp : SimpleSP "Self" (tm-pi unrestricted nat-ty (tm-data "Self" [] []))
ho-simple-sp = ssp-arrow refl ssp-self

ho-fmap-example : (ℕ → ℕ) → (⊤ → ℕ) → (⊤ → ℕ)
ho-fmap-example = sp-map {Base = λ _ → ⊤} ho-simple-sp

------------------------------------------------------------------------
-- Negative family fixtures (all must be rejected!)
------------------------------------------------------------------------

-- 1. Direct negative occurrence: `Bad` has constructor field `Bad → Empty`.
fam-Bad : FamilySpec
fam-Bad =
  family-spec "Bad" 0 0 false
    ( (tm-pi unrestricted (tm-data "Bad" [] []) empty-ty ∷ [])
    ∷ [] )

-- 2. Self-argument occurrence: `BadArg` has `BadArg (BadArg → Empty)`.
fam-BadArg : FamilySpec
fam-BadArg =
  family-spec "BadArg" 0 0 false
    ( (tm-data "BadArg" (tm-pi unrestricted (tm-data "BadArg" [] []) empty-ty ∷ []) [] ∷ [])
    ∷ [] )

-- 3. Nested negative carrier: `Neg t = MkNeg (t → Empty)` and `NegBad = Mk (Neg NegBad)`.
fam-Neg : FamilySpec
fam-Neg =
  family-spec "Neg" 1 0 false
    ( (tm-pi unrestricted (tm-var 0) empty-ty ∷ [])
    ∷ [] )

fam-NegBad : FamilySpec
fam-NegBad =
  family-spec "NegBad" 0 0 false
    ( (tm-data "Neg" (tm-data "NegBad" [] [] ∷ []) [] ∷ [])
    ∷ [] )

-- 4. Opaque carrier: `OpaqueWrap` is opaque (unknown parameter polarity).
fam-OpaqueWrap : FamilySpec
fam-OpaqueWrap = family-spec "OpaqueWrap" 1 0 true []

fam-OpaqueBad : FamilySpec
fam-OpaqueBad =
  family-spec "OpaqueBad" 0 0 false
    ( (tm-data "OpaqueWrap" (tm-data "OpaqueBad" [] [] ∷ []) [] ∷ [])
    ∷ [] )

-- 5. Through-constructor negative: `Wrap` contains `HiddenBad`, and
--    `HiddenBad` puts `Wrap` in an arrow domain (`Wrap → Empty`).
fam-Wrap : FamilySpec
fam-Wrap =
  family-spec "Wrap" 0 0 false
    ( (tm-data "HiddenBad" [] [] ∷ [])
    ∷ [] )

fam-HiddenBad : FamilySpec
fam-HiddenBad =
  family-spec "HiddenBad" 0 0 false
    ( (tm-pi unrestricted (tm-data "Wrap" [] []) empty-ty ∷ [])
    ∷ [] )

neg-env : PosEnv
neg-env =
  fam-Empty ∷ fam-Bad ∷ fam-BadArg ∷ fam-Neg ∷ fam-NegBad ∷
  fam-OpaqueWrap ∷ fam-OpaqueBad ∷ fam-Wrap ∷ fam-HiddenBad ∷ []

bad-rejected : check-family-positive 5 neg-env "Bad" ≡ false
bad-rejected = refl

bad-semantically-impossible :
  ¬ StrictlyPositive neg-env [] "Bad" (tm-pi unrestricted (tm-data "Bad" [] []) empty-ty)
bad-semantically-impossible = pi-domain-self-impossible

badarg-rejected : check-family-positive 5 neg-env "BadArg" ≡ false
badarg-rejected = refl

negbad-rejected : check-family-positive 5 neg-env "NegBad" ≡ false
negbad-rejected = refl

opaque-rejected : check-family-positive 5 neg-env "OpaqueBad" ≡ false
opaque-rejected = refl

opaque-rejected-all-fuel : ∀ fuel →
  check-strictly-positive fuel neg-env [] "OpaqueBad"
    (tm-data "OpaqueWrap" (tm-data "OpaqueBad" [] [] ∷ []) []) ≡ false
opaque-rejected-all-fuel fuel =
  opaque-nested-rejected fuel neg-env [] "OpaqueBad" "OpaqueWrap"
    (tm-data "OpaqueBad" [] [] ∷ []) []
    (λ ()) refl refl refl

hidden-bad-rejected : check-family-positive 5 neg-env "HiddenBad" ≡ false
hidden-bad-rejected = refl
