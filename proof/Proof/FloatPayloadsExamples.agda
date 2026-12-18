------------------------------------------------------------------------
-- M7a Float Payloads: Positive & Negative Controls
------------------------------------------------------------------------
module Proof.FloatPayloadsExamples where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (¬_)

open import Core.Syntax using (pos; negsuc)
open import Core.FloatPayloads
  using (FloatPayload; fl-finite; fl-neg-zero; fl-pos-inf; fl-neg-inf; fl-nan;
         SupportedFloat; nan-excluded; pos-inf-excluded; neg-zero-excluded;
         finite-payload-distinct;
         fop-add; fop-div; fop-lt; FloatVal; fv-float; fv-bool;
         ffolded; fstuck; fold-float; float-div-zero-stuck; float-nan-lhs-stuck)

-- 1.5 = 15 × 10^-1, 2.0 = 20 × 10^-1, 3.5 = 35 × 10^-1, 3.6 = 36 × 10^-1.
fl-1·5 : FloatPayload
fl-1·5 = fl-finite (pos 15) (negsuc 0)

fl-2·0 : FloatPayload
fl-2·0 = fl-finite (pos 20) (negsuc 0)

fl-3·5 : FloatPayload
fl-3·5 = fl-finite (pos 35) (negsuc 0)

fl-3·6 : FloatPayload
fl-3·6 = fl-finite (pos 36) (negsuc 0)

-- Positive 1: `1.5 + 2.0 = 3.5` (payload-preserving fold):
add-1·5-2·0 : fold-float fop-add (fl-1·5 ∷ fl-2·0 ∷ []) ≡ ffolded (fv-float fl-3·5)
add-1·5-2·0 = refl

-- Positive 2: `1.5 < 2.0 = true`:
lt-1·5-2·0 : fold-float fop-lt (fl-1·5 ∷ fl-2·0 ∷ []) ≡ ffolded (fv-bool true)
lt-1·5-2·0 = refl

-- Negative 1: distinct payloads `3.5 ≢ 3.6` (no payload erasure):
fl-3·5-neq-3·6 : fl-3·5 ≢ fl-3·6
fl-3·5-neq-3·6 = finite-payload-distinct (λ ())

-- Negative 2: division by `0.0` stays stuck:
div-0·0-stuck :
  fold-float fop-div (fl-3·5 ∷ fl-finite (pos 0) (negsuc 0) ∷ []) ≡ fstuck
div-0·0-stuck = float-div-zero-stuck (pos 35) (negsuc 0) (negsuc 0)

-- Negative 3: `NaN`, `+Inf`, and `-0.0` are excluded and stay stuck:
no-nan : ¬ SupportedFloat fl-nan
no-nan = nan-excluded

no-pos-inf : ¬ SupportedFloat fl-pos-inf
no-pos-inf = pos-inf-excluded

no-neg-zero : ¬ SupportedFloat fl-neg-zero
no-neg-zero = neg-zero-excluded

nan-add-stuck : fold-float fop-add (fl-nan ∷ fl-2·0 ∷ []) ≡ fstuck
nan-add-stuck = float-nan-lhs-stuck fop-add fl-2·0
