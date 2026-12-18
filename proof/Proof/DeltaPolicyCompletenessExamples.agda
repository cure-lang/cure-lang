------------------------------------------------------------------------
-- M5a Delta-Policy Completeness: Positive & Negative Controls
------------------------------------------------------------------------
module Proof.DeltaPolicyCompletenessExamples where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (proj₁; proj₂)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)

open import Core.Syntax using (Name; Term; tm-global; tm-nat_lit)
open import Core.Reduction using (Signature; _⇝_)
open _⇝_ using (δ)
open import Core.DeltaPolicy
  using (mode-certified; Policy; global-info; Agrees; policy-unfold)
open import Core.BuiltinOps using (BuiltinTable)
open import Core.NormalizationPolicy using (step-head; step-delta; step-exhausted)
open import Proof.DeltaPolicyCompleteness
  using (CompleteAgrees; BidirectionalAgrees; bidirectional-agrees;
         policy-certified-complete; delta-iff-certified; step-head-delta-complete)

c-body : Term
c-body = tm-nat_lit 7

pol : Policy
pol n with n ≟ "M#c"
... | yes _ = just (global-info (just c-body) true)
... | no  _ = nothing

sig : Signature
sig = record { body = b ; type-of = λ _ → nothing }
  where
    b : Name → Maybe Term
    b n with n ≟ "M#c"
    ... | yes _ = just c-body
    ... | no  _ = nothing

agrees-s : Agrees pol sig
agrees-s = record { body-agrees = prf }
  where
    prf : ∀ n t → Core.DeltaPolicy.visible-of pol n ≡ just t → Signature.body sig n ≡ just t
    prf n t eq with n ≟ "M#c"
    ... | yes _ = eq
    ... | no  _ with eq
    ... | ()

agrees-c : CompleteAgrees pol sig
agrees-c = record { sig-in-policy = prf }
  where
    prf : ∀ n t → Signature.body sig n ≡ just t → Core.DeltaPolicy.visible-of pol n ≡ just t
    prf n t eq with n ≟ "M#c"
    ... | yes _ = eq
    ... | no  _ with eq
    ... | ()

bi : BidirectionalAgrees pol sig
bi = bidirectional-agrees agrees-s agrees-c

-- Positive 1: native δ step → `policy-unfold mode-certified` succeeds:
native-step : _⇝_ sig (tm-global "M#c") c-body
native-step = δ refl

certified-takes-step : policy-unfold mode-certified nothing pol "M#c" ≡ just c-body
certified-takes-step = proj₁ (delta-iff-certified bi) native-step

-- Positive 2: native δ step → `step-head` takes `step-delta c-body (just 2)`:
empty-btbl : BuiltinTable
empty-btbl _ = nothing

step-head-takes-step :
  step-head empty-btbl mode-certified nothing pol (λ _ → false) (just 3) "M#c" []
  ≡ step-delta c-body (just 2)
step-head-takes-step =
  step-head-delta-complete {empty-btbl} {nothing} {pol} {sig} {λ _ → false} {just 3} {just 2} {"M#c"} {[]} {c-body}
    agrees-c refl refl refl refl native-step

-- Negative control: with fuel 0, completeness precondition fails and `step-head` exhausts:
zero-fuel-blocks :
  step-head empty-btbl mode-certified nothing pol (λ _ → false) (just 0) "M#c" []
  ≡ step-exhausted
zero-fuel-blocks = refl
