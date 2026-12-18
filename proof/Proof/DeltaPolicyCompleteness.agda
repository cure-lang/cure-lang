------------------------------------------------------------------------
-- M5a (Delta-Policy Completeness):
--
-- Proves the converse (completeness) direction for `Core.DeltaPolicy`
-- and `Core.NormalizationPolicy`, closing the final open obligation of
-- M5a in `proof/PLAN.md` §10:
--
--   1. `policy-certified-complete`: every native `_⇝_ sig (tm-global f) body`
--      step is taken by `policy-unfold mode-certified allow policy f`
--      whenever `CompleteAgrees policy sig` and `allowed allow f ≡ true`.
--   2. `policy-reducible-complete`: every native `δ` step on a reducible,
--      allowed global is taken by `policy-unfold mode-reducible`.
--   3. `step-head-delta-complete`: every native `δ` step on a non-builtin,
--      allowed, non-stuck global with positive (or unbounded) fuel is
--      taken by `Core.NormalizationPolicy.step-head`.
--   4. `delta-iff-certified`: exact soundness-and-completeness
--      equivalence between native `_⇝_` on globals and
--      `policy-unfold mode-certified nothing`.
------------------------------------------------------------------------
module Proof.DeltaPolicyCompleteness where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; suc)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import Core.Syntax using (Name; Term; tm-global)
open import Core.Reduction using (Signature; _⇝_)
open _⇝_ using (δ)
open import Core.DeltaPolicy
  using (DeltaMode; mode-certified; mode-reducible; Allow; Policy; GlobalInfo;
         visible; reducible; allowed; visible-of; Agrees;
         policy-unfold; policy-sound)
open import Core.BuiltinOps using (BuiltinTable)
open import Core.NormalizationPolicy
  using (Budget; spend-fuel; fuel-ok; lazy-unfold; lazy-unfolded;
         step-head; step-delta)

------------------------------------------------------------------------
-- Converse agreement hypothesis (M2 representation completeness)
------------------------------------------------------------------------

record CompleteAgrees (policy : Policy) (sig : Signature) : Set where
  field
    sig-in-policy : ∀ name body
      → Signature.body sig name ≡ just body
      → visible-of policy name ≡ just body

open CompleteAgrees public

record BidirectionalAgrees (policy : Policy) (sig : Signature) : Set where
  constructor bidirectional-agrees
  field
    sound-agrees    : Agrees policy sig
    complete-agrees : CompleteAgrees policy sig

open BidirectionalAgrees public

------------------------------------------------------------------------
-- 1. Completeness of `policy-unfold`
------------------------------------------------------------------------

-- Inversion of `_⇝_ sig (tm-global name) body`: the ONLY rule reducing a
-- bare global is `δ`.
global-step-inv : ∀ {sig name body}
  → _⇝_ sig (tm-global name) body
  → Signature.body sig name ≡ just body
global-step-inv (δ eq) = eq

-- Completeness for `mode-certified`:
policy-certified-complete :
    ∀ {allow policy sig name body}
  → CompleteAgrees policy sig
  → allowed allow name ≡ true
  → _⇝_ sig (tm-global name) body
  → policy-unfold mode-certified allow policy name ≡ just body
policy-certified-complete {allow} {policy} {sig} {name} {body} comp al step
  rewrite al = sig-in-policy comp name body (global-step-inv step)

-- Completeness for `mode-reducible`:
policy-reducible-complete :
    ∀ {allow policy sig name info body}
  → allowed allow name ≡ true
  → policy name ≡ just info
  → reducible info ≡ true
  → visible info ≡ just body
  → _⇝_ sig (tm-global name) body
  → policy-unfold mode-reducible allow policy name ≡ just body
policy-reducible-complete {allow} {policy} {name = name} al found red vis _
  rewrite al | found | red = vis

-- Exact iff between native δ-step and unrestricted `mode-certified` unfold:
delta-iff-certified :
    ∀ {policy sig name body}
  → BidirectionalAgrees policy sig
  → (_⇝_ sig (tm-global name) body → policy-unfold mode-certified nothing policy name ≡ just body)
  × (policy-unfold mode-certified nothing policy name ≡ just body → _⇝_ sig (tm-global name) body)
delta-iff-certified {policy} {sig} {name} {body} ba =
  (λ step → policy-certified-complete {nothing} {policy} {sig} {name} {body} (complete-agrees ba) refl step) ,
  (λ eq   → policy-sound mode-certified {nothing} {policy} {sig} {name} {body} (sound-agrees ba) eq)

------------------------------------------------------------------------
-- 2. Completeness of `Core.NormalizationPolicy.step-head`
------------------------------------------------------------------------

step-head-delta-complete :
    ∀ {btbl allow policy sig is-stuck-fold budget next name args body}
  → CompleteAgrees policy sig
  → btbl name ≡ nothing
  → allowed allow name ≡ true
  → is-stuck-fold body ≡ false
  → spend-fuel budget ≡ fuel-ok next
  → _⇝_ sig (tm-global name) body
  → step-head btbl mode-certified allow policy is-stuck-fold budget name args
    ≡ step-delta body next
step-head-delta-complete {btbl} {allow} {policy} {sig} {is-stuck-fold} {budget} {next} {name} {args} {body}
  comp not-bt al not-stuck fuel-ok-eq step
  rewrite not-bt
        | policy-certified-complete {allow} {policy} {sig} {name} {body} comp al step
        | not-stuck
        | fuel-ok-eq = refl
