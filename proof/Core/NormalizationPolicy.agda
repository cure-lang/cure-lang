------------------------------------------------------------------------
-- M5a (Operational Normalization Completion):
--
-- Extends `Core.DeltaPolicy` with the remaining operational policy
-- mechanisms from `lib/cure/core/normalise.ex`:
--
--   1. Dynamic fuel budget (`Budget = Maybe ℕ`), `spend-fuel`
--      (`normalise.ex:464-476`), strict fuel decrease
--      (`spend-fuel-decreases`), zero-fuel exhaustion
--      (`spend-fuel-zero-exhausts`), and nested budget save/restore
--      (`nested-budget-restored`).
--   2. Lazy unfolding / stuck-case folding (`lazy-unfold`) with native
--      δ-step soundness (`lazy-unfold-sound`): keeping a stuck case or
--      identical-neutral self-loop folded only narrows the native rule.
--   3. Unified global-or-builtin dispatch (`step-head`) connecting
--      `Core.BuiltinOps.fold-registered` and `Core.DeltaPolicy.policy-unfold`,
--      proving `step-head-sound`: every builtin fold is result-typed
--      (`LitResultTyped`) and every δ-unfold is a native `_⇝_` step.
------------------------------------------------------------------------
module Core.NormalizationPolicy where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; s≤s)
open import Data.Nat.Properties using (n<1+n)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)

open import Core.Syntax using (Name; Term; tm-global)
open import Core.Reduction using (Signature; _⇝_)
open import Core.DeltaPolicy
  using (DeltaMode; Allow; Policy; Agrees; policy-unfold; policy-sound)
open import Core.BuiltinOps
  using (BuiltinOp; BuiltinTable; FoldResult; folded; stuck;
         fold-builtin; fold-registered; fold-builtin-typed;
         LitResultTyped; op-result-type)

------------------------------------------------------------------------
-- 1. Fuel counter arithmetic & nested dynamic budget save/restore
------------------------------------------------------------------------

-- `nothing` = unbounded; `just n` = at most `n` δ-unfolds remaining.
Budget : Set
Budget = Maybe ℕ

data FuelOutcome : Set where
  fuel-ok        : Budget → FuelOutcome
  fuel-exhausted : FuelOutcome

-- Mirrors `Normalise.spend_fuel/1` (`normalise.ex:464-476`).
spend-fuel : Budget → FuelOutcome
spend-fuel nothing        = fuel-ok nothing
spend-fuel (just zero)    = fuel-exhausted
spend-fuel (just (suc n)) = fuel-ok (just n)

-- Zero fuel always exhausts.
spend-fuel-zero-exhausts : spend-fuel (just zero) ≡ fuel-exhausted
spend-fuel-zero-exhausts = refl

-- Spending from a bounded budget strictly decreases the remaining fuel.
spend-fuel-decreases : ∀ n b → spend-fuel (just n) ≡ fuel-ok b
  → Σ ℕ (λ m → (b ≡ just m) × (m < n))
spend-fuel-decreases zero    _ ()
spend-fuel-decreases (suc n) .(just n) refl = n , (refl , n<1+n n)

-- Nested dynamic budget save/restore: running an inner computation with
-- its own `inner` budget always restores the caller's `outer` budget.
with-nested-budget : ∀ {A : Set} → Budget → Budget → (Budget → A) → Budget × A
with-nested-budget outer inner f = outer , f inner

nested-budget-restored : ∀ {A : Set} (outer inner : Budget) (f : Budget → A)
  → Data.Product.proj₁ (with-nested-budget outer inner f) ≡ outer
nested-budget-restored _ _ _ = refl

------------------------------------------------------------------------
-- 2. Lazy unfolding / stuck-case folding
------------------------------------------------------------------------

data LazyOutcome : Set where
  lazy-unfolded  : Term → Budget → LazyOutcome
  lazy-folded    : Budget → LazyOutcome
  lazy-exhausted : LazyOutcome

-- `is-stuck-fold` models the kernel's lazy-unfolding / identical-neutral
-- check: returning `true` keeps the application folded instead of
-- re-exposing a stuck eliminator or looping on a self-identity.
lazy-unfold :
    DeltaMode → Allow → Policy → (Term → Bool)
  → Budget → Name → LazyOutcome
lazy-unfold mode allow policy is-stuck-fold budget name
  with policy-unfold mode allow policy name
... | nothing = lazy-folded budget
... | just body with is-stuck-fold body
... | true  = lazy-folded budget
... | false with spend-fuel budget
... | fuel-exhausted = lazy-exhausted
... | fuel-ok next   = lazy-unfolded body next

-- Soundness: EVERY `lazy-unfolded body next` is a native δ step.
lazy-unfold-sound :
    ∀ mode {allow policy sig is-stuck-fold budget name body next}
  → Agrees policy sig
  → lazy-unfold mode allow policy is-stuck-fold budget name ≡ lazy-unfolded body next
  → _⇝_ sig (tm-global name) body
lazy-unfold-sound mode {allow} {policy} {sig} {is-stuck-fold} {budget} {name} {body} {next}
  agrees eq with policy-unfold mode allow policy name in pu
... | nothing = ⊥-elim (lf≢lu eq)
  where
    lf≢lu : ∀ {b t b′} → lazy-folded b ≡ lazy-unfolded t b′ → ⊥
    lf≢lu ()
... | just b with is-stuck-fold b
... | true = ⊥-elim (lf≢lu eq)
  where
    lf≢lu : ∀ {bu t bu′} → lazy-folded bu ≡ lazy-unfolded t bu′ → ⊥
    lf≢lu ()
... | false with spend-fuel budget
... | fuel-exhausted = ⊥-elim (le≢lu eq)
  where
    le≢lu : ∀ {t bu′} → lazy-exhausted ≡ lazy-unfolded t bu′ → ⊥
    le≢lu ()
... | fuel-ok _ with eq
... | refl = policy-sound mode agrees pu

-- Negative control: a stuck-fold predicate always keeps the global folded
-- without spending fuel.
stuck-stays-folded :
    ∀ mode allow policy is-stuck-fold budget name body
  → policy-unfold mode allow policy name ≡ just body
  → is-stuck-fold body ≡ true
  → lazy-unfold mode allow policy is-stuck-fold budget name ≡ lazy-folded budget
stuck-stays-folded mode allow policy is-stuck-fold budget name body pu st
  rewrite pu | st = refl

------------------------------------------------------------------------
-- 3. Unified builtin-op + δ-unfolding dispatch
------------------------------------------------------------------------

data HeadStep : Set where
  step-builtin   : Term → Budget → HeadStep
  step-delta     : Term → Budget → HeadStep
  step-stuck     : Budget → HeadStep
  step-exhausted : HeadStep

-- Mirrors `Normalise`'s global head dispatch: registered builtin ops
-- fold first (without consuming δ fuel); otherwise falls back to
-- fuel-gated lazy δ-unfolding.
step-head :
    BuiltinTable → DeltaMode → Allow → Policy → (Term → Bool)
  → Budget → Name → List Term → HeadStep
step-head btbl mode allow policy is-stuck-fold budget name args
  with btbl name
... | just op with fold-builtin op args
...   | folded res = step-builtin res budget
...   | stuck      = step-stuck budget
step-head btbl mode allow policy is-stuck-fold budget name args | nothing
  with lazy-unfold mode allow policy is-stuck-fold budget name
... | lazy-unfolded body next = step-delta body next
... | lazy-folded next        = step-stuck next
... | lazy-exhausted          = step-exhausted

-- Soundness 1: every `step-builtin res` has the exact declared builtin result type.
step-head-builtin-sound :
    ∀ {btbl mode allow policy is-stuck-fold budget name args res next}
  → step-head btbl mode allow policy is-stuck-fold budget name args ≡ step-builtin res next
  → Σ BuiltinOp (λ op → (btbl name ≡ just op) × LitResultTyped res (op-result-type op))
step-head-builtin-sound {btbl} {mode} {allow} {policy} {is-stuck-fold} {budget} {name} {args} eq
  with btbl name
... | just op with fold-builtin op args in fb
...   | folded r with eq
...   | refl = op , (refl , fold-builtin-typed op args r fb)
step-head-builtin-sound eq | just _ | stuck = ⊥-elim (ss≢sb eq)
  where
    ss≢sb : ∀ {b t b′} → step-stuck b ≡ step-builtin t b′ → ⊥
    ss≢sb ()
step-head-builtin-sound {btbl} {mode} {allow} {policy} {is-stuck-fold} {budget} {name} eq | nothing
  with lazy-unfold mode allow policy is-stuck-fold budget name
... | lazy-unfolded _ _ = ⊥-elim (sd≢sb eq)
  where
    sd≢sb : ∀ {t b t′ b′} → step-delta t b ≡ step-builtin t′ b′ → ⊥
    sd≢sb ()
... | lazy-folded _ = ⊥-elim (ss≢sb eq)
  where
    ss≢sb : ∀ {b t b′} → step-stuck b ≡ step-builtin t b′ → ⊥
    ss≢sb ()
... | lazy-exhausted = ⊥-elim (se≢sb eq)
  where
    se≢sb : ∀ {t b′} → step-exhausted ≡ step-builtin t b′ → ⊥
    se≢sb ()

-- Soundness 2: every `step-delta body` is a native δ reduction step.
step-head-delta-sound :
    ∀ {btbl mode allow policy sig is-stuck-fold budget name args body next}
  → Agrees policy sig
  → step-head btbl mode allow policy is-stuck-fold budget name args ≡ step-delta body next
  → _⇝_ sig (tm-global name) body
step-head-delta-sound {btbl} {mode} {allow} {policy} {sig} {is-stuck-fold} {budget} {name} {args}
  agrees eq with btbl name
... | just op with fold-builtin op args
...   | folded _ = ⊥-elim (sb≢sd eq)
  where
    sb≢sd : ∀ {t b t′ b′} → step-builtin t b ≡ step-delta t′ b′ → ⊥
    sb≢sd ()
...   | stuck = ⊥-elim (ss≢sd eq)
  where
    ss≢sd : ∀ {b t b′} → step-stuck b ≡ step-delta t b′ → ⊥
    ss≢sd ()
step-head-delta-sound {btbl} {mode} {allow} {policy} {sig} {is-stuck-fold} {budget} {name} agrees eq | nothing
  with lazy-unfold mode allow policy is-stuck-fold budget name in lu
... | lazy-unfolded _ _ with eq
...   | refl = lazy-unfold-sound mode agrees lu
step-head-delta-sound _ eq | nothing | lazy-folded _ = ⊥-elim (ss≢sd eq)
  where
    ss≢sd : ∀ {b t b′} → step-stuck b ≡ step-delta t b′ → ⊥
    ss≢sd ()
step-head-delta-sound _ eq | nothing | lazy-exhausted = ⊥-elim (se≢sd eq)
  where
    se≢sd : ∀ {t b′} → step-exhausted ≡ step-delta t b′ → ⊥
    se≢sd ()
