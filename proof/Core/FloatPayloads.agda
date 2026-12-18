------------------------------------------------------------------------
-- M7a (Float Payloads & Builtin Float Operations):
--
-- Mirrors `lib/cure/core/eval.ex` / `normalise.ex` float folding and
-- `proof/PLAN.md` §12 (M7a):
--
--   1. `FloatPayload` carries explicit finite mantissa/exponent payloads
--      (`fl-finite m e`) alongside explicitly classified non-finite /
--      signed-zero host payloads (`fl-neg-zero`, `fl-pos-inf`,
--      `fl-neg-inf`, `fl-nan`) — payloads are NEVER erased.
--   2. `SupportedFloat` restricts the admitted kernel fragment strictly
--      to `fl-finite` payloads, with `nan-excluded`, `pos-inf-excluded`,
--      `neg-inf-excluded`, and `neg-zero-excluded` pinning exclusions.
--   3. `fold-float` models saturated float arithmetic (`+`, `-`, `*`,
--      `/`, unary `-`) and comparisons (`==`, `<`, `<=`) with:
--        * non-finite / wrong-arity / non-supported rejection (`fstuck`),
--        * zero-divisor safety (`float-div-zero-stuck`, K2 §G.1 rule 1),
--        * exact result typing (`fold-float-typed`), and
--        * closure under `SupportedFloat` (no fold ever fabricates
--          `NaN` or `±Inf`).
------------------------------------------------------------------------
module Core.FloatPayloads where

open import Data.Bool using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Core.Syntax using (Term; ℤ′; pos; negsuc; tm-float_type)
open import Core.BuiltinOps
  using (bool-ty; bool-lit; _≟ℤ_; negℤ; addℤ; subℤ; mulℤ; divℤ;
         eqℤ; ltℤ; leℤ; is-zeroℤ)

------------------------------------------------------------------------
-- 1. Faithful Float Payload Carrier & Explicit Exclusions
------------------------------------------------------------------------

-- Represents a finite decimal/scaled float `mantissa × 10^scale` (for
-- exact payload-preserving modeling without erasing payloads), plus the
-- four IEEE-754 special payloads that are explicitly excluded from the
-- kernel's pure definitional equality fragment.
data FloatPayload : Set where
  fl-finite   : ℤ′ → ℤ′ → FloatPayload
  fl-neg-zero : FloatPayload
  fl-pos-inf  : FloatPayload
  fl-neg-inf  : FloatPayload
  fl-nan      : FloatPayload

SupportedFloat : FloatPayload → Set
SupportedFloat (fl-finite _ _) = ⊤
SupportedFloat fl-neg-zero     = ⊥
SupportedFloat fl-pos-inf      = ⊥
SupportedFloat fl-neg-inf      = ⊥
SupportedFloat fl-nan          = ⊥

nan-excluded      : ¬ SupportedFloat fl-nan
nan-excluded ()

pos-inf-excluded  : ¬ SupportedFloat fl-pos-inf
pos-inf-excluded ()

neg-inf-excluded  : ¬ SupportedFloat fl-neg-inf
neg-inf-excluded ()

neg-zero-excluded : ¬ SupportedFloat fl-neg-zero
neg-zero-excluded ()

-- Distinct finite payloads are NEVER equated (no payload erasure).
finite-payload-distinct : ∀ {m₁ m₂ e₁ e₂}
  → m₁ ≢ m₂ → fl-finite m₁ e₁ ≢ fl-finite m₂ e₂
finite-payload-distinct neq refl = neq refl

-- Zero test on a finite payload (`mantissa == 0`).
is-zero-finite : ℤ′ → Bool
is-zero-finite = is-zeroℤ

------------------------------------------------------------------------
-- 2. Float Builtin Operations & Saturated Folding
------------------------------------------------------------------------

data FloatOp : Set where
  fop-add fop-sub fop-mul fop-div : FloatOp
  fop-neg                         : FloatOp
  fop-eq fop-lt fop-le            : FloatOp

fop-result-type : FloatOp → Term
fop-result-type fop-add = tm-float_type
fop-result-type fop-sub = tm-float_type
fop-result-type fop-mul = tm-float_type
fop-result-type fop-div = tm-float_type
fop-result-type fop-neg = tm-float_type
fop-result-type fop-eq  = bool-ty
fop-result-type fop-lt  = bool-ty
fop-result-type fop-le  = bool-ty

data FloatVal : Set where
  fv-float : FloatPayload → FloatVal
  fv-bool  : Bool → FloatVal

data FloatFoldResult : Set where
  ffolded : FloatVal → FloatFoldResult
  fstuck  : FloatFoldResult

private
  as-finite : FloatPayload → Maybe (ℤ′ × ℤ′)
  as-finite (fl-finite m e) = just (m , e)
  as-finite _               = nothing

-- Saturated float folding on same-scale finite payloads (and general
-- multiplication/division/negation). Any non-finite payload, mismatched
-- scale (for add/sub/cmp), wrong arity, or zero divisor stays `fstuck`.
fold-float : FloatOp → List FloatPayload → FloatFoldResult
fold-float fop-neg (p ∷ []) with as-finite p
... | just (m , e) = ffolded (fv-float (fl-finite (negℤ m) e))
... | nothing      = fstuck
fold-float fop-add (p₁ ∷ p₂ ∷ []) with as-finite p₁ | as-finite p₂
... | just (m₁ , e₁) | just (m₂ , e₂) with e₁ ≟ℤ e₂
...   | yes _ = ffolded (fv-float (fl-finite (addℤ m₁ m₂) e₁))
...   | no  _ = fstuck
fold-float fop-add (_ ∷ _ ∷ []) | _ | _ = fstuck
fold-float fop-sub (p₁ ∷ p₂ ∷ []) with as-finite p₁ | as-finite p₂
... | just (m₁ , e₁) | just (m₂ , e₂) with e₁ ≟ℤ e₂
...   | yes _ = ffolded (fv-float (fl-finite (subℤ m₁ m₂) e₁))
...   | no  _ = fstuck
fold-float fop-sub (_ ∷ _ ∷ []) | _ | _ = fstuck
fold-float fop-mul (p₁ ∷ p₂ ∷ []) with as-finite p₁ | as-finite p₂
... | just (m₁ , e₁) | just (m₂ , e₂) = ffolded (fv-float (fl-finite (mulℤ m₁ m₂) (addℤ e₁ e₂)))
... | _              | _              = fstuck
fold-float fop-div (p₁ ∷ p₂ ∷ []) with as-finite p₁ | as-finite p₂
... | just (m₁ , e₁) | just (m₂ , e₂) with divℤ m₁ m₂
...   | just q  = ffolded (fv-float (fl-finite q (subℤ e₁ e₂)))
...   | nothing = fstuck
fold-float fop-div (_ ∷ _ ∷ []) | _ | _ = fstuck
fold-float fop-eq (p₁ ∷ p₂ ∷ []) with as-finite p₁ | as-finite p₂
... | just (m₁ , e₁) | just (m₂ , e₂) with e₁ ≟ℤ e₂
...   | yes _ = ffolded (fv-bool (eqℤ m₁ m₂))
...   | no  _ = fstuck
fold-float fop-eq (_ ∷ _ ∷ []) | _ | _ = fstuck
fold-float fop-lt (p₁ ∷ p₂ ∷ []) with as-finite p₁ | as-finite p₂
... | just (m₁ , e₁) | just (m₂ , e₂) with e₁ ≟ℤ e₂
...   | yes _ = ffolded (fv-bool (ltℤ m₁ m₂))
...   | no  _ = fstuck
fold-float fop-lt (_ ∷ _ ∷ []) | _ | _ = fstuck
fold-float fop-le (p₁ ∷ p₂ ∷ []) with as-finite p₁ | as-finite p₂
... | just (m₁ , e₁) | just (m₂ , e₂) with e₁ ≟ℤ e₂
...   | yes _ = ffolded (fv-bool (leℤ m₁ m₂))
...   | no  _ = fstuck
fold-float fop-le (_ ∷ _ ∷ []) | _ | _ = fstuck
fold-float _ _ = fstuck

------------------------------------------------------------------------
-- 3. Soundness Theorems (Typing, Finiteness, Zero-Divisor, NaN Safety)
------------------------------------------------------------------------

data FloatValTyped : FloatVal → Term → Set where
  fvt-float : ∀ {p} → SupportedFloat p → FloatValTyped (fv-float p) tm-float_type
  fvt-bool  : ∀ {b} → FloatValTyped (fv-bool b) bool-ty

-- Zero-divisor safety (K2 §G.1 rule 1): division by `0.0` ALWAYS stays stuck.
float-div-zero-stuck : ∀ m e₁ e₂ →
  fold-float fop-div (fl-finite m e₁ ∷ fl-finite (pos 0) e₂ ∷ []) ≡ fstuck
float-div-zero-stuck _ _ _ = refl

-- NaN safety: `fl-nan` NEVER folds under any binary operation.
float-nan-lhs-stuck : ∀ op b →
  fold-float op (fl-nan ∷ b ∷ []) ≡ fstuck
float-nan-lhs-stuck fop-add _ = refl
float-nan-lhs-stuck fop-sub _ = refl
float-nan-lhs-stuck fop-mul _ = refl
float-nan-lhs-stuck fop-div _ = refl
float-nan-lhs-stuck fop-neg _ = refl
float-nan-lhs-stuck fop-eq  _ = refl
float-nan-lhs-stuck fop-lt  _ = refl
float-nan-lhs-stuck fop-le  _ = refl

-- Result-type & finiteness soundness: EVERY `ffolded res` produced by
-- `fold-float` has the exact declared `fop-result-type op` AND (if a
-- float) is guaranteed to satisfy `SupportedFloat` (finite!).
private
  ffolded-inj : ∀ {v₁ v₂} → ffolded v₁ ≡ ffolded v₂ → v₁ ≡ v₂
  ffolded-inj refl = refl

fold-float-typed :
    ∀ op args res
  → fold-float op args ≡ ffolded res
  → FloatValTyped res (fop-result-type op)
fold-float-typed fop-neg (p ∷ []) res eq with as-finite p
... | just _  with ffolded-inj eq
... | refl = fvt-float tt
fold-float-typed fop-neg (_ ∷ []) _ () | nothing
fold-float-typed fop-neg [] _ ()
fold-float-typed fop-neg (_ ∷ _ ∷ _) _ ()
fold-float-typed fop-add (p₁ ∷ p₂ ∷ []) res eq with as-finite p₁ | as-finite p₂
... | just (_ , e₁) | just (_ , e₂) with e₁ ≟ℤ e₂
...   | yes _ with ffolded-inj eq
...   | refl = fvt-float tt
fold-float-typed fop-add (_ ∷ _ ∷ []) _ () | just _  | just _  | no _
fold-float-typed fop-add (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-float-typed fop-add (_ ∷ _ ∷ []) _ () | nothing | _
fold-float-typed fop-add [] _ ()
fold-float-typed fop-add (_ ∷ []) _ ()
fold-float-typed fop-add (_ ∷ _ ∷ _ ∷ _) _ ()
fold-float-typed fop-sub (p₁ ∷ p₂ ∷ []) res eq with as-finite p₁ | as-finite p₂
... | just (_ , e₁) | just (_ , e₂) with e₁ ≟ℤ e₂
...   | yes _ with ffolded-inj eq
...   | refl = fvt-float tt
fold-float-typed fop-sub (_ ∷ _ ∷ []) _ () | just _  | just _  | no _
fold-float-typed fop-sub (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-float-typed fop-sub (_ ∷ _ ∷ []) _ () | nothing | _
fold-float-typed fop-sub [] _ ()
fold-float-typed fop-sub (_ ∷ []) _ ()
fold-float-typed fop-sub (_ ∷ _ ∷ _ ∷ _) _ ()
fold-float-typed fop-mul (p₁ ∷ p₂ ∷ []) res eq with as-finite p₁ | as-finite p₂
... | just _ | just _ with ffolded-inj eq
... | refl = fvt-float tt
fold-float-typed fop-mul (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-float-typed fop-mul (_ ∷ _ ∷ []) _ () | nothing | _
fold-float-typed fop-mul [] _ ()
fold-float-typed fop-mul (_ ∷ []) _ ()
fold-float-typed fop-mul (_ ∷ _ ∷ _ ∷ _) _ ()
fold-float-typed fop-div (p₁ ∷ p₂ ∷ []) res eq with as-finite p₁ | as-finite p₂
... | just (m₁ , _) | just (m₂ , _) with divℤ m₁ m₂
...   | just _ with ffolded-inj eq
...   | refl = fvt-float tt
fold-float-typed fop-div (_ ∷ _ ∷ []) _ () | just _  | just _  | nothing
fold-float-typed fop-div (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-float-typed fop-div (_ ∷ _ ∷ []) _ () | nothing | _
fold-float-typed fop-div [] _ ()
fold-float-typed fop-div (_ ∷ []) _ ()
fold-float-typed fop-div (_ ∷ _ ∷ _ ∷ _) _ ()
fold-float-typed fop-eq (p₁ ∷ p₂ ∷ []) res eq with as-finite p₁ | as-finite p₂
... | just (_ , e₁) | just (_ , e₂) with e₁ ≟ℤ e₂
...   | yes _ with ffolded-inj eq
...   | refl = fvt-bool
fold-float-typed fop-eq (_ ∷ _ ∷ []) _ () | just _  | just _  | no _
fold-float-typed fop-eq (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-float-typed fop-eq (_ ∷ _ ∷ []) _ () | nothing | _
fold-float-typed fop-eq [] _ ()
fold-float-typed fop-eq (_ ∷ []) _ ()
fold-float-typed fop-eq (_ ∷ _ ∷ _ ∷ _) _ ()
fold-float-typed fop-lt (p₁ ∷ p₂ ∷ []) res eq with as-finite p₁ | as-finite p₂
... | just (_ , e₁) | just (_ , e₂) with e₁ ≟ℤ e₂
...   | yes _ with ffolded-inj eq
...   | refl = fvt-bool
fold-float-typed fop-lt (_ ∷ _ ∷ []) _ () | just _  | just _  | no _
fold-float-typed fop-lt (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-float-typed fop-lt (_ ∷ _ ∷ []) _ () | nothing | _
fold-float-typed fop-lt [] _ ()
fold-float-typed fop-lt (_ ∷ []) _ ()
fold-float-typed fop-lt (_ ∷ _ ∷ _ ∷ _) _ ()
fold-float-typed fop-le (p₁ ∷ p₂ ∷ []) res eq with as-finite p₁ | as-finite p₂
... | just (_ , e₁) | just (_ , e₂) with e₁ ≟ℤ e₂
...   | yes _ with ffolded-inj eq
...   | refl = fvt-bool
fold-float-typed fop-le (_ ∷ _ ∷ []) _ () | just _  | just _  | no _
fold-float-typed fop-le (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-float-typed fop-le (_ ∷ _ ∷ []) _ () | nothing | _
fold-float-typed fop-le [] _ ()
fold-float-typed fop-le (_ ∷ []) _ ()
fold-float-typed fop-le (_ ∷ _ ∷ _ ∷ _) _ ()
