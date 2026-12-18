------------------------------------------------------------------------
-- M7a First-Class Universe Level Terms: Positive & Negative Controls
------------------------------------------------------------------------
module Proof.LevelTermsExamples where

open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; _+_; _⊔_)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Core.Universe using (finite; _≤ˡ_)
open import Core.LevelTerms
  using (LevelExpr; level-expr; lvl-zero; lvl-closed; lvl-var; lvl-suc; lvl-max;
         eval-level; to-universe; eval-lvl-closed; eval-lvl-suc; eval-lvl-max;
         lvl-max-left; lvl-max-right; lvl-leq-to-universe; no-type-in-type;
         LevelTerm; lt-level-type; lt-level-value; lt-type; lt-type-limit;
         LevelTermTyped; ltt-level-type; ltt-level-value; ltt-type; ltt-type-limit;
         erase-level-term; level-term-erases)
open import Core.TypedErasure using (e-atom)

-- Canonicalization: `max(u + 1, u + 3)` deduplicates to `u + 3`.
u-plus-1 : LevelExpr
u-plus-1 = lvl-suc (lvl-var 0)

u-plus-3 : LevelExpr
u-plus-3 = lvl-suc (lvl-suc (lvl-suc (lvl-var 0)))

max-dedups : lvl-max u-plus-1 u-plus-3 ≡ level-expr 3 ((0 , 3) ∷ [])
max-dedups = refl

-- Semantic faithfulness for arbitrary valuation `ρ`:
max-sem-faithful : ∀ ρ →
  eval-level ρ (lvl-max u-plus-1 u-plus-3) ≡ eval-level ρ u-plus-1 ⊔ eval-level ρ u-plus-3
max-sem-faithful ρ = eval-lvl-max ρ u-plus-1 u-plus-3

-- Cumulativity into `Core.Universe._≤ˡ_`:
max-cumul-left : ∀ ρ → to-universe ρ u-plus-1 ≤ˡ to-universe ρ (lvl-max u-plus-1 u-plus-3)
max-cumul-left = lvl-leq-to-universe {u-plus-1} {lvl-max u-plus-1 u-plus-3} (lvl-max-left u-plus-1 u-plus-3)

-- First-class level term typing:
level-type-at-omega0 : LevelTermTyped lt-level-type (lt-type-limit 0)
level-type-at-omega0 = ltt-level-type

level-val-has-level-type : LevelTermTyped (lt-level-value u-plus-1) lt-level-type
level-val-has-level-type = ltt-level-value

type-predicative : LevelTermTyped (lt-type u-plus-1) (lt-type (lvl-suc u-plus-1))
type-predicative = ltt-type

-- Compile-time-only erasure:
level-val-erases : erase-level-term (lt-level-value u-plus-1) ≡ e-atom "cure_erased"
level-val-erases = level-term-erases (lt-level-value u-plus-1)

-- Negative control: `{:level_type}` does NOT live in any finite `Type(L)`.
level-type-not-finite : ∀ L → ¬ LevelTermTyped lt-level-type (lt-type L)
level-type-not-finite _ ()
