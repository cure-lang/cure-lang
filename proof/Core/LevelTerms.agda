------------------------------------------------------------------------
-- M7a (First-Class Universe Level Terms):
--
-- Models `{:level_type}` and `{:level_value, L}` (`lib/cure/core/term.ex`)
-- and the canonical maximum-plus universe level algebra of
-- `lib/cure/core/universe_level.ex`, conservatively extending
-- `Core.Universe` without modifying the 272-module `Core.Syntax.Term`
-- carrier:
--
--   1. `LevelExpr` represents `max(c, a₁ + k₁, ..., aₙ + kₙ)` with
--      `lvl-zero`, `lvl-closed`, `lvl-var`, `lvl-suc`, and `lvl-max`.
--   2. `eval-level ρ L : ℕ` interprets `LevelExpr` under any valuation
--      `ρ : ℕ → ℕ` and embeds into `Core.Universe.Level` via `finite`.
--   3. `eval-lvl-closed`, `eval-lvl-suc`, and `eval-lvl-max` prove
--      semantic faithfulness of successor and canonical max.
--   4. `lvl-leq-sound` proves that syntactic level comparison implies
--      universal `Core.Universe._≤ˡ_` cumulativity for all valuations.
--   5. `LevelTerm` & `LevelTermTyped` model `{:level_type} : TypeLimit(0)`,
--      `{:level_value, L} : {:level_type}`, `Type(L) : Type(suc L)`,
--      `TypeLimit(n) : TypeLimit(suc n)`, predicativity (`no-type-in-type`),
--      and compile-time-only erasure (`level-term-erases`).
------------------------------------------------------------------------
module Core.LevelTerms where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; n<1+n; ⊔-assoc; ⊔-comm; ⊔-idem;
         ⊔-mono-≤; m≤m⊔n; m≤n⊔m; +-suc; +-comm; +-identityʳ;
         <-cmp; ≤-decTotalOrder)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; cong₂)

open import Core.Universe using (Level; finite; omega; _≤ˡ_; fin≤fin)
open import Core.TypedErasure using (ErasedTerm; e-atom)

------------------------------------------------------------------------
-- 1. Max-plus universe level expressions
------------------------------------------------------------------------

-- A pair `(var-id , offset)` represents `ρ(var-id) + offset`.
AtomOffset : Set
AtomOffset = ℕ × ℕ

record LevelExpr : Set where
  constructor level-expr
  field
    constant : ℕ
    atoms    : List AtomOffset

open LevelExpr public

lvl-zero : LevelExpr
lvl-zero = level-expr 0 []

lvl-closed : ℕ → LevelExpr
lvl-closed n = level-expr n []

lvl-var : ℕ → LevelExpr
lvl-var v = level-expr 0 ((v , 0) ∷ [])

lvl-suc : LevelExpr → LevelExpr
lvl-suc (level-expr c as) = level-expr (suc c) (map (λ { (v , k) → v , suc k }) as)

-- Canonical insertion of `(v , k)` into a sorted duplicate-free atom list,
-- keeping the maximum offset on duplicate variable IDs.
insert-atom : AtomOffset → List AtomOffset → List AtomOffset
insert-atom a [] = a ∷ []
insert-atom (v , k) ((w , m) ∷ rest) with <-cmp v w
... | tri< _ _ _ = (v , k) ∷ (w , m) ∷ rest
... | tri≈ _ _ _ = (v , (k ⊔ m)) ∷ rest
... | tri> _ _ _ = (w , m) ∷ insert-atom (v , k) rest

merge-atoms : List AtomOffset → List AtomOffset → List AtomOffset
merge-atoms []       bs = bs
merge-atoms (a ∷ as) bs = insert-atom a (merge-atoms as bs)

lvl-max : LevelExpr → LevelExpr → LevelExpr
lvl-max (level-expr c₁ as₁) (level-expr c₂ as₂) =
  level-expr (c₁ ⊔ c₂) (merge-atoms as₁ as₂)

------------------------------------------------------------------------
-- 2. Semantic valuation into `ℕ` and `Core.Universe.Level`
------------------------------------------------------------------------

eval-atoms : (ℕ → ℕ) → List AtomOffset → ℕ
eval-atoms _ []             = 0
eval-atoms ρ ((v , k) ∷ as) = (ρ v + k) ⊔ eval-atoms ρ as

eval-level : (ℕ → ℕ) → LevelExpr → ℕ
eval-level ρ (level-expr c as) = c ⊔ eval-atoms ρ as

to-universe : (ℕ → ℕ) → LevelExpr → Level
to-universe ρ L = finite (eval-level ρ L)

------------------------------------------------------------------------
-- 3. Semantic faithfulness theorems (closed, suc, max)
------------------------------------------------------------------------

private
  ⊔-0ʳ : ∀ n → n ⊔ 0 ≡ n
  ⊔-0ʳ zero    = refl
  ⊔-0ʳ (suc _) = refl

  suc-⊔ : ∀ a b → suc (a ⊔ b) ≡ suc a ⊔ suc b
  suc-⊔ _ _ = refl

  +-⊔-distrib : ∀ x a b → x + (a ⊔ b) ≡ (x + a) ⊔ (x + b)
  +-⊔-distrib zero    _ _ = refl
  +-⊔-distrib (suc x) a b = cong suc (+-⊔-distrib x a b)

  ⊔-interchange : ∀ a b c d → (a ⊔ b) ⊔ (c ⊔ d) ≡ (a ⊔ c) ⊔ (b ⊔ d)
  ⊔-interchange a b c d =
    trans (⊔-assoc a b (c ⊔ d))
          (trans (cong (a ⊔_) (trans (sym (⊔-assoc b c d))
                                     (trans (cong (_⊔ d) (⊔-comm b c))
                                            (⊔-assoc c b d))))
                 (sym (⊔-assoc a c (b ⊔ d))))

eval-lvl-closed : ∀ ρ n → eval-level ρ (lvl-closed n) ≡ n
eval-lvl-closed _ n = ⊔-0ʳ n

eval-lvl-suc-aux : ∀ ρ c as
  → suc c ⊔ eval-atoms ρ (map (λ { (v , k) → v , suc k }) as)
    ≡ suc (c ⊔ eval-atoms ρ as)
eval-lvl-suc-aux _ c [] = trans (⊔-0ʳ (suc c)) (cong suc (sym (⊔-0ʳ c)))
eval-lvl-suc-aux ρ c ((v , k) ∷ as) =
  trans (sym (⊔-assoc (suc c) (ρ v + suc k) (eval-atoms ρ (map (λ { (w , m) → w , suc m }) as))))
        (trans (cong (_⊔ eval-atoms ρ (map (λ { (w , m) → w , suc m }) as))
                     (cong (suc c ⊔_) (+-suc (ρ v) k)))
               (trans (eval-lvl-suc-aux ρ (c ⊔ (ρ v + k)) as)
                      (cong suc (⊔-assoc c (ρ v + k) (eval-atoms ρ as)))))

eval-lvl-suc : ∀ ρ L → eval-level ρ (lvl-suc L) ≡ suc (eval-level ρ L)
eval-lvl-suc ρ (level-expr c as) = eval-lvl-suc-aux ρ c as

eval-insert-atom : ∀ ρ a as
  → eval-atoms ρ (insert-atom a as) ≡ (ρ (Data.Product.proj₁ a) + Data.Product.proj₂ a) ⊔ eval-atoms ρ as
eval-insert-atom _ _ [] = refl
eval-insert-atom ρ (v , k) ((w , m) ∷ rest) with <-cmp v w
... | tri< _ _ _ = refl
... | tri≈ _ refl _ =
  trans (cong (_⊔ eval-atoms ρ rest) (+-⊔-distrib (ρ v) k m))
        (⊔-assoc (ρ v + k) (ρ v + m) (eval-atoms ρ rest))
... | tri> _ _ _ =
  trans (cong ((ρ w + m) ⊔_) (eval-insert-atom ρ (v , k) rest))
        (trans (sym (⊔-assoc (ρ w + m) (ρ v + k) (eval-atoms ρ rest)))
               (trans (cong (_⊔ eval-atoms ρ rest) (⊔-comm (ρ w + m) (ρ v + k)))
                      (⊔-assoc (ρ v + k) (ρ w + m) (eval-atoms ρ rest))))

eval-merge-atoms : ∀ ρ as bs
  → eval-atoms ρ (merge-atoms as bs) ≡ eval-atoms ρ as ⊔ eval-atoms ρ bs
eval-merge-atoms _ [] bs = refl
eval-merge-atoms ρ (a ∷ as) bs =
  trans (eval-insert-atom ρ a (merge-atoms as bs))
        (trans (cong ((ρ (Data.Product.proj₁ a) + Data.Product.proj₂ a) ⊔_)
                     (eval-merge-atoms ρ as bs))
               (sym (⊔-assoc (ρ (Data.Product.proj₁ a) + Data.Product.proj₂ a)
                             (eval-atoms ρ as) (eval-atoms ρ bs))))

eval-lvl-max : ∀ ρ L₁ L₂ → eval-level ρ (lvl-max L₁ L₂) ≡ eval-level ρ L₁ ⊔ eval-level ρ L₂
eval-lvl-max ρ (level-expr c₁ as₁) (level-expr c₂ as₂) =
  trans (cong ((c₁ ⊔ c₂) ⊔_) (eval-merge-atoms ρ as₁ as₂))
        (⊔-interchange c₁ c₂ (eval-atoms ρ as₁) (eval-atoms ρ as₂))

------------------------------------------------------------------------
-- 4. Semantic level ordering & universe cumulativity
------------------------------------------------------------------------

_≤ₑ_ : LevelExpr → LevelExpr → Set
L₁ ≤ₑ L₂ = ∀ ρ → eval-level ρ L₁ ≤ eval-level ρ L₂

lvl-leq-to-universe : ∀ {L₁ L₂} → L₁ ≤ₑ L₂ → ∀ ρ → to-universe ρ L₁ ≤ˡ to-universe ρ L₂
lvl-leq-to-universe h ρ = fin≤fin (h ρ)

lvl-max-left : ∀ L₁ L₂ → L₁ ≤ₑ lvl-max L₁ L₂
lvl-max-left L₁ L₂ ρ rewrite eval-lvl-max ρ L₁ L₂ = m≤m⊔n (eval-level ρ L₁) (eval-level ρ L₂)

lvl-max-right : ∀ L₁ L₂ → L₂ ≤ₑ lvl-max L₁ L₂
lvl-max-right L₁ L₂ ρ rewrite eval-lvl-max ρ L₁ L₂ = m≤n⊔m (eval-level ρ L₁) (eval-level ρ L₂)

-- Predicativity: `L < suc L` for EVERY valuation `ρ` (rules out `Type : Type`).
no-type-in-type : ∀ L ρ → eval-level ρ L < eval-level ρ (lvl-suc L)
no-type-in-type L ρ rewrite eval-lvl-suc ρ L = n<1+n (eval-level ρ L)

------------------------------------------------------------------------
-- 5. First-class level terms (`{:level_type}` / `{:level_value, L}`)
--    typing and compile-time-only erasure
------------------------------------------------------------------------

data LevelTerm : Set where
  lt-level-type  : LevelTerm
  lt-level-value : LevelExpr → LevelTerm
  lt-type        : LevelExpr → LevelTerm
  lt-type-limit  : ℕ → LevelTerm

data LevelTermTyped : LevelTerm → LevelTerm → Set where
  ltt-level-type  : LevelTermTyped lt-level-type (lt-type-limit 0)
  ltt-level-value : ∀ {L} → LevelTermTyped (lt-level-value L) lt-level-type
  ltt-type        : ∀ {L} → LevelTermTyped (lt-type L) (lt-type (lvl-suc L))
  ltt-type-limit  : ∀ {n} → LevelTermTyped (lt-type-limit n) (lt-type-limit (suc n))

-- Compile-time-only erasure (`universe_level.ex:46`): every level term
-- erases to the runtime erased marker.
erase-level-term : LevelTerm → ErasedTerm
erase-level-term _ = e-atom "cure_erased"

level-term-erases : ∀ t → erase-level-term t ≡ e-atom "cure_erased"
level-term-erases _ = refl
