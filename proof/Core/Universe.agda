------------------------------------------------------------------------
-- Unbounded predicative universe hierarchy with limit sorts, matching
-- `Cure.Core.Sort` (lib/cure/core/sort.ex) and `Cure.Core.Universe`
-- (lib/cure/core/universe.ex):
--
--   * finite closed levels `finite n` (`Type n`) for arbitrary `n : ℕ`,
--     with `Type n : Type (suc n)` (total, no fixed ceiling);
--   * limit sorts `omega n` (`TypeLimit n`) for arbitrary `n : ℕ`,
--     with `TypeLimit n : TypeLimit (suc n)` (predicative, no `TypeLimit : TypeLimit`);
--   * cumulative ordering `_≤ˡ_` matching `Cure.Core.Sort.leq?/2`:
--       finite a ≤ˡ finite b   iff a ≤ b
--       finite a ≤ˡ omega n    always
--       omega m  ≤ˡ omega n    iff m ≤ n
--       omega m  ≤ˡ finite b   never
--   * join `_⊔ˡ_` matching `Cure.Core.Sort.join/2`:
--       finite a ⊔ˡ finite b   = finite (a ⊔ b)
--       finite _ ⊔ˡ omega n    = omega n
--       omega n  ⊔ˡ finite _   = omega n
--       omega m  ⊔ˡ omega n    = omega (m ⊔ n)
------------------------------------------------------------------------
module Core.Universe where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s; _≤ᵇ_; _≤?_)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; ≤-antisym; <⇒≢; ≤-reflexive)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong; subst)

------------------------------------------------------------------------
-- Closed sort indices: finite universes and limit sorts.
--
-- Mirrors `Cure.Core.Sort` (`{:finite, level}` for closed `level = n`
-- and `{:omega, n}` for `TypeLimit(n)`). Pattern synonyms `l0`, `l1`,
-- `l2` retain convenient names for the first three finite levels.
------------------------------------------------------------------------

data Level : Set where
  finite : ℕ → Level
  omega  : ℕ → Level

-- Synonym matching `Cure.Core.Sort`.
Sort : Set
Sort = Level

pattern l0 = finite 0
pattern l1 = finite 1
pattern l2 = finite 2

-- Extract the numeric index of a sort (for finite `n` or `omega n`).
toNat : Level → ℕ
toNat (finite n) = n
toNat (omega n)  = n

------------------------------------------------------------------------
-- Total predicative successor:
--   Type(n)      : Type(n + 1)
--   TypeLimit(n) : TypeLimit(n + 1)
--
-- Mirrors `Cure.Core.Sort.successor/1` and `Cure.Core.Universe.succ/1`.
-- Total (no ceiling) and strictly predicative (never returns its input).
------------------------------------------------------------------------

succLevel : Level → Level
succLevel (finite n) = finite (suc n)
succLevel (omega n)  = omega (suc n)

private
  suc-neq : ∀ n → suc n ≡ n → ⊥
  suc-neq zero ()
  suc-neq (suc n) eq = suc-neq n (cong pred eq)
    where
      pred : ℕ → ℕ
      pred zero    = zero
      pred (suc k) = k

  finite-inj : ∀ {a b} → finite a ≡ finite b → a ≡ b
  finite-inj refl = refl

  omega-inj : ∀ {a b} → omega a ≡ omega b → a ≡ b
  omega-inj refl = refl

-- Predicativity: no sort inhabits itself (`Type(n) ≠ Type(n+1)`,
-- `TypeLimit(n) ≠ TypeLimit(n+1)`).
succLevel-neq : ∀ l → succLevel l ≡ l → ⊥
succLevel-neq (finite n) eq = suc-neq n (finite-inj eq)
succLevel-neq (omega n)  eq = suc-neq n (omega-inj eq)

------------------------------------------------------------------------
-- Natural-number cumulativity and max helpers (for closed numeric levels).
------------------------------------------------------------------------

le : ℕ → ℕ → Bool
le = _≤ᵇ_

Cumulative : ℕ → ℕ → Set
Cumulative = _≤_

cumul-refl : ∀ {l} → Cumulative l l
cumul-refl = ≤-refl

cumul-suc : ∀ {l1 l2} → Cumulative l1 l2 → Cumulative l1 (suc l2)
cumul-suc z≤n = z≤n
cumul-suc (s≤s p) = s≤s (cumul-suc p)

cumul-trans : ∀ {a b c} → Cumulative a b → Cumulative b c → Cumulative a c
cumul-trans = ≤-trans

_⊔_ : ℕ → ℕ → ℕ
zero ⊔ n = n
suc m ⊔ zero = suc m
suc m ⊔ suc n = suc (m ⊔ n)

max : ℕ → ℕ → ℕ
max = _⊔_

max-left : ∀ m n → m ≤ max m n
max-left zero n = z≤n
max-left (suc m) zero = ≤-refl
max-left (suc m) (suc n) = s≤s (max-left m n)

max-right : ∀ m n → n ≤ max m n
max-right zero n = ≤-refl
max-right (suc m) zero = z≤n
max-right (suc m) (suc n) = s≤s (max-right m n)

max-lub : ∀ {a b c} → a ≤ c → b ≤ c → max a b ≤ c
max-lub z≤n bc = bc
max-lub (s≤s ac) z≤n = s≤s ac
max-lub (s≤s ac) (s≤s bc) = s≤s (max-lub ac bc)

max-comm : ∀ m n → max m n ≡ max n m
max-comm zero zero = refl
max-comm zero (suc n) = refl
max-comm (suc m) zero = refl
max-comm (suc m) (suc n) = cong suc (max-comm m n)

max-idem : ∀ m → max m m ≡ m
max-idem zero = refl
max-idem (suc m) = cong suc (max-idem m)

------------------------------------------------------------------------
-- Cumulativity and join on `Level` (`Cure.Core.Sort` §8.3 & §8.5).
------------------------------------------------------------------------

infix 4 _≤ˡ_

data _≤ˡ_ : Level → Level → Set where
  fin≤fin : ∀ {a b} → a ≤ b → finite a ≤ˡ finite b
  fin≤ω   : ∀ {a n} → finite a ≤ˡ omega n
  ω≤ω     : ∀ {m n} → m ≤ n → omega m ≤ˡ omega n

l≤-refl : ∀ {l} → l ≤ˡ l
l≤-refl {finite _} = fin≤fin ≤-refl
l≤-refl {omega _}  = ω≤ω ≤-refl

l0≤l1 : l0 ≤ˡ l1
l0≤l1 = fin≤fin z≤n

l0≤l2 : l0 ≤ˡ l2
l0≤l2 = fin≤fin z≤n

l1≤l2 : l1 ≤ˡ l2
l1≤l2 = fin≤fin (s≤s z≤n)

≤ˡ-trans : ∀ {a b c} → a ≤ˡ b → b ≤ˡ c → a ≤ˡ c
≤ˡ-trans (fin≤fin p) (fin≤fin q) = fin≤fin (≤-trans p q)
≤ˡ-trans (fin≤fin _) fin≤ω       = fin≤ω
≤ˡ-trans fin≤ω       (ω≤ω _)     = fin≤ω
≤ˡ-trans (ω≤ω p)     (ω≤ω q)     = ω≤ω (≤-trans p q)

≤ˡ-antisym : ∀ {a b} → a ≤ˡ b → b ≤ˡ a → a ≡ b
≤ˡ-antisym (fin≤fin p) (fin≤fin q) = cong finite (≤-antisym p q)
≤ˡ-antisym (ω≤ω p)     (ω≤ω q)     = cong omega (≤-antisym p q)

¬ω≤fin : ∀ {m b} → omega m ≤ˡ finite b → ⊥
¬ω≤fin ()

≤ˡ-dec : ∀ (a b : Level) → Dec (a ≤ˡ b)
≤ˡ-dec (finite a) (finite b) with a ≤? b
... | yes p = yes (fin≤fin p)
... | no ¬p = no λ { (fin≤fin p) → ¬p p }
≤ˡ-dec (finite _) (omega _)  = yes fin≤ω
≤ˡ-dec (omega _)  (finite _) = no ¬ω≤fin
≤ˡ-dec (omega m)  (omega n) with m ≤? n
... | yes p = yes (ω≤ω p)
... | no ¬p = no λ { (ω≤ω p) → ¬p p }

level-le? : (a b : Level) → Maybe (a ≤ˡ b)
level-le? a b with ≤ˡ-dec a b
... | yes p = just p
... | no _  = nothing

-- The universe of a Π over sorts `a` and `b` is their join (`Cure.Core.Sort.join/2`).
_⊔ˡ_ : Level → Level → Level
finite a ⊔ˡ finite b = finite (a ⊔ b)
finite _ ⊔ˡ omega n  = omega n
omega n  ⊔ˡ finite _ = omega n
omega m  ⊔ˡ omega n  = omega (m ⊔ n)

⊔ˡ-left : ∀ a b → a ≤ˡ (a ⊔ˡ b)
⊔ˡ-left (finite a) (finite b) = fin≤fin (max-left a b)
⊔ˡ-left (finite _) (omega _)  = fin≤ω
⊔ˡ-left (omega _)  (finite _) = l≤-refl
⊔ˡ-left (omega m)  (omega n)  = ω≤ω (max-left m n)

⊔ˡ-right : ∀ a b → b ≤ˡ (a ⊔ˡ b)
⊔ˡ-right (finite a) (finite b) = fin≤fin (max-right a b)
⊔ˡ-right (finite _) (omega _)  = l≤-refl
⊔ˡ-right (omega _)  (finite _) = fin≤ω
⊔ˡ-right (omega m)  (omega n)  = ω≤ω (max-right m n)

⊔ˡ-lub : ∀ {a b c} → a ≤ˡ c → b ≤ˡ c → (a ⊔ˡ b) ≤ˡ c
⊔ˡ-lub (fin≤fin p) (fin≤fin q) = fin≤fin (max-lub p q)
⊔ˡ-lub fin≤ω       fin≤ω       = fin≤ω
⊔ˡ-lub fin≤ω       (ω≤ω q)     = ω≤ω q
⊔ˡ-lub (ω≤ω p)     fin≤ω       = ω≤ω p
⊔ˡ-lub (ω≤ω p)     (ω≤ω q)     = ω≤ω (max-lub p q)

⊔ˡ-comm : ∀ a b → (a ⊔ˡ b) ≡ (b ⊔ˡ a)
⊔ˡ-comm (finite a) (finite b) = cong finite (max-comm a b)
⊔ˡ-comm (finite _) (omega _)  = refl
⊔ˡ-comm (omega _)  (finite _) = refl
⊔ˡ-comm (omega m)  (omega n)  = cong omega (max-comm m n)

⊔ˡ-idem : ∀ a → (a ⊔ˡ a) ≡ a
⊔ˡ-idem (finite a) = cong finite (max-idem a)
⊔ˡ-idem (omega n)  = cong omega (max-idem n)
