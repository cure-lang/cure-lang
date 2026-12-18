------------------------------------------------------------------------
-- M11 (Totality — Size-Change Algebra):
--
-- Mirrors `lib/cure/core/size_change.ex` (`path_multiply`,
-- `add_relation`, `compose_matrices`, `idempotent?`,
-- `smaller_diagonal?`) and proves the core semantic & algebraic
-- theorems WITHOUT any postulated size-change or Ramsey principle:
--
--   1. The 3-element size-change semiring (`smaller`, `equal`, `unknown`)
--      with decidable equality, associativity, commutativity of `⊕`,
--      and distributivity of `⊗` over `⊕`.
--   2. Matrix composition `compose : Matrix r k → Matrix k c → Matrix r c`
--      with associativity (`compose-assoc`) and decidable equality (`_≟ₘ_`).
--   3. Semantic interpretation `RelHolds` / `MatrixHolds` over natural
--      number measures (`Fin n → ℕ`), and composition soundness
--      (`compose-holds`): if `M₁` holds from `v_f` to `v_g` and `M₂`
--      holds from `v_g` to `v_h`, then `compose M₂ M₁` holds from `v_f`
--      to `v_h`.
--   4. Diagonal descent refutation (`smaller-diag-no-fixpoint`): no
--      valuation `v` can satisfy `MatrixHolds M v v` when `M` has a
--      `smaller` diagonal entry.
--   5. Constructive finite-closure pigeonhole idempotence
--      (`finite-power-idempotent`): for ANY square matrix `M` whose
--      positive powers all land in a finite list `L` of length `N`,
--      there exists an exponent `p ≥ 1` such that `pow M p` is
--      idempotent (`compose (pow M p) (pow M p) ≡ pow M p`)!
--   6. Constructive cycle refutation (`saturated-cycle-no-fixpoint`):
--      combining (3)–(5), if every idempotent power of `M` has a
--      smaller diagonal, then `¬ MatrixHolds M v v` for ALL `v`.
------------------------------------------------------------------------
module Core.SizeChange where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin; zero; suc; toℕ; fromℕ<; inject₁)
open import Data.Fin.Properties using (toℕ-injective; _≟_) renaming ()
open import Data.List using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; s≤s; z≤n; _∸_)
open import Data.Nat.Properties
  using (≤-refl; ≤-trans; <-trans; <-≤-trans; ≤-<-trans; <-irrefl;
         +-assoc; +-comm; +-identityʳ; +-suc; <-cmp)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂; ∃-syntax)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Core.Syntax using (funext)

------------------------------------------------------------------------
-- Size-change relation carrier and semiring operations
------------------------------------------------------------------------

data Rel : Set where
  smaller : Rel
  equal   : Rel
  unknown : Rel

_≟ᵣ_ : (x y : Rel) → Dec (x ≡ y)
smaller ≟ᵣ smaller = yes refl
smaller ≟ᵣ equal   = no (λ ())
smaller ≟ᵣ unknown = no (λ ())
equal   ≟ᵣ smaller = no (λ ())
equal   ≟ᵣ equal   = yes refl
equal   ≟ᵣ unknown = no (λ ())
unknown ≟ᵣ smaller = no (λ ())
unknown ≟ᵣ equal   = no (λ ())
unknown ≟ᵣ unknown = yes refl

-- Path multiplication (`path_multiply` in `size_change.ex`, extended
-- with `unknown` as absorbing zero).
_⊗_ : Rel → Rel → Rel
unknown ⊗ _       = unknown
_       ⊗ unknown = unknown
smaller ⊗ smaller = smaller
smaller ⊗ equal   = smaller
equal   ⊗ smaller = smaller
equal   ⊗ equal   = equal

-- Path join (`add_relation` in `size_change.ex`, with `unknown` as
-- additive identity — taking the sharpest witnessed descent).
_⊕_ : Rel → Rel → Rel
unknown ⊕ y       = y
x       ⊕ unknown = x
smaller ⊕ smaller = smaller
smaller ⊕ equal   = smaller
equal   ⊕ smaller = smaller
equal   ⊕ equal   = equal

------------------------------------------------------------------------
-- Semiring laws
------------------------------------------------------------------------

⊕-identityˡ : ∀ x → unknown ⊕ x ≡ x
⊕-identityˡ _ = refl

⊕-identityʳ : ∀ x → x ⊕ unknown ≡ x
⊕-identityʳ smaller = refl
⊕-identityʳ equal   = refl
⊕-identityʳ unknown = refl

⊕-comm : ∀ x y → x ⊕ y ≡ y ⊕ x
⊕-comm smaller smaller = refl
⊕-comm smaller equal   = refl
⊕-comm smaller unknown = refl
⊕-comm equal   smaller = refl
⊕-comm equal   equal   = refl
⊕-comm equal   unknown = refl
⊕-comm unknown smaller = refl
⊕-comm unknown equal   = refl
⊕-comm unknown unknown = refl

⊕-assoc : ∀ x y z → (x ⊕ y) ⊕ z ≡ x ⊕ (y ⊕ z)
⊕-assoc smaller smaller smaller = refl
⊕-assoc smaller smaller equal   = refl
⊕-assoc smaller smaller unknown = refl
⊕-assoc smaller equal   smaller = refl
⊕-assoc smaller equal   equal   = refl
⊕-assoc smaller equal   unknown = refl
⊕-assoc smaller unknown z       = refl
⊕-assoc equal   smaller smaller = refl
⊕-assoc equal   smaller equal   = refl
⊕-assoc equal   smaller unknown = refl
⊕-assoc equal   equal   smaller = refl
⊕-assoc equal   equal   equal   = refl
⊕-assoc equal   equal   unknown = refl
⊕-assoc equal   unknown z       = refl
⊕-assoc unknown y       z       = refl

⊗-zeroˡ : ∀ x → unknown ⊗ x ≡ unknown
⊗-zeroˡ _ = refl

⊗-zeroʳ : ∀ x → x ⊗ unknown ≡ unknown
⊗-zeroʳ smaller = refl
⊗-zeroʳ equal   = refl
⊗-zeroʳ unknown = refl

⊗-assoc : ∀ x y z → (x ⊗ y) ⊗ z ≡ x ⊗ (y ⊗ z)
⊗-assoc unknown _       _       = refl
⊗-assoc smaller unknown _       = refl
⊗-assoc equal   unknown _       = refl
⊗-assoc smaller smaller unknown = refl
⊗-assoc smaller equal   unknown = refl
⊗-assoc equal   smaller unknown = refl
⊗-assoc equal   equal   unknown = refl
⊗-assoc smaller smaller smaller = refl
⊗-assoc smaller smaller equal   = refl
⊗-assoc smaller equal   smaller = refl
⊗-assoc smaller equal   equal   = refl
⊗-assoc equal   smaller smaller = refl
⊗-assoc equal   smaller equal   = refl
⊗-assoc equal   equal   smaller = refl
⊗-assoc equal   equal   equal   = refl

⊗-distribˡ-⊕ : ∀ x y z → x ⊗ (y ⊕ z) ≡ (x ⊗ y) ⊕ (x ⊗ z)
⊗-distribˡ-⊕ unknown _       _       = refl
⊗-distribˡ-⊕ smaller unknown _       = refl
⊗-distribˡ-⊕ smaller smaller unknown = refl
⊗-distribˡ-⊕ smaller equal   unknown = refl
⊗-distribˡ-⊕ smaller smaller smaller = refl
⊗-distribˡ-⊕ smaller smaller equal   = refl
⊗-distribˡ-⊕ smaller equal   smaller = refl
⊗-distribˡ-⊕ smaller equal   equal   = refl
⊗-distribˡ-⊕ equal   unknown _       = refl
⊗-distribˡ-⊕ equal   smaller unknown = refl
⊗-distribˡ-⊕ equal   equal   unknown = refl
⊗-distribˡ-⊕ equal   smaller smaller = refl
⊗-distribˡ-⊕ equal   smaller equal   = refl
⊗-distribˡ-⊕ equal   equal   smaller = refl
⊗-distribˡ-⊕ equal   equal   equal   = refl

⊗-distribʳ-⊕ : ∀ x y z → (x ⊕ y) ⊗ z ≡ (x ⊗ z) ⊕ (y ⊗ z)
⊗-distribʳ-⊕ unknown _       _       = refl
⊗-distribʳ-⊕ smaller unknown z       = sym (⊕-identityʳ (smaller ⊗ z))
⊗-distribʳ-⊕ equal   unknown z       = sym (⊕-identityʳ (equal ⊗ z))
⊗-distribʳ-⊕ smaller smaller unknown = refl
⊗-distribʳ-⊕ smaller equal   unknown = refl
⊗-distribʳ-⊕ equal   smaller unknown = refl
⊗-distribʳ-⊕ equal   equal   unknown = refl
⊗-distribʳ-⊕ smaller smaller smaller = refl
⊗-distribʳ-⊕ smaller smaller equal   = refl
⊗-distribʳ-⊕ smaller equal   smaller = refl
⊗-distribʳ-⊕ smaller equal   equal   = refl
⊗-distribʳ-⊕ equal   smaller smaller = refl
⊗-distribʳ-⊕ equal   smaller equal   = refl
⊗-distribʳ-⊕ equal   equal   smaller = refl
⊗-distribʳ-⊕ equal   equal   equal   = refl

------------------------------------------------------------------------
-- Size-change matrices and composition
------------------------------------------------------------------------

Matrix : ℕ → ℕ → Set
Matrix r c = Fin r → Fin c → Rel

-- Fold `⊕` over `Fin n`.
sumFin : ∀ {n} → (Fin n → Rel) → Rel
sumFin {zero}  _ = unknown
sumFin {suc n} f = f zero ⊕ sumFin (λ i → f (suc i))

sumFin-cong : ∀ {n} {f g : Fin n → Rel} → (∀ i → f i ≡ g i) → sumFin f ≡ sumFin g
sumFin-cong {zero}  _  = refl
sumFin-cong {suc n} eq = cong₂ _⊕_ (eq zero) (sumFin-cong (λ i → eq (suc i)))

sumFin-⊕ : ∀ {n} (f g : Fin n → Rel) → sumFin (λ i → f i ⊕ g i) ≡ sumFin f ⊕ sumFin g
sumFin-⊕ {zero}  _ _ = refl
sumFin-⊕ {suc n} f g =
  trans (cong (λ r → (f zero ⊕ g zero) ⊕ r) (sumFin-⊕ (λ i → f (suc i)) (λ i → g (suc i))))
        (interchange (f zero) (g zero) (sumFin (λ i → f (suc i))) (sumFin (λ i → g (suc i))))
  where
    interchange : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
    interchange a b c d =
      trans (⊕-assoc a b (c ⊕ d))
            (trans (cong (a ⊕_) (trans (sym (⊕-assoc b c d))
                                       (trans (cong (_⊕ d) (⊕-comm b c))
                                              (⊕-assoc c b d))))
                   (sym (⊕-assoc a c (b ⊕ d))))

sumFin-⊗ˡ : ∀ {n} (x : Rel) (f : Fin n → Rel) → x ⊗ sumFin f ≡ sumFin (λ i → x ⊗ f i)
sumFin-⊗ˡ {zero}  x _ = ⊗-zeroʳ x
sumFin-⊗ˡ {suc n} x f =
  trans (⊗-distribˡ-⊕ x (f zero) (sumFin (λ i → f (suc i))))
        (cong ((x ⊗ f zero) ⊕_) (sumFin-⊗ˡ x (λ i → f (suc i))))

sumFin-⊗ʳ : ∀ {n} (f : Fin n → Rel) (y : Rel) → sumFin f ⊗ y ≡ sumFin (λ i → f i ⊗ y)
sumFin-⊗ʳ {zero}  _ _ = refl
sumFin-⊗ʳ {suc n} f y =
  trans (⊗-distribʳ-⊕ (f zero) (sumFin (λ i → f (suc i))) y)
        (cong ((f zero ⊗ y) ⊕_) (sumFin-⊗ʳ (λ i → f (suc i)) y))

sumFin-swap : ∀ {m n} (f : Fin m → Fin n → Rel)
  → sumFin (λ i → sumFin (λ j → f i j)) ≡ sumFin (λ j → sumFin (λ i → f i j))
sumFin-swap {zero}  {zero}  _ = refl
sumFin-swap {zero}  {suc n} _ = sym (sumFin-unknown {suc n})
  where
    sumFin-unknown : ∀ {k} → sumFin {k} (λ _ → unknown) ≡ unknown
    sumFin-unknown {zero}  = refl
    sumFin-unknown {suc k} = sumFin-unknown {k}
sumFin-swap {suc m} {n} f =
  trans (cong (sumFin (f zero) ⊕_) (sumFin-swap (λ i j → f (suc i) j)))
        (sym (sumFin-⊕ (f zero) (λ j → sumFin (λ i → f (suc i) j))))

-- Matrix composition matching `Cure.Core.SizeChange.compose_matrices/2`.
compose : ∀ {r k c} → Matrix r k → Matrix k c → Matrix r c
compose A B i j = sumFin (λ k → A i k ⊗ B k j)

compose-assoc : ∀ {r k m c} (A : Matrix r k) (B : Matrix k m) (C : Matrix m c)
  → compose (compose A B) C ≡ compose A (compose B C)
compose-assoc A B C = funext λ i → funext λ j →
  trans (sumFin-cong (λ m → sumFin-⊗ʳ (λ k → A i k ⊗ B k m) (C m j)))
        (trans (sumFin-swap (λ m k → (A i k ⊗ B k m) ⊗ C m j))
               (sumFin-cong (λ k →
                 trans (sumFin-cong (λ m → ⊗-assoc (A i k) (B k m) (C m j)))
                       (sym (sumFin-⊗ˡ (A i k) (λ m → B k m ⊗ C m j))))))

------------------------------------------------------------------------
-- Decidable equality, idempotence, and smaller-diagonal check
------------------------------------------------------------------------

allFin : ∀ {n} → (Fin n → Bool) → Bool
allFin {zero}  _ = true
allFin {suc n} p = p zero ∧ allFin (λ i → p (suc i))

anyFin : ∀ {n} → (Fin n → Bool) → Bool
anyFin {zero}  _ = false
anyFin {suc n} p = p zero ∨ anyFin (λ i → p (suc i))

decFin : ∀ {n} {P : Fin n → Set} → (∀ i → Dec (P i)) → Dec (∀ i → P i)
decFin {zero}  _   = yes (λ ())
decFin {suc n} dec with dec zero | decFin (λ i → dec (suc i))
... | yes p0 | yes ps = yes (λ { zero → p0 ; (suc i) → ps i })
... | no ¬p0 | _      = no (λ h → ¬p0 (h zero))
... | _      | no ¬ps = no (λ h → ¬ps (λ i → h (suc i)))

_≟ₘ_ : ∀ {r c} (A B : Matrix r c) → Dec (A ≡ B)
A ≟ₘ B with decFin (λ i → decFin (λ j → A i j ≟ᵣ B i j))
... | yes eq  = yes (funext λ i → funext λ j → eq i j)
... | no  neq = no (λ eq → neq (λ i j → cong (λ M → M i j) eq))

idempotent? : ∀ {n} → Matrix n n → Bool
idempotent? M with compose M M ≟ₘ M
... | yes _ = true
... | no  _ = false

idempotent?-sound : ∀ {n} {M : Matrix n n} → idempotent? M ≡ true → compose M M ≡ M
idempotent?-sound {M = M} eq with compose M M ≟ₘ M
... | yes p = p
... | no  _ = ⊥-elim (f≢t eq)
  where
    f≢t : false ≡ true → ⊥
    f≢t ()

idempotent?-complete : ∀ {n} {M : Matrix n n} → compose M M ≡ M → idempotent? M ≡ true
idempotent?-complete {M = M} eq with compose M M ≟ₘ M
... | yes _  = refl
... | no neq = ⊥-elim (neq eq)

is-smaller : Rel → Bool
is-smaller smaller = true
is-smaller equal   = false
is-smaller unknown = false

smaller-diag? : ∀ {n} → Matrix n n → Bool
smaller-diag? M = anyFin (λ i → is-smaller (M i i))

anyFin-sound : ∀ {n} {p : Fin n → Bool} → anyFin p ≡ true → Σ (Fin n) (λ i → p i ≡ true)
anyFin-sound {zero}  ()
anyFin-sound {suc n} {p} eq with p zero in p0
... | true  = zero , p0
... | false with anyFin-sound {n} {λ i → p (suc i)} eq
... | i , pi = suc i , pi

is-smaller-sound : ∀ {r} → is-smaller r ≡ true → r ≡ smaller
is-smaller-sound {smaller} refl = refl
is-smaller-sound {equal}   ()
is-smaller-sound {unknown} ()

smaller-diag?-sound : ∀ {n} {M : Matrix n n}
  → smaller-diag? M ≡ true
  → Σ (Fin n) (λ i → M i i ≡ smaller)
smaller-diag?-sound {M = M} eq with anyFin-sound eq
... | i , pi = i , is-smaller-sound pi

------------------------------------------------------------------------
-- Semantic interpretation of size-change matrices over ℕ measures
------------------------------------------------------------------------

-- `RelHolds r callee-val caller-val`:
--   * `smaller` means `callee-val < caller-val`
--   * `equal`   means `callee-val ≤ caller-val`
--   * `unknown` imposes no constraint (`⊤`)
RelHolds : Rel → ℕ → ℕ → Set
RelHolds smaller x y = x < y
RelHolds equal   x y = x ≤ y
RelHolds unknown _ _ = ⊤

-- `MatrixHolds M caller-vals callee-vals`:
-- Matches `size_change.ex` convention where row `i` is callee param `i`
-- and column `j` is caller param `j`.
MatrixHolds : ∀ {r c} → Matrix r c → (Fin c → ℕ) → (Fin r → ℕ) → Set
MatrixHolds M v-caller v-callee = ∀ i j → RelHolds (M i j) (v-callee i) (v-caller j)

⊗-holds : ∀ {r₁ r₂ x y z}
  → RelHolds r₁ x y
  → RelHolds r₂ y z
  → RelHolds (r₁ ⊗ r₂) x z
⊗-holds {unknown} {_}       _  _  = tt
⊗-holds {smaller} {unknown} _  _  = tt
⊗-holds {equal}   {unknown} _  _  = tt
⊗-holds {smaller} {smaller} p  q  = <-trans p q
⊗-holds {smaller} {equal}   p  q  = <-≤-trans p q
⊗-holds {equal}   {smaller} p  q  = ≤-<-trans p q
⊗-holds {equal}   {equal}   p  q  = ≤-trans p q

⊕-holds : ∀ {r₁ r₂ x y}
  → RelHolds r₁ x y
  → RelHolds r₂ x y
  → RelHolds (r₁ ⊕ r₂) x y
⊕-holds {unknown} {_}       _  q  = q
⊕-holds {smaller} {unknown} p  _  = p
⊕-holds {equal}   {unknown} p  _  = p
⊕-holds {smaller} {smaller} p  _  = p
⊕-holds {smaller} {equal}   p  _  = p
⊕-holds {equal}   {smaller} _  q  = q
⊕-holds {equal}   {equal}   p  _  = p

sumFin-holds : ∀ {n} {f : Fin n → Rel} {x y}
  → (∀ k → RelHolds (f k) x y)
  → RelHolds (sumFin f) x y
sumFin-holds {zero}  _ = tt
sumFin-holds {suc n} h = ⊕-holds (h zero) (sumFin-holds (λ k → h (suc k)))

-- Composition soundness: chaining `M₁ : f → g` and `M₂ : g → h` yields
-- `compose M₂ M₁ : f → h` preserving the measure inequalities!
compose-holds : ∀ {r k c} {M₁ : Matrix k c} {M₂ : Matrix r k}
                  {v-f : Fin c → ℕ} {v-g : Fin k → ℕ} {v-h : Fin r → ℕ}
  → MatrixHolds M₁ v-f v-g
  → MatrixHolds M₂ v-g v-h
  → MatrixHolds (compose M₂ M₁) v-f v-h
compose-holds h₁ h₂ i j = sumFin-holds (λ k → ⊗-holds (h₂ i k) (h₁ k j))

-- Diagonal descent refutation: a matrix with a `smaller` diagonal
-- entry can NEVER hold from a valuation `v` to itself.
smaller-diag-no-fixpoint : ∀ {n} {M : Matrix n n} {v : Fin n → ℕ}
  → smaller-diag? M ≡ true
  → ¬ MatrixHolds M v v
smaller-diag-no-fixpoint {M = M} {v = v} sd h with smaller-diag?-sound {M = M} sd
... | i , Mii≡smaller =
  <-irrefl refl (subst (λ r → RelHolds r (v i) (v i)) Mii≡smaller (h i i))

------------------------------------------------------------------------
-- Matrix powers (1-indexed: `pow M k` = M^(k+1))
------------------------------------------------------------------------

pow : ∀ {n} → Matrix n n → ℕ → Matrix n n
pow M zero    = M
pow M (suc k) = compose M (pow M k)

pow-add : ∀ {n} (M : Matrix n n) (a b : ℕ)
  → compose (pow M a) (pow M b) ≡ pow M (suc (a + b))
pow-add M zero    b = refl
pow-add M (suc a) b =
  trans (compose-assoc M (pow M a) (pow M b))
        (cong (compose M) (pow-add M a b))

pow-holds-fixpoint : ∀ {n} {M : Matrix n n} {v : Fin n → ℕ}
  → MatrixHolds M v v
  → ∀ k → MatrixHolds (pow M k) v v
pow-holds-fixpoint h zero    = h
pow-holds-fixpoint h (suc k) = compose-holds (pow-holds-fixpoint h k) h

------------------------------------------------------------------------
-- Constructive Finite Pigeonhole Principle & Idempotent Power Theorem
--
-- Proves WITHOUT ANY POSTULATES that if all positive powers of `M`
-- belong to a finite list `L` (e.g. a saturated finite closure!), then
-- some power `pow M p` is idempotent: `compose (pow M p) (pow M p) ≡ pow M p`.
------------------------------------------------------------------------

-- Pigeonhole on `Fin (suc N) → Fin N`: two distinct inputs collide.
private
  -- Punch out index `x` from `Fin (suc k)` given `y ≢ x`.
  punchOut : ∀ {k} (x y : Fin (suc k)) → y ≢ x → Fin k
  punchOut {zero}  zero    zero    neq = ⊥-elim (neq refl)
  punchOut {suc k} zero    zero    neq = ⊥-elim (neq refl)
  punchOut {suc k} zero    (suc y) _   = y
  punchOut {suc k} (suc x) zero    _   = zero
  punchOut {suc k} (suc x) (suc y) neq = suc (punchOut x y (λ eq → neq (cong suc eq)))

  punchOut-inj : ∀ {k} {x y₁ y₂ : Fin (suc k)} {n₁ : y₁ ≢ x} {n₂ : y₂ ≢ x}
    → punchOut x y₁ n₁ ≡ punchOut x y₂ n₂ → y₁ ≡ y₂
  punchOut-inj {zero}  {zero}  {zero}   {_}      {n₁} _   = ⊥-elim (n₁ refl)
  punchOut-inj {suc k} {zero}  {zero}   {_}      {n₁} _   = ⊥-elim (n₁ refl)
  punchOut-inj {suc k} {zero}  {suc _}  {zero}   {_}  {n₂} _ = ⊥-elim (n₂ refl)
  punchOut-inj {suc k} {zero}  {suc _}  {suc _}  eq = cong suc eq
  punchOut-inj {suc k} {suc _} {zero}   {zero}   _  = refl
  punchOut-inj {suc k} {suc _} {zero}   {suc _}  ()
  punchOut-inj {suc k} {suc _} {suc _}  {zero}   ()
  punchOut-inj {suc k} {suc x} {suc y₁} {suc y₂} eq =
    cong suc (punchOut-inj (suc-inj eq))
    where
      suc-inj : ∀ {m} {a b : Fin m} → suc a ≡ suc b → a ≡ b
      suc-inj refl = refl

  -- Check whether any `i : Fin (suc m)` hits `target`.
  find-hit : ∀ {m k} (f : Fin m → Fin k) (target : Fin k)
    → Dec (Σ (Fin m) (λ i → f i ≡ target))
  find-hit {zero}  _ _ = no (λ { (() , _) })
  find-hit {suc m} f target with f zero ≟ target
  ... | yes eq = yes (zero , eq)
  ... | no neq with find-hit (λ i → f (suc i)) target
  ... | yes (i , eq) = yes (suc i , eq)
  ... | no none = no (λ { (zero , eq) → neq eq ; (suc i , eq) → none (i , eq) })

pigeonhole : ∀ {N} (f : Fin (suc N) → Fin N)
  → Σ (Fin (suc N)) (λ i → Σ (Fin (suc N)) (λ j → (i ≢ j) × (f i ≡ f j)))
pigeonhole {zero} f = ⊥-elim (no-fin0 (f zero))
  where
    no-fin0 : Fin 0 → ⊥
    no-fin0 ()
pigeonhole {suc N} f with find-hit (λ i → f (suc i)) (f zero)
... | yes (i , eq) = zero , suc i , (λ ()) , sym eq
... | no  no-hit   =
  let f′ : Fin (suc N) → Fin N
      f′ i = punchOut (f zero) (f (suc i)) (λ eq → no-hit (i , eq))
      i , j , i≢j , f′i≡f′j = pigeonhole f′
  in suc i , suc j , (λ eq → i≢j (suc-inj eq)) , punchOut-inj f′i≡f′j
  where
    suc-inj : ∀ {m} {a b : Fin m} → suc a ≡ suc b → a ≡ b
    suc-inj refl = refl

-- Convert `x ∈ xs` to an index `Fin (length xs)` such that equal
-- indices imply equal elements!
indexOf∈ : ∀ {A : Set} {x : A} {xs : List A} → x ∈ xs → Fin (length xs)
indexOf∈ (here _)  = zero
indexOf∈ (there p) = suc (indexOf∈ p)

indexOf∈-eq : ∀ {A : Set} {x y : A} {xs : List A} (px : x ∈ xs) (py : y ∈ xs)
  → indexOf∈ px ≡ indexOf∈ py → x ≡ y
indexOf∈-eq (here refl) (here refl) _ = refl
indexOf∈-eq (there px)  (there py)  eq = indexOf∈-eq px py (suc-inj eq)
  where
    suc-inj : ∀ {m} {a b : Fin m} → suc a ≡ suc b → a ≡ b
    suc-inj refl = refl

-- Semigroup lemma 1: a period `suc d` starting at `a` propagates to
-- every `a + c`.
pow-step-periodic : ∀ {n} (M : Matrix n n) (a d : ℕ)
  → pow M a ≡ pow M (a + suc d)
  → ∀ c → pow M (a + c) ≡ pow M (a + c + suc d)
pow-step-periodic M a d eq zero rewrite +-identityʳ a = eq
pow-step-periodic M a d eq (suc c) =
  trans (cong (pow M) (+-suc a c))
        (trans (cong (compose M) (pow-step-periodic M a d eq c))
               (cong (pow M) (sym (cong (_+ suc d) (+-suc a c)))))

-- Semigroup lemma 2: iterating the period `k` times preserves `pow M (a + c)`.
pow-mult-periodic : ∀ {n} (M : Matrix n n) (a d : ℕ)
  → pow M a ≡ pow M (a + suc d)
  → ∀ c k → pow M (a + c) ≡ pow M (a + c + k * suc d)
pow-mult-periodic M a d eq c zero rewrite +-identityʳ (a + c) = refl
pow-mult-periodic M a d eq c (suc k) =
  trans (pow-mult-periodic M a d eq c k)
        (trans (cong (pow M) (+-assoc a c (k * suc d)))
               (trans (pow-step-periodic M a d eq (c + k * suc d))
                      (cong (pow M) (arith a c k d))))
  where
    arith : ∀ x y k m → (x + (y + k * suc m)) + suc m ≡ (x + y) + (suc m + k * suc m)
    arith x y k m =
      trans (cong (_+ suc m) (sym (+-assoc x y (k * suc m))))
            (trans (+-assoc (x + y) (k * suc m) (suc m))
                   (cong ((x + y) +_) (+-comm (k * suc m) (suc m))))

-- From any collision `pow M a ≡ pow M (a + suc d)`, construct an
-- explicit exponent `p` such that `pow M p` is idempotent.
collision-idempotent : ∀ {n} (M : Matrix n n) (a d : ℕ)
  → pow M a ≡ pow M (a + suc d)
  → Σ ℕ (λ p → compose (pow M p) (pow M p) ≡ pow M p)
collision-idempotent M a d eq = p , proof
  where
    c : ℕ
    c = d + a * d

    p : ℕ
    p = a + c

    -- `suc p = suc (a + (d + a * d)) = suc d + a * suc d = (suc a) * (suc d)`.
    suc-p-eq : suc p ≡ suc a * suc d
    suc-p-eq = helper a d
      where
        helper : ∀ x y → suc (x + (y + x * y)) ≡ suc y + x * suc y
        helper zero    y = refl
        helper (suc x) y =
          cong suc (trans (cong suc (trans (sym (+-assoc x y (y + x * y)))
                                           (trans (cong (_+ (y + x * y)) (+-comm x y))
                                                  (+-assoc y x (y + x * y)))))
                          (trans (sym (+-suc y (x + (y + x * y))))
                                 (cong (y +_) (helper x y))))

    proof : compose (pow M p) (pow M p) ≡ pow M p
    proof =
      trans (pow-add M p p)
            (trans (cong (pow M) (trans (sym (+-suc p p)) (cong (p +_) suc-p-eq)))
                   (sym (pow-mult-periodic M a d eq c (suc a))))

-- Constructive Finite-Closure Idempotent Power Theorem:
-- If every positive power `pow M k` belongs to a finite list `L`,
-- then some power `pow M p` is idempotent!
finite-power-idempotent :
    ∀ {n} (M : Matrix n n) (L : List (Matrix n n))
  → (∀ k → pow M k ∈ L)
  → Σ ℕ (λ p → compose (pow M p) (pow M p) ≡ pow M p)
finite-power-idempotent M L closed =
  let f : Fin (suc (length L)) → Fin (length L)
      f i = indexOf∈ (closed (toℕ i))
      i , j , i≢j , fi≡fj = pigeonhole f
      pow-eq : pow M (toℕ i) ≡ pow M (toℕ j)
      pow-eq = indexOf∈-eq (closed (toℕ i)) (closed (toℕ j)) fi≡fj
  in case-order (toℕ i) (toℕ j) (λ eq → i≢j (toℕ-injective eq)) pow-eq
  where
    -- Given `x < y`, write `y ≡ x + suc (y ∸ suc x)`.
    lt-diff : ∀ {x y} → x < y → y ≡ x + suc (y ∸ suc x)
    lt-diff {zero}  {suc y} _       = refl
    lt-diff {suc x} {suc y} (s≤s p) = cong suc (lt-diff p)

    case-order : ∀ x y → x ≢ y → pow M x ≡ pow M y
      → Σ ℕ (λ p → compose (pow M p) (pow M p) ≡ pow M p)
    case-order x y neq eq with <-cmp x y
    ... | tri< x<y _ _ =
      collision-idempotent M x (y ∸ suc x)
        (trans eq (cong (pow M) (lt-diff x<y)))
    ... | tri≈ _ x≡y _ = ⊥-elim (neq x≡y)
    ... | tri> _ _ y<x =
      collision-idempotent M y (x ∸ suc y)
        (trans (sym eq) (cong (pow M) (lt-diff y<x)))

-- Constructive Cycle Refutation Theorem (zero postulates):
-- If all positive powers of `M` lie in a finite list `L`, and every
-- idempotent matrix in `L` has a smaller diagonal, then NO valuation
-- `v : Fin n → ℕ` can satisfy `MatrixHolds M v v`!
saturated-cycle-no-fixpoint :
    ∀ {n} (M : Matrix n n) (L : List (Matrix n n))
  → (∀ k → pow M k ∈ L)
  → (∀ N → N ∈ L → idempotent? N ≡ true → smaller-diag? N ≡ true)
  → ∀ (v : Fin n → ℕ) → ¬ MatrixHolds M v v
saturated-cycle-no-fixpoint M L closed all-idem-sd v holds =
  let p , p-idem = finite-power-idempotent M L closed
      sd : smaller-diag? (pow M p) ≡ true
      sd = all-idem-sd (pow M p) (closed p) (idempotent?-complete p-idem)
  in smaller-diag-no-fixpoint sd (pow-holds-fixpoint holds p)
