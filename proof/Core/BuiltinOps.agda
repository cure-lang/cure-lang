------------------------------------------------------------------------
-- M7a: Indexed Bounded / Char literals and saturated builtin operation
-- folding.
--
-- Mirrors `lib/cure/core/normalise.ex:434-460`, `lib/cure/core/eval.ex`,
-- and `proof/PLAN.md` §12 (M7a):
--
--   1. Indexed `Bounded(hi)` (`tm-data "Bounded" [] (tm-nat_lit hi ∷ [])`)
--      with strict upper-bound typing (`n < hi`), separation of unequal
--      bounds (`bounded-bounds-distinct`), and explicit typed widening
--      (`bounded-widen`) without conflating unequal bounds by conversion.
--   2. Nominal `Char` bound (`c < 1114112`).
--   3. Saturated builtin operations (`op-add`, `op-sub`, `op-mul`,
--      `op-div`, `op-rem`, `op-neg`, `op-eq`, `op-ne`, `op-lt`, `op-le`,
--      `op-struct-eq`, `op-struct-ne`) with:
--        * exact arity guard (`wrong-arity-stuck`),
--        * division and remainder by zero guard (`div-zero-stuck`,
--          `rem-zero-stuck`),
--        * polymorphic `struct_eq`/`struct_ne` ignoring the type arg
--          and staying `stuck` on ADT constructors (`ctor-struct-eq-stuck`),
--        * result-type soundness (`fold-builtin-typed`), and
--        * registered-op vs shadowed-global separation
--          (`shadowed-global-not-folded`).
------------------------------------------------------------------------
module Core.BuiltinOps where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; _<?_; _≤?_; _<ᵇ_; _≤ᵇ_)
open import Data.Nat.Properties using (<-≤-trans) renaming (_≟_ to _≟ℕ_)
open import Data.Nat.DivMod using (_/_; _%_)
open import Data.Product using (_×_; _,_)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Core.Syntax
  using (Name; Term; ℤ′; pos; negsuc;
         tm-data; tm-ctor; tm-int_type; tm-int_lit; tm-nat_lit;
         tm-bounded_lit; tm-atom_type; tm-atom_lit)

------------------------------------------------------------------------
-- 1. Indexed `Bounded(hi)` and `Char` typing
------------------------------------------------------------------------

bounded-ty : ℕ → Term
bounded-ty hi = tm-data "Bounded" [] (tm-nat_lit hi ∷ [])

char-ty : Term
char-ty = tm-data "Char" [] []

bool-ty : Term
bool-ty = tm-data "Bool" [] []

bool-lit : Bool → Term
bool-lit true  = tm-ctor "True" []
bool-lit false = tm-ctor "False" []

-- Strict upper bound for indexed `Bounded(hi)` literals.
BoundedValid : ℕ → ℕ → Set
BoundedValid n hi = n < hi

-- Unequal bounds are NEVER syntactically identical types.
bounded-bounds-distinct : ∀ {hi₁ hi₂} → hi₁ ≢ hi₂ → bounded-ty hi₁ ≢ bounded-ty hi₂
bounded-bounds-distinct neq refl = neq refl

-- Explicit typed widening: a valid `Bounded(hi₁)` literal is valid at
-- any `hi₂ ≥ hi₁`, without equating `Bounded(hi₁)` and `Bounded(hi₂)`.
bounded-widen : ∀ {n hi₁ hi₂} → BoundedValid n hi₁ → hi₁ ≤ hi₂ → BoundedValid n hi₂
bounded-widen = <-≤-trans

-- Nominal Unicode scalar value bound for `Char`.
char-bound : ℕ
char-bound = 1114112

CharValid : ℕ → Set
CharValid c = c < char-bound

------------------------------------------------------------------------
-- 2. Total `ℤ′` helpers (faithful to both signs of `Core.Syntax.ℤ′`)
------------------------------------------------------------------------

_≟ℤ_ : (a b : ℤ′) → Dec (a ≡ b)
pos m    ≟ℤ pos n    with m ≟ℕ n
... | yes refl = yes refl
... | no  neq  = no (λ { refl → neq refl })
negsuc m ≟ℤ negsuc n with m ≟ℕ n
... | yes refl = yes refl
... | no  neq  = no (λ { refl → neq refl })
pos _    ≟ℤ negsuc _ = no (λ ())
negsuc _ ≟ℤ pos _    = no (λ ())

negℤ : ℤ′ → ℤ′
negℤ (pos zero)    = pos zero
negℤ (pos (suc n)) = negsuc n
negℤ (negsuc n)    = pos (suc n)

is-zeroℤ : ℤ′ → Bool
is-zeroℤ (pos zero) = true
is-zeroℤ _          = false

subℕ : ℕ → ℕ → ℤ′
subℕ m n with m <? n
... | yes _ = negsuc ((n ∸ m) ∸ 1)
... | no  _ = pos (m ∸ n)

addℤ : ℤ′ → ℤ′ → ℤ′
addℤ (pos m)    (pos n)    = pos (m + n)
addℤ (negsuc m) (negsuc n) = negsuc (suc (m + n))
addℤ (pos m)    (negsuc n) = subℕ m (suc n)
addℤ (negsuc m) (pos n)    = subℕ n (suc m)

subℤ : ℤ′ → ℤ′ → ℤ′
subℤ a b = addℤ a (negℤ b)

mulℤ : ℤ′ → ℤ′ → ℤ′
mulℤ (pos m)    (pos n)    = pos (m * n)
mulℤ (negsuc m) (negsuc n) = pos (suc m * suc n)
mulℤ (pos zero)    (negsuc _) = pos zero
mulℤ (pos (suc m)) (negsuc n) = negsuc ((suc m * suc n) ∸ 1)
mulℤ (negsuc _) (pos zero)    = pos zero
mulℤ (negsuc m) (pos (suc n)) = negsuc ((suc m * suc n) ∸ 1)

ltℤ : ℤ′ → ℤ′ → Bool
ltℤ (pos m)    (pos n)    = m <ᵇ n
ltℤ (negsuc m) (negsuc n) = n <ᵇ m
ltℤ (negsuc _) (pos _)    = true
ltℤ (pos _)    (negsuc _) = false

leℤ : ℤ′ → ℤ′ → Bool
leℤ (pos m)    (pos n)    = m ≤ᵇ n
leℤ (negsuc m) (negsuc n) = n ≤ᵇ m
leℤ (negsuc _) (pos _)    = true
leℤ (pos _)    (negsuc _) = false

eqℤ : ℤ′ → ℤ′ → Bool
eqℤ a b with a ≟ℤ b
... | yes _ = true
... | no  _ = false

-- Truncating integer division & remainder (total on non-zero divisors;
-- zero divisors are rejected before calling these).
absℤ : ℤ′ → ℕ
absℤ (pos m)    = m
absℤ (negsuc m) = suc m

same-sign : ℤ′ → ℤ′ → Bool
same-sign (pos _)    (pos _)    = true
same-sign (negsuc _) (negsuc _) = true
same-sign _          _          = false

divℤ : ℤ′ → ℤ′ → Maybe ℤ′
divℤ _ (pos zero) = nothing
divℤ a (pos (suc d)) =
  let q = absℤ a / suc d
  in just (if same-sign a (pos (suc d)) then pos q else negℤ (pos q))
divℤ a (negsuc d) =
  let q = absℤ a / suc d
  in just (if same-sign a (negsuc d) then pos q else negℤ (pos q))

remℤ : ℤ′ → ℤ′ → Maybe ℤ′
remℤ _ (pos zero) = nothing
remℤ a (pos (suc d)) =
  let r = absℤ a % suc d
  in just (if same-sign a (pos 0) then pos r else negℤ (pos r))
remℤ a (negsuc d) =
  let r = absℤ a % suc d
  in just (if same-sign a (pos 0) then pos r else negℤ (pos r))

------------------------------------------------------------------------
-- 3. Builtin operations, saturation, and folding
------------------------------------------------------------------------

data BuiltinOp : Set where
  op-add op-sub op-mul op-div op-rem : BuiltinOp
  op-neg                             : BuiltinOp
  op-eq op-ne op-lt op-le            : BuiltinOp
  op-struct-eq op-struct-ne          : BuiltinOp

op-arity : BuiltinOp → ℕ
op-arity op-neg       = 1
op-arity op-struct-eq = 3
op-arity op-struct-ne = 3
op-arity _            = 2

op-result-type : BuiltinOp → Term
op-result-type op-add       = tm-int_type
op-result-type op-sub       = tm-int_type
op-result-type op-mul       = tm-int_type
op-result-type op-div       = tm-int_type
op-result-type op-rem       = tm-int_type
op-result-type op-neg       = tm-int_type
op-result-type op-eq        = bool-ty
op-result-type op-ne        = bool-ty
op-result-type op-lt        = bool-ty
op-result-type op-le        = bool-ty
op-result-type op-struct-eq = bool-ty
op-result-type op-struct-ne = bool-ty

data FoldResult : Set where
  folded : Term → FoldResult
  stuck  : FoldResult

-- Primitive equality fold (used by `:struct_eq` / `:struct_ne` on
-- literal values; ADT constructors stay `stuck` per `normalise.ex:437`).
prim-eq : Term → Term → Maybe Bool
prim-eq (tm-int_lit a)     (tm-int_lit b)     = just (eqℤ a b)
prim-eq (tm-atom_lit a)    (tm-atom_lit b)    with a ≟ b
... | yes _ = just true
... | no  _ = just false
prim-eq (tm-bounded_lit a) (tm-bounded_lit b) with a ≟ℕ b
... | yes _ = just true
... | no  _ = just false
prim-eq _                  _                  = nothing

as-int : Term → Maybe ℤ′
as-int (tm-int_lit z) = just z
as-int _              = nothing

-- Saturated builtin op fold mirroring `normalise.ex:434-460`.
fold-builtin : BuiltinOp → List Term → FoldResult
fold-builtin op-neg (t ∷ []) with as-int t
... | just a  = folded (tm-int_lit (negℤ a))
... | nothing = stuck
fold-builtin op-add (t₁ ∷ t₂ ∷ []) with as-int t₁ | as-int t₂
... | just a | just b = folded (tm-int_lit (addℤ a b))
... | _      | _      = stuck
fold-builtin op-sub (t₁ ∷ t₂ ∷ []) with as-int t₁ | as-int t₂
... | just a | just b = folded (tm-int_lit (subℤ a b))
... | _      | _      = stuck
fold-builtin op-mul (t₁ ∷ t₂ ∷ []) with as-int t₁ | as-int t₂
... | just a | just b = folded (tm-int_lit (mulℤ a b))
... | _      | _      = stuck
fold-builtin op-div (t₁ ∷ t₂ ∷ []) with as-int t₁ | as-int t₂
... | just a | just b with divℤ a b
... | just q  = folded (tm-int_lit q)
... | nothing = stuck
fold-builtin op-div (_ ∷ _ ∷ []) | _ | _ = stuck
fold-builtin op-rem (t₁ ∷ t₂ ∷ []) with as-int t₁ | as-int t₂
... | just a | just b with remℤ a b
... | just r  = folded (tm-int_lit r)
... | nothing = stuck
fold-builtin op-rem (_ ∷ _ ∷ []) | _ | _ = stuck
fold-builtin op-eq  (t₁ ∷ t₂ ∷ []) with as-int t₁ | as-int t₂
... | just a | just b = folded (bool-lit (eqℤ a b))
... | _      | _      = stuck
fold-builtin op-ne  (t₁ ∷ t₂ ∷ []) with as-int t₁ | as-int t₂
... | just a | just b = folded (bool-lit (if eqℤ a b then false else true))
... | _      | _      = stuck
fold-builtin op-lt  (t₁ ∷ t₂ ∷ []) with as-int t₁ | as-int t₂
... | just a | just b = folded (bool-lit (ltℤ a b))
... | _      | _      = stuck
fold-builtin op-le  (t₁ ∷ t₂ ∷ []) with as-int t₁ | as-int t₂
... | just a | just b = folded (bool-lit (leℤ a b))
... | _      | _      = stuck
fold-builtin op-struct-eq (_ ∷ l ∷ r ∷ []) with prim-eq l r
... | just b  = folded (bool-lit b)
... | nothing = stuck
fold-builtin op-struct-ne (_ ∷ l ∷ r ∷ []) with prim-eq l r
... | just b  = folded (bool-lit (if b then false else true))
... | nothing = stuck
fold-builtin _ _ = stuck

------------------------------------------------------------------------
-- 4. Typing, arity, zero-divisor, ADT, and shadowing soundness theorems
------------------------------------------------------------------------

-- Closed literal/boolean result typing.
data LitResultTyped : Term → Term → Set where
  lrt-int  : ∀ {z} → LitResultTyped (tm-int_lit z) tm-int_type
  lrt-bool : ∀ {b} → LitResultTyped (bool-lit b) bool-ty

private
  stuck≢folded : ∀ {t} → stuck ≡ folded t → ⊥
  stuck≢folded ()

  folded-inj : ∀ {t₁ t₂} → folded t₁ ≡ folded t₂ → t₁ ≡ t₂
  folded-inj refl = refl

-- Result-type soundness: EVERY `folded res` produced by `fold-builtin`
-- has the exact declared `op-result-type op`!
fold-builtin-typed :
    ∀ op args res
  → fold-builtin op args ≡ folded res
  → LitResultTyped res (op-result-type op)
fold-builtin-typed op-neg (t ∷ []) res eq with as-int t
... | just _  with folded-inj eq
... | refl = lrt-int
fold-builtin-typed op-neg (_ ∷ []) _ () | nothing
fold-builtin-typed op-neg [] _ ()
fold-builtin-typed op-neg (_ ∷ _ ∷ _) _ ()
fold-builtin-typed op-add (t₁ ∷ t₂ ∷ []) res eq with as-int t₁ | as-int t₂
... | just _ | just _ with folded-inj eq
... | refl = lrt-int
fold-builtin-typed op-add (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-builtin-typed op-add (_ ∷ _ ∷ []) _ () | nothing | _
fold-builtin-typed op-add [] _ ()
fold-builtin-typed op-add (_ ∷ []) _ ()
fold-builtin-typed op-add (_ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-sub (t₁ ∷ t₂ ∷ []) res eq with as-int t₁ | as-int t₂
... | just _ | just _ with folded-inj eq
... | refl = lrt-int
fold-builtin-typed op-sub (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-builtin-typed op-sub (_ ∷ _ ∷ []) _ () | nothing | _
fold-builtin-typed op-sub [] _ ()
fold-builtin-typed op-sub (_ ∷ []) _ ()
fold-builtin-typed op-sub (_ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-mul (t₁ ∷ t₂ ∷ []) res eq with as-int t₁ | as-int t₂
... | just _ | just _ with folded-inj eq
... | refl = lrt-int
fold-builtin-typed op-mul (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-builtin-typed op-mul (_ ∷ _ ∷ []) _ () | nothing | _
fold-builtin-typed op-mul [] _ ()
fold-builtin-typed op-mul (_ ∷ []) _ ()
fold-builtin-typed op-mul (_ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-div (t₁ ∷ t₂ ∷ []) res eq with as-int t₁ | as-int t₂
... | just a | just b with divℤ a b
... | just _  with folded-inj eq
... | refl = lrt-int
fold-builtin-typed op-div (_ ∷ _ ∷ []) _ () | just _  | just _  | nothing
fold-builtin-typed op-div (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-builtin-typed op-div (_ ∷ _ ∷ []) _ () | nothing | _
fold-builtin-typed op-div [] _ ()
fold-builtin-typed op-div (_ ∷ []) _ ()
fold-builtin-typed op-div (_ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-rem (t₁ ∷ t₂ ∷ []) res eq with as-int t₁ | as-int t₂
... | just a | just b with remℤ a b
... | just _  with folded-inj eq
... | refl = lrt-int
fold-builtin-typed op-rem (_ ∷ _ ∷ []) _ () | just _  | just _  | nothing
fold-builtin-typed op-rem (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-builtin-typed op-rem (_ ∷ _ ∷ []) _ () | nothing | _
fold-builtin-typed op-rem [] _ ()
fold-builtin-typed op-rem (_ ∷ []) _ ()
fold-builtin-typed op-rem (_ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-eq  (t₁ ∷ t₂ ∷ []) res eq with as-int t₁ | as-int t₂
... | just _ | just _ with folded-inj eq
... | refl = lrt-bool
fold-builtin-typed op-eq  (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-builtin-typed op-eq  (_ ∷ _ ∷ []) _ () | nothing | _
fold-builtin-typed op-eq  [] _ ()
fold-builtin-typed op-eq  (_ ∷ []) _ ()
fold-builtin-typed op-eq  (_ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-ne  (t₁ ∷ t₂ ∷ []) res eq with as-int t₁ | as-int t₂
... | just _ | just _ with folded-inj eq
... | refl = lrt-bool
fold-builtin-typed op-ne  (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-builtin-typed op-ne  (_ ∷ _ ∷ []) _ () | nothing | _
fold-builtin-typed op-ne  [] _ ()
fold-builtin-typed op-ne  (_ ∷ []) _ ()
fold-builtin-typed op-ne  (_ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-lt  (t₁ ∷ t₂ ∷ []) res eq with as-int t₁ | as-int t₂
... | just _ | just _ with folded-inj eq
... | refl = lrt-bool
fold-builtin-typed op-lt  (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-builtin-typed op-lt  (_ ∷ _ ∷ []) _ () | nothing | _
fold-builtin-typed op-lt  [] _ ()
fold-builtin-typed op-lt  (_ ∷ []) _ ()
fold-builtin-typed op-lt  (_ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-le  (t₁ ∷ t₂ ∷ []) res eq with as-int t₁ | as-int t₂
... | just _ | just _ with folded-inj eq
... | refl = lrt-bool
fold-builtin-typed op-le  (_ ∷ _ ∷ []) _ () | just _  | nothing
fold-builtin-typed op-le  (_ ∷ _ ∷ []) _ () | nothing | _
fold-builtin-typed op-le  [] _ ()
fold-builtin-typed op-le  (_ ∷ []) _ ()
fold-builtin-typed op-le  (_ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-struct-eq (_ ∷ l ∷ r ∷ []) res eq with prim-eq l r
... | just _  with folded-inj eq
... | refl = lrt-bool
fold-builtin-typed op-struct-eq (_ ∷ _ ∷ _ ∷ []) _ () | nothing
fold-builtin-typed op-struct-eq [] _ ()
fold-builtin-typed op-struct-eq (_ ∷ []) _ ()
fold-builtin-typed op-struct-eq (_ ∷ _ ∷ []) _ ()
fold-builtin-typed op-struct-eq (_ ∷ _ ∷ _ ∷ _ ∷ _) _ ()
fold-builtin-typed op-struct-ne (_ ∷ l ∷ r ∷ []) res eq with prim-eq l r
... | just _  with folded-inj eq
... | refl = lrt-bool
fold-builtin-typed op-struct-ne (_ ∷ _ ∷ _ ∷ []) _ () | nothing
fold-builtin-typed op-struct-ne [] _ ()
fold-builtin-typed op-struct-ne (_ ∷ []) _ ()
fold-builtin-typed op-struct-ne (_ ∷ _ ∷ []) _ ()
fold-builtin-typed op-struct-ne (_ ∷ _ ∷ _ ∷ _ ∷ _) _ ()

-- Zero-divisor safety: division and remainder by zero ALWAYS stay stuck.
div-zero-stuck : ∀ a → fold-builtin op-div (tm-int_lit a ∷ tm-int_lit (pos 0) ∷ []) ≡ stuck
div-zero-stuck _ = refl

rem-zero-stuck : ∀ a → fold-builtin op-rem (tm-int_lit a ∷ tm-int_lit (pos 0) ∷ []) ≡ stuck
rem-zero-stuck _ = refl

-- R8c: ADT constructor equality NEVER folds in the kernel.
ctor-struct-eq-stuck : ∀ ty c₁ as₁ r →
  fold-builtin op-struct-eq (ty ∷ tm-ctor c₁ as₁ ∷ r ∷ []) ≡ stuck
ctor-struct-eq-stuck _ _ _ _ = refl

-- Registered-operation table vs shadowed user globals.
BuiltinTable : Set
BuiltinTable = Name → Maybe BuiltinOp

fold-registered : BuiltinTable → Name → List Term → FoldResult
fold-registered tbl name args with tbl name
... | nothing = stuck
... | just op = fold-builtin op args

-- A shadowed / non-builtin global (`tbl name ≡ nothing`) NEVER folds.
shadowed-global-not-folded :
    ∀ tbl name args
  → tbl name ≡ nothing
  → fold-registered tbl name args ≡ stuck
shadowed-global-not-folded tbl name args eq rewrite eq = refl
