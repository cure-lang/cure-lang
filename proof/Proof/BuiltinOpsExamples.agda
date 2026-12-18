------------------------------------------------------------------------
-- M7a Positive & Negative Controls: Indexed Bounded, Char, and Builtin
-- Operation Folds
------------------------------------------------------------------------
module Proof.BuiltinOpsExamples where

open import Data.Bool using (true)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (ℕ; s≤s; z≤n; _<ᵇ_)
open import Data.Unit using (tt)
open import Data.Nat.Properties using (<ᵇ⇒<)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Relation.Nullary using (yes; no)

open import Core.Syntax
  using (Name; Term; pos; negsuc; tm-int_type; tm-int_lit; tm-atom_lit;
         tm-bounded_lit; tm-ctor; tm-type)
open import Core.Universe using (l0)
open import Core.BuiltinOps
  using (bounded-ty; bool-ty; bool-lit; BoundedValid; bounded-bounds-distinct;
         bounded-widen; CharValid; BuiltinOp; op-add; op-sub; op-mul;
         op-div; op-rem; op-neg; op-eq; op-lt; op-struct-eq; op-struct-ne;
         FoldResult; folded; stuck; fold-builtin; div-zero-stuck; rem-zero-stuck;
         ctor-struct-eq-stuck; BuiltinTable; fold-registered;
         shadowed-global-not-folded)

------------------------------------------------------------------------
-- Positive controls
------------------------------------------------------------------------

-- Indexed `Bounded(4)` literal `2` widens explicitly to `Bounded(10)`.
bounded-2-in-4 : BoundedValid 2 4
bounded-2-in-4 = s≤s (s≤s (s≤s z≤n))

bounded-2-widened-to-10 : BoundedValid 2 10
bounded-2-widened-to-10 =
  bounded-widen bounded-2-in-4 (s≤s (s≤s (s≤s (s≤s z≤n))))

-- Nominal `Char` bound (`'A' = 65 < 1114112`).
char-A-valid : CharValid 65
char-A-valid = <ᵇ⇒< 65 1114112 tt

-- Saturated arithmetic folds (both signs of `ℤ′`):
add-pos-neg :
  fold-builtin op-add (tm-int_lit (pos 5) ∷ tm-int_lit (negsuc 1) ∷ [])
  ≡ folded (tm-int_lit (pos 3))
add-pos-neg = refl

neg-pos :
  fold-builtin op-neg (tm-int_lit (pos 7) ∷ [])
  ≡ folded (tm-int_lit (negsuc 6))
neg-pos = refl

div-nonzero :
  fold-builtin op-div (tm-int_lit (pos 7) ∷ tm-int_lit (pos 2) ∷ [])
  ≡ folded (tm-int_lit (pos 3))
div-nonzero = refl

-- Polymorphic `struct_eq` ignores type arg and folds on primitive literals:
struct-eq-atoms :
  fold-builtin op-struct-eq (tm-type l0 ∷ tm-atom_lit "ok" ∷ tm-atom_lit "ok" ∷ [])
  ≡ folded (bool-lit true)
struct-eq-atoms = refl

struct-ne-bounded :
  fold-builtin op-struct-ne (bounded-ty 4 ∷ tm-bounded_lit 1 ∷ tm-bounded_lit 2 ∷ [])
  ≡ folded (bool-lit true)
struct-ne-bounded = refl

------------------------------------------------------------------------
-- Negative controls
------------------------------------------------------------------------

-- Unequal `Bounded` bounds are distinct types (never equated):
bounded-4-neq-10 : bounded-ty 4 ≢ bounded-ty 10
bounded-4-neq-10 = bounded-bounds-distinct (λ ())

-- Partial application and overapplication stay stuck:
add-partial-stuck : fold-builtin op-add (tm-int_lit (pos 1) ∷ []) ≡ stuck
add-partial-stuck = refl

add-overapplied-stuck :
  fold-builtin op-add (tm-int_lit (pos 1) ∷ tm-int_lit (pos 2) ∷ tm-int_lit (pos 3) ∷ []) ≡ stuck
add-overapplied-stuck = refl

-- Division and remainder by zero stay stuck:
div-by-zero-is-stuck :
  fold-builtin op-div (tm-int_lit (pos 9) ∷ tm-int_lit (pos 0) ∷ []) ≡ stuck
div-by-zero-is-stuck = div-zero-stuck (pos 9)

rem-by-zero-is-stuck :
  fold-builtin op-rem (tm-int_lit (pos 9) ∷ tm-int_lit (pos 0) ∷ []) ≡ stuck
rem-by-zero-is-stuck = rem-zero-stuck (pos 9)

-- ADT constructor equality stays stuck (R8c):
adt-struct-eq-is-stuck :
  fold-builtin op-struct-eq (tm-type l0 ∷ tm-ctor "Zero" [] ∷ tm-ctor "Zero" [] ∷ []) ≡ stuck
adt-struct-eq-is-stuck = ctor-struct-eq-stuck (tm-type l0) "Zero" [] (tm-ctor "Zero" [])

-- Shadowed user global is NOT folded:
shadowed-tbl : BuiltinTable
shadowed-tbl _ = nothing

shadowed-add-stays-stuck :
  fold-registered shadowed-tbl "MyMod#add" (tm-int_lit (pos 1) ∷ tm-int_lit (pos 2) ∷ []) ≡ stuck
shadowed-add-stays-stuck =
  shadowed-global-not-folded shadowed-tbl "MyMod#add"
    (tm-int_lit (pos 1) ∷ tm-int_lit (pos 2) ∷ []) refl
