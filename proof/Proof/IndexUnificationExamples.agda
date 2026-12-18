------------------------------------------------------------------------
-- M7c Positive & Negative Controls: Indexed Branch Refinement & GADT
-- Coverage
--
-- Positive controls:
--   1. `Vec A (S n)`: `VNil` (index `Z`) is `uv-impossible` against
--      `S n`, so a branch list containing only `["VCons"]` passes
--      `check-indexed-coverage`, and `omitted-branch-unreachable` proves
--      no substitution can equate `Z` with `S n`.
--   2. `Vec A 0` (compact `tm-nat_lit 0`): `VCons` (index `S m`) is
--      `uv-impossible` via the compact Nat ↔ Z/S bridge, so `["VNil"]`
--      passes coverage.
--   3. `Bounded` literal clash: `tm-bounded_lit 0` vs `Next` is
--      `uv-impossible`.
--
-- Negative controls:
--   1. Omitting `VNil` on `Vec A 0` (compact `tm-nat_lit 0`) is REJECTED
--      (closing the coverage-soundness hole noted in `kernel.ex:1902`).
--   2. Omitting a branch when the scrutinee index is an open application
--      (`plus k m`) yields `uv-undecided` and is REJECTED by
--      `undecided-cannot-be-omitted`.
--   3. Missing real branch on `Vec A (S n)` (`[]` branches) is REJECTED.
------------------------------------------------------------------------
module Proof.IndexUnificationExamples where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Core.Syntax
  using (Sub; Term; tm-var; tm-ctor; tm-nat_lit; tm-bounded_lit;
         tm-app; tm-global)
open import Core.IndexUnification
  using (UnifyVerdict; uv-solved; uv-undecided; uv-impossible;
         CtorIndexSpec; ctor-index-spec;
         unify-one; unify-pairs; AllExpandEq;
         ctor-covered; check-indexed-coverage;
         omitted-branch-unreachable; undecided-cannot-be-omitted)

------------------------------------------------------------------------
-- `Vec` constructor index specs (`VNil : Vec A Z`, `VCons : Vec A (S m)`)
------------------------------------------------------------------------

vec-vnil : CtorIndexSpec
vec-vnil = ctor-index-spec "VNil" (tm-ctor "Z" [] ∷ [])

vec-vcons : CtorIndexSpec
vec-vcons = ctor-index-spec "VCons" (tm-ctor "S" (tm-var 0 ∷ []) ∷ [])

vec-ctors : Data.List.List CtorIndexSpec
vec-ctors = vec-vnil ∷ vec-vcons ∷ []

------------------------------------------------------------------------
-- Positive controls
------------------------------------------------------------------------

-- 1. `Vec A (S n)`: `["VCons"]` alone is complete (`VNil` impossible).
vec-sn-covered :
  check-indexed-coverage 5 ("VCons" ∷ []) (tm-ctor "S" (tm-var 1 ∷ []) ∷ []) vec-ctors ≡ true
vec-sn-covered = refl

vec-sn-vnil-unreachable :
  ∀ (θ : Sub) → ¬ AllExpandEq θ (tm-ctor "Z" [] ∷ []) (tm-ctor "S" (tm-var 1 ∷ []) ∷ [])
vec-sn-vnil-unreachable =
  omitted-branch-unreachable 5 ("VCons" ∷ []) (tm-ctor "S" (tm-var 1 ∷ []) ∷ [])
    vec-ctors vec-vnil vec-sn-covered (here refl) refl

-- 2. `Vec A 0` (compact `tm-nat_lit 0`): `["VNil"]` alone is complete (`VCons` impossible).
vec-0-covered :
  check-indexed-coverage 5 ("VNil" ∷ []) (tm-nat_lit 0 ∷ []) vec-ctors ≡ true
vec-0-covered = refl

-- 3. `Bounded` literal clash (`0` vs `Next`):
bounded-0-vs-next :
  unify-one 5 (tm-bounded_lit 0) (tm-ctor "Next" (tm-var 0 ∷ tm-var 1 ∷ [])) ≡ uv-impossible
bounded-0-vs-next = refl

------------------------------------------------------------------------
-- Negative controls
------------------------------------------------------------------------

-- 1. Omitting `VNil` on `Vec A 0` (`tm-nat_lit 0`) MUST be rejected!
vec-0-missing-vnil-rejected :
  check-indexed-coverage 5 [] (tm-nat_lit 0 ∷ []) vec-ctors ≡ false
vec-0-missing-vnil-rejected = refl

-- 2. Open/computed scrutinee index `plus k m` yields `uv-undecided`
--    and CANNOT be omitted!
open-plus-idx : Term
open-plus-idx = tm-app (tm-app (tm-global "plus") (tm-var 2)) (tm-var 3)

open-idx-undecided :
  unify-pairs 5 (tm-ctor "Z" [] ∷ []) (open-plus-idx ∷ []) ≡ uv-undecided
open-idx-undecided = refl

open-idx-cannot-omit-vnil :
  ctor-covered 5 ("VCons" ∷ []) (open-plus-idx ∷ []) vec-vnil ≡ false
open-idx-cannot-omit-vnil =
  undecided-cannot-be-omitted 5 ("VCons" ∷ []) (open-plus-idx ∷ []) vec-vnil refl open-idx-undecided

-- 3. Missing real branch `VCons` on `Vec A (S n)` is rejected:
vec-sn-missing-vcons-rejected :
  check-indexed-coverage 5 [] (tm-ctor "S" (tm-var 1 ∷ []) ∷ []) vec-ctors ≡ false
vec-sn-missing-vcons-rejected = refl
