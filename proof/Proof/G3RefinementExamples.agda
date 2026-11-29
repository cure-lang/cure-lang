------------------------------------------------------------------------
-- Positive and negative controls for G3 (`Core.TypedErasure`,
-- `Core.BeamLowering`, and `Core.G3Refinement`).
------------------------------------------------------------------------
module Proof.G3RefinementExamples where

open import Data.List using ([]; _∷_)
open import Data.Nat using (zero; suc)
open import Data.Product using (_,_)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Core.Grade using (unrestricted; erased; linear)
open import Core.Syntax using (Term; tm-var; tm-atom_lit; tm-lam; tm-let; tm-app; tm-ctor; tm-case; tm-hole; tm-atom_type)
import Core.TypedErasure as TE
import Core.BeamLowering as BL
import Core.G3Refinement as G3

------------------------------------------------------------------------
-- 1. Nullary constructor lowers to bare Erlang atom.
------------------------------------------------------------------------

zero-term : Term
zero-term = tm-ctor "Zero" []

zero-compiles-to-atom : G3.compile-to-erl zero-term ≡ BL.erl-atom "Zero"
zero-compiles-to-atom = refl

zero-evaluates-to-atom : BL.eval-erl 5 [] (G3.compile-to-erl zero-term) ≡ BL.erl-done (BL.erl-v-atom "Zero")
zero-evaluates-to-atom = refl

------------------------------------------------------------------------
-- 2. N-ary constructor lowers to tagged Erlang tuple `{Tag, Fields...}`.
------------------------------------------------------------------------

one-term : Term
one-term = tm-ctor "Succ" (zero-term ∷ [])

one-compiles-to-tuple : G3.compile-to-erl one-term ≡ BL.erl-tuple "Succ" (BL.erl-atom "Zero" ∷ [])
one-compiles-to-tuple = refl

one-evaluates-to-tuple : BL.eval-erl 5 [] (G3.compile-to-erl one-term)
  ≡ BL.erl-done (BL.erl-v-tuple "Succ" (BL.erl-v-atom "Zero" ∷ []))
one-evaluates-to-tuple = refl

------------------------------------------------------------------------
-- 3. `let x = v in x` administrative collapse preserves observable value.
------------------------------------------------------------------------

let-id-term : Term
let-id-term = tm-let unrestricted tm-atom_type (tm-atom_lit "ok") (tm-var 0)

let-id-collapses : G3.compile-to-erl let-id-term ≡ BL.erl-atom "ok"
let-id-collapses = refl

let-id-evaluates : BL.eval-erl 5 [] (G3.compile-to-erl let-id-term) ≡ BL.erl-done (BL.erl-v-atom "ok")
let-id-evaluates = refl

------------------------------------------------------------------------
-- 4. Closure application and dependent `case` dispatch on tagged tuple.
------------------------------------------------------------------------

pred-term : Term
pred-term =
  tm-app
    (tm-lam unrestricted tm-atom_type
      (tm-case (tm-var 0) tm-atom_type
        ( ("Zero" , 0 , tm-ctor "Zero" [])
        ∷ ("Succ" , 1 , tm-var 0)
        ∷ [] )))
    one-term

pred-one-evaluates-to-zero :
  BL.eval-erl 10 [] (G3.compile-to-erl pred-term) ≡ BL.erl-done (BL.erl-v-atom "Zero")
pred-one-evaluates-to-zero = refl

------------------------------------------------------------------------
-- 5. Negative controls: holes excluded; erased dropped; linear kept.
------------------------------------------------------------------------

hole-excluded : ¬ TE.RuntimeTerm (tm-hole "todo")
hole-excluded = TE.hole-not-runtime "todo"

erased-dropped : TE.filter-present (erased ∷ linear ∷ []) ("proof" ∷ "payload" ∷ []) ≡ "payload" ∷ []
erased-dropped = refl
