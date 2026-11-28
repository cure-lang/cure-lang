------------------------------------------------------------------------
-- Positive and negative controls for M3 (Core.ClosureContext):
-- - Defined lambda closures, constructors, canonical data, and residual
--   cases inhabit Built stores and survive subsequent opaque extensions.
-- - Escaped de Bruijn levels cannot be admitted at out-of-range depth.
-- - Stores with defined locals are rejected by OpaqueOnly.
------------------------------------------------------------------------
module Proof.ClosureContextExamples where

open import Data.Empty using (⊥)
open import Data.Unit using (⊤; tt)
open import Data.List using ([]; _∷_)
open import Data.Nat using (ℕ; zero; suc; z<s)
import Data.Nat.Properties as Nat
open import Data.Product using (_,_)
import Data.Vec as V
import Data.Fin as Fin
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Core.Syntax
open import Core.Grade using (unrestricted)
open import Core.Typing using (⟨⟩; extend)
import Core.ClosureEval as E
import Core.ClosureScope as S
import Core.ClosureContext as CC
import Proof.ClosureEvaluation as M

-- 1. Defined identity lambda closure `λ (x : Atom) → x` at depth 0,
--    followed by an opaque binder `y : Atom` at depth 1.
atom-ty-0 : CC.Admitted 0 E.v-atom-type tm-atom_type
atom-ty-0 = CC.admitted S.s-atom-type M.d-atom-type

id-lam-val : E.Value
id-lam-val = E.v-lam unrestricted E.v-atom-type [] (tm-var 0)

id-lam-ty-val : E.Value
id-lam-ty-val = E.v-pi unrestricted E.v-atom-type [] tm-atom_type

id-lam-admitted : CC.Admitted 0 id-lam-val (tm-lam unrestricted tm-atom_type (tm-var 0))
id-lam-admitted = CC.admitted
  (S.s-lam S.s-atom-type S.s[] (sc-var z<s))
  (M.d-lam M.d-atom-type M.d[])

id-lam-ty-admitted : CC.Admitted 0 id-lam-ty-val (tm-pi unrestricted tm-atom_type tm-atom_type)
id-lam-ty-admitted = CC.admitted
  (S.s-pi S.s-atom-type S.s[] sc-atom_type)
  (M.d-pi M.d-atom-type M.d[])

store-after-defined-and-opaque : CC.Store tt 2
store-after-defined-and-opaque =
  CC.extend-opaque (CC.defined (CC.empty tt) id-lam-ty-val id-lam-val) E.v-atom-type unrestricted

built-defined-then-opaque :
  CC.Built store-after-defined-and-opaque
    (extend (extend ⟨⟩ (tm-pi unrestricted tm-atom_type tm-atom_type)) tm-atom_type)
built-defined-then-opaque =
  CC.b-opaque
    (CC.b-defined CC.b-empty id-lam-ty-admitted id-lam-admitted)
    (CC.admitted S.s-atom-type M.d-atom-type)
    unrestricted

-- The defined closure survives the subsequent opaque binder intact.
closure-survives :
  V.lookup (CC.environment store-after-defined-and-opaque) (Fin.suc Fin.zero) ≡ id-lam-val
closure-survives =
  CC.defined-survives-opaque (CC.empty tt) id-lam-ty-val id-lam-val E.v-atom-type unrestricted

-- 2. Defined constructor & residual-case value at depth 1 (after one opaque binder).
ctor-val : E.Value
ctor-val = E.v-ctor "Wrap" (E.v-atom "ok" ∷ [])

ctor-admitted : CC.Admitted 1 ctor-val (tm-ctor "Wrap" (tm-atom_lit "ok" ∷ []))
ctor-admitted = CC.admitted
  (S.s-ctor (S.s∷ S.s-atom S.s[]))
  (M.d-ctor (M.d∷ M.d-atom M.d[]))

residual-case-val : E.Value
residual-case-val = E.v-neutral (E.n-case (E.n-var 0) [] tm-atom_type (("Wrap" , 1 , tm-var 0) ∷ []))

residual-case-admitted :
  CC.Admitted 1 residual-case-val
    (tm-case (tm-var 0) tm-atom_type (("Wrap" , 1 , tm-var 0) ∷ []))
residual-case-admitted = CC.admitted
  (S.s-neutral (S.s-case (S.s-var z<s) S.s[] sc-atom_type (sb∷ (sbranch (sc-var z<s)) sb[])))
  (M.d-neutral (M.d-case (M.d-var z<s) M.d[]))

store-with-residual : CC.Store tt 3
store-with-residual =
  CC.extend-opaque
    (CC.defined (CC.extend-opaque (CC.empty tt) E.v-atom-type unrestricted) E.v-atom-type residual-case-val)
    E.v-atom-type unrestricted

built-with-residual :
  CC.Built store-with-residual (extend (extend (extend ⟨⟩ tm-atom_type) tm-atom_type) tm-atom_type)
built-with-residual =
  CC.b-opaque
    (CC.b-defined
      (CC.b-opaque CC.b-empty atom-ty-0 unrestricted)
      (CC.admitted S.s-atom-type M.d-atom-type)
      residual-case-admitted)
    (CC.admitted S.s-atom-type M.d-atom-type)
    unrestricted

residual-survives :
  V.lookup (CC.environment store-with-residual) (Fin.suc Fin.zero) ≡ residual-case-val
residual-survives =
  CC.defined-survives-opaque
    (CC.extend-opaque (CC.empty tt) E.v-atom-type unrestricted)
    E.v-atom-type residual-case-val E.v-atom-type unrestricted

-- 3. Negative control: an escaped level `n` is rejected at depth `n`.
escaped-level-refused : ∀ {n t} → CC.Admitted n (E.v-neutral (E.n-var n)) t → ⊥
escaped-level-refused (CC.admitted (S.s-neutral (S.s-var inside)) _) = Nat.<-irrefl refl inside

-- 4. Negative control: a store containing a defined local is NOT OpaqueOnly.
defined-not-opaque : CC.OpaqueOnly built-defined-then-opaque → ⊥
defined-not-opaque ()
