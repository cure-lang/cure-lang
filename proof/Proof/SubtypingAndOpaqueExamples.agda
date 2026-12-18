------------------------------------------------------------------------
-- M7b Positive & Negative Controls: Opaque Families, Directed Subtyping,
-- and Effect Continuation Constraints
------------------------------------------------------------------------
module Proof.SubtypingAndOpaqueExamples where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Data.Nat using (s≤s; z≤n)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Core.Grade using (erased; linear; unrestricted)
open import Core.Universe using (l0; l1; fin≤fin)
open import Core.Syntax using (tm-type; tm-var; tm-pi; tm-int_type; tm-atom_type)
open import Core.SubtypingAndOpaque
  using (FamilyMeta; family-meta; EmptyExFalsoAllowed; check-case-eliminable;
         opaque-no-ex-falso; opaque-case-rejected;
         any-ty; list-ty; _≤ₜ_; sub-refl; sub-any; sub-univ; sub-pi; sub-list;
         sub-trans; any-not-sub-int; pi-grade-mismatch;
         EffectContValid; effect-cont-valid;
         erased-effect-cont-rejected; dependent-effect-cont-rejected)

------------------------------------------------------------------------
-- Positive controls
------------------------------------------------------------------------

-- Non-opaque `Empty` (0 constructors) permits ex-falso elimination:
fam-Empty : FamilyMeta
fam-Empty = family-meta "Empty" false 0

empty-allows-ex-falso : EmptyExFalsoAllowed fam-Empty
empty-allows-ex-falso = refl , refl
  where open import Data.Product using (_,_)

-- Directed subtyping: `List Int ≤ₜ List Any`, `Type 0 ≤ₜ Type 1`,
-- contravariant/covariant `Π`: `(Any → Int) ≤ₜ (Int → Any)`.
list-int-sub-any : list-ty tm-int_type ≤ₜ list-ty any-ty
list-int-sub-any = sub-list sub-any

univ-0-sub-1 : tm-type l0 ≤ₜ tm-type l1
univ-0-sub-1 = sub-univ (fin≤fin (z≤n))

pi-contra-co :
  tm-pi unrestricted any-ty tm-int_type ≤ₜ tm-pi unrestricted tm-int_type any-ty
pi-contra-co = sub-pi sub-any sub-any

-- Transitivity chains `List (Type 0) ≤ₜ List (Type 1) ≤ₜ List Any`:
list-trans : list-ty (tm-type l0) ≤ₜ list-ty any-ty
list-trans = sub-trans (sub-list univ-0-sub-1) (sub-list sub-any)

-- Valid non-dependent unrestricted effect continuation `Int → Effect Atom`:
valid-eff-cont : EffectContValid unrestricted tm-int_type tm-atom_type
valid-eff-cont = effect-cont-valid refl refl

------------------------------------------------------------------------
-- Negative controls
------------------------------------------------------------------------

-- Opaque `Any` (0 constructors) CANNOT inherit ex-falso elimination:
fam-Any : FamilyMeta
fam-Any = family-meta "Any" true 0

any-no-ex-falso : ¬ EmptyExFalsoAllowed fam-Any
any-no-ex-falso = opaque-no-ex-falso fam-Any refl

any-case-refused : check-case-eliminable fam-Any ≡ false
any-case-refused = opaque-case-rejected fam-Any refl

-- Subtyping is strictly asymmetric (`Any ≰ₜ Int`):
any-not-int : ¬ (any-ty ≤ₜ tm-int_type)
any-not-int = any-not-sub-int

-- Grade mismatch is rejected by subtyping:
no-erased-to-unrestricted :
  ¬ (tm-pi erased tm-int_type tm-int_type ≤ₜ tm-pi unrestricted tm-int_type tm-int_type)
no-erased-to-unrestricted = pi-grade-mismatch

-- Erased and dependent effect continuations are rejected:
no-erased-eff : ¬ EffectContValid erased tm-int_type tm-atom_type
no-erased-eff = erased-effect-cont-rejected tm-int_type tm-atom_type

no-dependent-eff : ¬ EffectContValid linear tm-int_type (tm-var 0)
no-dependent-eff = dependent-effect-cont-rejected linear tm-int_type
