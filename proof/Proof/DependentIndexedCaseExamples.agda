------------------------------------------------------------------------
-- M7c Dependent-Typing Indexed Case Integration: Positive & Negative
-- Controls (using Phase 5's `eta-conversion`!).
------------------------------------------------------------------------
module Proof.DependentIndexedCaseExamples where

open import Data.Bool using (true; false)
open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (just; nothing)
open import Data.Product using (Σ; _,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Core.Universe using (l0)
open import Core.Syntax
  using (Name; Term; Branch; Sub; tm-type; tm-var; tm-ctor; tm-nat_lit;
         tm-int_type; tm-int_lit; tm-app; tm-global; tm-lam; pos;
         sc-int_type)
open import Core.Grade using (unrestricted)
open import Core.Signature using (IndEnv; Family; Ctor; fam-ctors)
open import Core.Reduction using (Signature; findBranch)
open import Core.Typing using (⟨⟩; extend; Conversion)
import Core.DependentTyping as DT
import Core.IndexUnification as IU
open import Proof.JointEtaConversionModel using (eta-conversion)
import Proof.DependentIndexedCase as DIC

------------------------------------------------------------------------
-- GADT Fixture: `Vec0` indexed by `Nat` (`VNil : Vec0 Z`, `VCons : Vec0 (S n)`)
------------------------------------------------------------------------

ctor-VNil : Ctor
ctor-VNil = record
  { ctor-name    = "VNil"
  ; ctor-args    = []
  ; ctor-indices = tm-ctor "Z" [] ∷ []
  ; ctor-params  = []
  }

ctor-VCons : Ctor
ctor-VCons = record
  { ctor-name    = "VCons"
  ; ctor-args    = ("n" , tm-int_type) ∷ []
  ; ctor-indices = tm-ctor "S" (tm-var 0 ∷ []) ∷ []
  ; ctor-params  = []
  }

fam-Vec0 : Family
fam-Vec0 = record
  { fam-name    = "Vec0"
  ; fam-params  = []
  ; fam-indices = ("n" , tm-int_type) ∷ []
  ; fam-level   = l0
  ; fam-ctors   = ctor-VNil ∷ ctor-VCons ∷ []
  ; universe-ok = true
  ; positive    = true
  }

vec-ind : IndEnv
vec-ind = record
  { families = fam-Vec0 ∷ []
  ; builtins = λ _ → nothing
  }

vcons-goal : Term
vcons-goal = DT.branchGoal "VCons" [] ctor-VCons tm-int_type

-- A global `vcons-body` of type `vcons-goal` gives a closed well-typed
-- branch body for `VCons` under `extend ⟨⟩ tm-int_type`.
vec-sig : Signature
vec-sig = record { body = λ _ → nothing ; type-of = λ _ → just vcons-goal }

open DT.Typing vec-ind vec-sig eta-conversion
open DIC.IndexedCase vec-ind vec-sig eta-conversion

------------------------------------------------------------------------
-- Positive control: `case` on `Vec0 (S Z)` with ONLY `VCons` branch
-- (`VNil` omitted as `uv-impossible`), using `eta-conversion`!
------------------------------------------------------------------------

vcons-branch-typed :
  Branches ⟨⟩ fam-Vec0 [] tm-int_type (("VCons" , 1 , tm-global "vcons-body") ∷ [])
vcons-branch-typed =
  br∷ refl refl
    (DT.op∷ DT.op[])
    (wf∷ wf[] sc-int_type ⇒-int_type)
    (⇐-infer (⇒-global refl) (Conversion.≈-refl eta-conversion))
    br[]

vec-sn-admitted :
  IndexedCaseAdmitted ⟨⟩ fam-Vec0 []
    (tm-ctor "S" (tm-ctor "Z" [] ∷ []) ∷ []) tm-int_type
    (("VCons" , 1 , tm-global "vcons-body") ∷ []) (fam-ctors fam-Vec0) 5
vec-sn-admitted = indexed-case-admitted vcons-branch-typed refl

-- GADT Canonical-Form Dispatch Progress: on `VCons (Z)` (whose index `S Z`
-- matches `scrut-idxs`), `findBranch "VCons"` MUST succeed!
vec-sn-dispatches-vcons :
  Σ Branch (λ br → findBranch "VCons" (("VCons" , 1 , tm-global "vcons-body") ∷ []) ≡ just br)
vec-sn-dispatches-vcons =
  indexed-case-dispatch-progress vec-sn-admitted ctor-VCons (there (here refl))
    (λ _ → tm-ctor "Z" []) (refl , tt)

------------------------------------------------------------------------
-- Negative controls
------------------------------------------------------------------------

-- 1. Omitting `VNil` on `Vec0 0` (`tm-nat_lit 0`) is rejected:
vec-0-omits-vnil-rejected :
  IU.check-indexed-coverage 5 [] (tm-nat_lit 0 ∷ [])
    (DIC.family-index-specs [] (fam-ctors fam-Vec0)) ≡ false
vec-0-omits-vnil-rejected = refl

-- 2. Omitting `VNil` on open `plus k m` (`uv-undecided`) is rejected:
open-plus : Term
open-plus = tm-app (tm-app (tm-global "plus") (tm-var 2)) (tm-var 3)

vec-open-undecided-rejected :
  IU.ctor-covered 5 (DIC.branch-names (("VCons" , 1 , tm-global "vcons-body") ∷ [])) (open-plus ∷ [])
    (DIC.ctor-to-index-spec [] ctor-VNil) ≡ false
vec-open-undecided-rejected =
  indexed-case-undecided-refused 5 (("VCons" , 1 , tm-global "vcons-body") ∷ [])
    (open-plus ∷ []) [] ctor-VNil refl refl
