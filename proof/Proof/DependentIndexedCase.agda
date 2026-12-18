------------------------------------------------------------------------
-- M7c (Dependent-Typing Indexed Case Integration):
--
-- Integrates `Core.IndexUnification` directly with `Core.DependentTyping`
-- (`branchGoal`, `Motive`, `Branches`) and `Core.Reduction.findBranch`:
--
--   1. `family-index-specs` extracts each declared constructor's
--      parameter-specialized result indices using the exact same
--      `Core.LocalFrame.specializeParameters` expression as
--      `Core.DependentTyping.branchGoal`.
--   2. `IndexedCaseAdmitted` pairs `Core.DependentTyping.Typing.Branches`
--      on all present branches with `Core.IndexUnification.check-indexed-coverage`
--      on all declared constructors of `family`.
--   3. `indexed-case-omitted-unreachable` proves that any omitted
--      constructor's expanded specialized result indices can NEVER match
--      `scrut-idxs` under any substitution `θ`.
--   4. `indexed-case-dispatch-progress` proves the GADT canonical-form
--      dispatch theorem: for ANY declared constructor `c` of `family`
--      whose expanded specialized result indices match `scrut-idxs` under
--      some substitution `θ`, `findBranch (ctor-name c) brs` MUST find a
--      matching branch (so an omitted impossible branch can NEVER be
--      reached at runtime!).
--   5. `indexed-case-undecided-refused` proves that an `uv-undecided`
--      constructor can NEVER be omitted.
------------------------------------------------------------------------
module Proof.DependentIndexedCase where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _×_; _,_; proj₁)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (yes; no; ¬_)

open import Core.Syntax using (Name; Term; Branch; Sub)
open import Core.Signature
  using (IndEnv; Family; Ctor; fam-ctors; ctor-name; ctor-args; ctor-indices)
open import Core.Reduction using (Signature; findBranch)
open import Core.Typing using (Ctx; Conversion)
import Core.LocalFrame as F
import Core.DependentTyping as DT
import Core.IndexUnification as IU

------------------------------------------------------------------------
-- 1. Bridging `Core.Signature.Family` to `Core.IndexUnification`
------------------------------------------------------------------------

ctor-to-index-spec : List Term → Ctor → IU.CtorIndexSpec
ctor-to-index-spec ps c =
  IU.ctor-index-spec
    (ctor-name c)
    (map (F.specializeParameters (length (ctor-args c)) ps) (ctor-indices c))

family-index-specs : List Term → List Ctor → List IU.CtorIndexSpec
family-index-specs ps = map (ctor-to-index-spec ps)

branch-names : List Branch → List Name
branch-names = map proj₁

-- Membership lift through `map`.
map-∈ : ∀ {A B : Set} (f : A → B) {x : A} {xs : List A} → x ∈ xs → f x ∈ map f xs
map-∈ f (here refl) = here refl
map-∈ f (there p)   = there (map-∈ f p)

-- Connecting `IU.mem-name` on `branch-names brs` to `Core.Reduction.findBranch`.
mem-branch-to-findBranch :
    ∀ cname brs
  → IU.mem-name cname (branch-names brs) ≡ true
  → Σ Branch (λ br → findBranch cname brs ≡ just br)
mem-branch-to-findBranch _ [] ()
mem-branch-to-findBranch cname ((c , ar , b) ∷ brs) ok with cname ≟ c
... | yes refl = (cname , ar , b) , refl
... | no  _    = mem-branch-to-findBranch cname brs ok

------------------------------------------------------------------------
-- 2. Indexed GADT Case Admission Record
------------------------------------------------------------------------

module IndexedCase (ind : IndEnv) (sig : Signature) (conv : Conversion) where
  open DT.Typing ind sig conv

  record IndexedCaseAdmitted
      {n : ℕ} (Γ : Ctx n) (family : Family) (ps scrut-idxs : List Term)
      (motive : Term) (brs : List Branch) (ctors : List Ctor) (fuel : ℕ) : Set where
    constructor indexed-case-admitted
    field
      branches-typed : Branches Γ family ps motive brs
      coverage-ok    : IU.check-indexed-coverage fuel (branch-names brs) scrut-idxs
                         (family-index-specs ps ctors) ≡ true

  open IndexedCaseAdmitted public

  -- Theorem 1: Any declared constructor `c ∈ ctors` omitted from `brs`
  -- has unsatisfiable expanded result indices against `scrut-idxs`.
  indexed-case-omitted-unreachable :
      ∀ {n} {Γ : Ctx n} {family ps scrut-idxs motive brs ctors fuel}
    → IndexedCaseAdmitted Γ family ps scrut-idxs motive brs ctors fuel
    → ∀ c → c ∈ ctors
    → IU.mem-name (ctor-name c) (branch-names brs) ≡ false
    → ∀ (θ : Sub)
    → ¬ IU.AllExpandEq θ (IU.result-idxs (ctor-to-index-spec ps c)) scrut-idxs
  indexed-case-omitted-unreachable {ps = ps} {scrut-idxs = scrut-idxs} {brs = brs} {ctors = ctors} {fuel = fuel}
    admitted c c∈ not-in θ =
    IU.omitted-branch-unreachable fuel (branch-names brs) scrut-idxs
      (family-index-specs ps ctors) (ctor-to-index-spec ps c)
      (coverage-ok admitted) (map-∈ (ctor-to-index-spec ps) c∈) not-in θ

  -- Theorem 2 (GADT Canonical-Form Dispatch Progress):
  -- For ANY declared constructor `c ∈ ctors` whose expanded specialized
  -- result indices match `scrut-idxs` under some substitution `θ`,
  -- `findBranch (ctor-name c) brs` MUST succeed!
  indexed-case-dispatch-progress :
      ∀ {n} {Γ : Ctx n} {family ps scrut-idxs motive brs ctors fuel}
    → IndexedCaseAdmitted Γ family ps scrut-idxs motive brs ctors fuel
    → ∀ c → c ∈ ctors
    → ∀ (θ : Sub)
    → IU.AllExpandEq θ (IU.result-idxs (ctor-to-index-spec ps c)) scrut-idxs
    → Σ Branch (λ br → findBranch (ctor-name c) brs ≡ just br)
  indexed-case-dispatch-progress {brs = brs} admitted c c∈ θ matches
    with IU.mem-name (ctor-name c) (branch-names brs) in mem-eq
  ... | true  = mem-branch-to-findBranch (ctor-name c) brs mem-eq
  ... | false = ⊥-elim (indexed-case-omitted-unreachable admitted c c∈ mem-eq θ matches)

  -- Negative theorem: an omitted constructor whose index unification
  -- verdict is `uv-undecided` CANNOT be accepted by `ctor-covered`.
  indexed-case-undecided-refused :
      ∀ fuel brs scrut-idxs ps c
    → IU.mem-name (ctor-name c) (branch-names brs) ≡ false
    → IU.unify-pairs fuel (IU.result-idxs (ctor-to-index-spec ps c)) scrut-idxs ≡ IU.uv-undecided
    → IU.ctor-covered fuel (branch-names brs) scrut-idxs (ctor-to-index-spec ps c) ≡ false
  indexed-case-undecided-refused fuel brs scrut-idxs ps c =
    IU.undecided-cannot-be-omitted fuel (branch-names brs) scrut-idxs (ctor-to-index-spec ps c)
