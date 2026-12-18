------------------------------------------------------------------------
-- M7b: Opaque family elimination guards, directed subtyping, and effect
-- continuation constraints.
--
-- Mirrors `lib/cure/core/kernel.ex:332-336` (`Inductive.opaque_family?`
-- ex-falso firewall), `kernel.ex:650` (directed `subtype?/3`), and
-- `proof/PLAN.md` §12 (M7b):
--
--   1. Opaque family metadata (`FamilyMeta`) and elimination firewall:
--        * `Eliminable fam` requires `is-opaque fam ≡ false`.
--        * `EmptyExFalsoAllowed fam` requires `is-opaque fam ≡ false`
--          AND `ctor-count fam ≡ 0`.
--        * `opaque-no-ex-falso` proves NO opaque family (including
--          constructor-less `Any` or postulated types) can ever inherit
--          empty-inductive ex-falso elimination.
--        * `opaque-case-rejected` proves the executable guard refuses
--          every opaque family.
--   2. Directed subtyping (`_≤ₜ_`) kept strictly separate from
--      definitional equality:
--        * reflexive (`sub-refl`) and transitive (`sub-trans`),
--        * top type `Any` (`sub-any`),
--        * universe cumulativity (`sub-univ`, via `Core.Universe._≤ˡ_`),
--        * contravariant/covariant `Π` (`sub-pi`),
--        * covariant `List` (`sub-list`),
--        * `any-not-sub-int` and `subtyping-not-symmetric` prove
--          directedness (asymmetry) and prevent collapsing subtyping into
--          symmetric conversion.
--   3. Effect continuation grade & non-dependence guard
--      (`EffectContValid`), ensuring `tm-effect_bind` continuations carry
--      a runtime-present grade (`Grade.present? g ≡ true`) and a
--      non-dependent result type (binder 0 does not occur free in the
--      codomain), with `erased-effect-cont-rejected` and
--      `dependent-effect-cont-rejected` as formal negative theorems.
------------------------------------------------------------------------
module Core.SubtypingAndOpaque where

open import Data.Bool using (Bool; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (yes; no; ¬_)

open import Core.Grade using (Grade; erased; linear; affine; unrestricted; present?)
open import Core.Universe using (Level; _≤ˡ_; l≤-refl; ≤ˡ-trans)
open import Core.Syntax
  using (Name; Term; Branch;
         tm-type; tm-var; tm-pi; tm-lam; tm-let; tm-app;
         tm-data; tm-ctor; tm-case; tm-global;
         tm-int_type; tm-int_lit; tm-nat_lit; tm-bounded_lit;
         tm-float_type; tm-float_lit; tm-binary_type;
         tm-atom_type; tm-atom_lit;
         tm-effect_type; tm-effect_pure; tm-effect_bind;
         tm-hole; tm-absurd)

------------------------------------------------------------------------
-- 1. Opaque family metadata & ex-falso elimination firewall
------------------------------------------------------------------------

record FamilyMeta : Set where
  constructor family-meta
  field
    fam-name   : Name
    is-opaque  : Bool
    ctor-count : ℕ

open FamilyMeta public

-- A `case` eliminator may inspect a family ONLY if it is non-opaque.
Eliminable : FamilyMeta → Set
Eliminable fam = is-opaque fam ≡ false

-- Empty-inductive ex-falso (`case` with 0 branches) is valid ONLY on a
-- non-opaque family with 0 declared constructors (e.g. `Empty`).
EmptyExFalsoAllowed : FamilyMeta → Set
EmptyExFalsoAllowed fam = (is-opaque fam ≡ false) × (ctor-count fam ≡ 0)

check-case-eliminable : FamilyMeta → Bool
check-case-eliminable fam = not (is-opaque fam)

-- Theorem: an opaque family can NEVER satisfy `EmptyExFalsoAllowed`,
-- even when it has 0 constructors (e.g. `Any` or an abstract postulate).
opaque-no-ex-falso : ∀ fam → is-opaque fam ≡ true → ¬ EmptyExFalsoAllowed fam
opaque-no-ex-falso fam op (not-op , _) = true≢false (trans (sym op) not-op)
  where
    true≢false : true ≡ false → ⊥
    true≢false ()

-- Executable guard theorem: `check-case-eliminable` ALWAYS returns
-- `false` on any opaque family.
opaque-case-rejected : ∀ fam → is-opaque fam ≡ true → check-case-eliminable fam ≡ false
opaque-case-rejected fam op rewrite op = refl

------------------------------------------------------------------------
-- 2. Directed subtyping (`_≤ₜ_`) separate from symmetric conversion
------------------------------------------------------------------------

any-ty : Term
any-ty = tm-data "Any" [] []

list-ty : Term → Term
list-ty A = tm-data "List" (A ∷ []) []

-- Structural directed subtyping (kept strictly separate from `Conversion`).
data _≤ₜ_ : Term → Term → Set where
  sub-refl : ∀ {T} → T ≤ₜ T
  sub-any  : ∀ {T} → T ≤ₜ any-ty
  sub-univ : ∀ {l₁ l₂} → l₁ ≤ˡ l₂ → tm-type l₁ ≤ₜ tm-type l₂
  sub-pi   : ∀ {g d₁ d₂ c₁ c₂}
    → d₂ ≤ₜ d₁
    → c₁ ≤ₜ c₂
    → tm-pi g d₁ c₁ ≤ₜ tm-pi g d₂ c₂
  sub-list : ∀ {A B}
    → A ≤ₜ B
    → list-ty A ≤ₜ list-ty B

-- Transitivity of directed subtyping (proved structurally without a
-- primitive `sub-trans` constructor, preserving inversion!).
sub-trans : ∀ {A B C} → A ≤ₜ B → B ≤ₜ C → A ≤ₜ C
sub-trans sub-refl       q             = q
sub-trans p              sub-refl      = p
sub-trans _              sub-any       = sub-any
sub-trans (sub-univ p)   (sub-univ q)  = sub-univ (≤ˡ-trans p q)
sub-trans (sub-pi p₁ p₂) (sub-pi q₁ q₂) = sub-pi (sub-trans q₁ p₁) (sub-trans p₂ q₂)
sub-trans (sub-list p)   (sub-list q)  = sub-list (sub-trans p q)

-- `Any` is NOT a subtype of `Int` (proving asymmetry / directedness!).
any-not-sub-int : ¬ (any-ty ≤ₜ tm-int_type)
any-not-sub-int ()

-- Directedness theorem: subtyping is strictly asymmetric.
subtyping-not-symmetric : (tm-int_type ≤ₜ any-ty) × ¬ (any-ty ≤ₜ tm-int_type)
subtyping-not-symmetric = sub-any , any-not-sub-int

-- Grade mismatch is NOT bridged by subtyping.
pi-grade-mismatch : ∀ {d c} → ¬ (tm-pi erased d c ≤ₜ tm-pi unrestricted d c)
pi-grade-mismatch ()

------------------------------------------------------------------------
-- 3. Effect continuation grade & non-dependence guard
------------------------------------------------------------------------

-- Syntactic check: does de Bruijn index `k` occur free in `t`?
mutual
  free-in : ℕ → Term → Bool
  free-in _ (tm-type _)          = false
  free-in k (tm-var j)           with j ≟ℕ k
  ... | yes _ = true
  ... | no  _ = false
  free-in k (tm-pi _ d c)        = Data.Bool._∨_ (free-in k d) (free-in (suc k) c)
  free-in k (tm-lam _ d b)       = Data.Bool._∨_ (free-in k d) (free-in (suc k) b)
  free-in k (tm-let _ ty v b)    =
    Data.Bool._∨_ (free-in k ty) (Data.Bool._∨_ (free-in k v) (free-in (suc k) b))
  free-in k (tm-app f a)         = Data.Bool._∨_ (free-in k f) (free-in k a)
  free-in k (tm-data _ ps is)    = Data.Bool._∨_ (free-in-list k ps) (free-in-list k is)
  free-in k (tm-ctor _ args)     = free-in-list k args
  free-in k (tm-case s m brs)    =
    Data.Bool._∨_ (free-in k s) (Data.Bool._∨_ (free-in k m) (free-in-branches k brs))
  free-in _ (tm-global _)        = false
  free-in _ tm-int_type          = false
  free-in _ (tm-int_lit _)       = false
  free-in _ (tm-nat_lit _)       = false
  free-in _ (tm-bounded_lit _)   = false
  free-in _ tm-float_type        = false
  free-in _ tm-float_lit         = false
  free-in _ tm-binary_type       = false
  free-in _ tm-atom_type         = false
  free-in _ (tm-atom_lit _)      = false
  free-in k (tm-effect_type t)   = free-in k t
  free-in k (tm-effect_pure t)   = free-in k t
  free-in k (tm-effect_bind e c) = Data.Bool._∨_ (free-in k e) (free-in k c)
  free-in _ (tm-hole _)          = false
  free-in _ tm-absurd            = false

  free-in-list : ℕ → List Term → Bool
  free-in-list _ []       = false
  free-in-list k (t ∷ ts) = Data.Bool._∨_ (free-in k t) (free-in-list k ts)

  free-in-branches : ℕ → List Branch → Bool
  free-in-branches _ []                = false
  free-in-branches k ((_ , ar , b) ∷ bs) =
    Data.Bool._∨_ (free-in (k + ar) b) (free-in-branches k bs)

-- An effect continuation `k : (g x : A) → Effect B` is valid only when:
--   1. its binder grade `g` is runtime-present (`present? g ≡ true`), AND
--   2. the result type `B` does NOT depend on `x` (`free-in 0 B ≡ false`).
record EffectContValid (g : Grade) (dom cod : Term) : Set where
  constructor effect-cont-valid
  field
    grade-present : present? g ≡ true
    non-dependent : free-in 0 cod ≡ false

-- Negative theorem 1: an erased continuation binder is ALWAYS rejected.
erased-effect-cont-rejected : ∀ dom cod → ¬ EffectContValid erased dom cod
erased-effect-cont-rejected _ _ (effect-cont-valid () _)

-- Negative theorem 2: a continuation whose result type mentions the
-- bound value (`tm-var 0`) is ALWAYS rejected.
dependent-effect-cont-rejected : ∀ g dom → ¬ EffectContValid g dom (tm-var 0)
dependent-effect-cont-rejected _ _ (effect-cont-valid _ ())
