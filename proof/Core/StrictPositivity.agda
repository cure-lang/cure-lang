------------------------------------------------------------------------
-- M11 (Positivity): Semantic strict positivity and executable checker
-- soundness for inductive families.
--
-- Mirrors `lib/cure/core/inductive.ex` (`positive?/2`,
-- `strictly_positive?/4`, `opaque_or_ctorless?/2`, `occurs_deep?/4`,
-- and `instantiate_fields/3`):
--
--   1. `StrictlyPositive env seen fname ty` is the inductive semantic
--      judgment classifying when `fname` occurs only strictly positively
--      in `ty`, including:
--        * arrow domains guarded by `NotOccursDeep` (the
--          through-constructor rule),
--        * beta-redex normalization `((λ _ → B) a)`,
--        * self-occurrence guard (forbidding `fname` inside its own
--          parameter/index arguments),
--        * mutual family expansion with cycle tracking (`seen`),
--        * nested positivity via instantiated constructor fields
--          (`Rose` via `List Rose`), while rejecting opaque or
--          constructorless carriers and arity mismatches, and
--        * conservative fallback for all other heads (`not occurs-in`).
--   2. `check-strictly-positive` is the fuel-bounded fail-closed
--      executable checker matching `Inductive.strictly_positive?/4`.
--   3. `check-sp-sound` proves that every `true` verdict of the
--      executable checker yields a `StrictlyPositive` derivation.
--   4. `opaque-nested-rejected` proves that opaque or constructorless
--      carriers are always conservatively rejected when `fname` flows
--      into their arguments.
--   5. `pi-domain-self-impossible` proves that a direct negative
--      occurrence (`fname → cod`) can never be certified strictly
--      positive.
--   6. `sp-map` proves covariant functoriality `(A → B) → ⟦ ty ⟧ A → ⟦ ty ⟧ B`
--      for the simple positive fragment (without any postulates).
------------------------------------------------------------------------
module Core.StrictPositivity where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Properties using (_≟_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Core.Grade using (Grade)
open import Core.Syntax
  using (Name; Term; Branch; shift; substTopT;
         tm-type; tm-var; tm-pi; tm-lam; tm-let; tm-app;
         tm-data; tm-ctor; tm-case; tm-global;
         tm-int_type; tm-int_lit; tm-nat_lit; tm-bounded_lit;
         tm-float_type; tm-float_lit; tm-binary_type;
         tm-atom_type; tm-atom_lit;
         tm-effect_type; tm-effect_pure; tm-effect_bind;
         tm-hole; tm-absurd)

------------------------------------------------------------------------
-- Boolean helpers
------------------------------------------------------------------------

true≢false : true ≡ false → ⊥
true≢false ()

false≢true : false ≡ true → ⊥
false≢true ()

∧-true : ∀ {a b : Bool} → (a ∧ b) ≡ true → a ≡ true × b ≡ true
∧-true {true} {true} refl = refl , refl
∧-true {true} {false} ()
∧-true {false} {_} ()

∨-false : ∀ {a b : Bool} → (a ∨ b) ≡ false → a ≡ false × b ≡ false
∨-false {false} {false} refl = refl , refl
∨-false {true} {_} ()
∨-false {false} {true} ()

not-true : ∀ {b : Bool} → not b ≡ true → b ≡ false
not-true {false} refl = refl
not-true {true} ()

------------------------------------------------------------------------
-- Inductive family registry for positivity checking
------------------------------------------------------------------------

record FamilySpec : Set where
  constructor family-spec
  field
    family-name : Name
    param-count : ℕ
    index-count : ℕ
    is-opaque   : Bool
    ctors       : List (List Term)

open FamilySpec public

PosEnv : Set
PosEnv = List FamilySpec

lookup-family : PosEnv → Name → Maybe FamilySpec
lookup-family [] _ = nothing
lookup-family (fam ∷ rest) n with family-name fam ≟ n
... | yes _ = just fam
... | no _  = lookup-family rest n

ctors-of : PosEnv → Name → List (List Term)
ctors-of env n with lookup-family env n
... | nothing  = []
... | just fam = ctors fam

non-empty : ∀ {A : Set} → List A → Bool
non-empty []      = false
non-empty (_ ∷ _) = true

opaque-or-ctorless : PosEnv → Name → Bool
opaque-or-ctorless env n with lookup-family env n
... | nothing  = true
... | just fam = is-opaque fam ∨ not (non-empty (ctors fam))

mem-name : Name → List Name → Bool
mem-name _ [] = false
mem-name n (x ∷ xs) with n ≟ x
... | yes _ = true
... | no _  = mem-name n xs

------------------------------------------------------------------------
-- Syntactic occurrence and data-head extraction
------------------------------------------------------------------------

mutual
  occurs-in : Name → Term → Bool
  occurs-in _ (tm-type _)          = false
  occurs-in _ (tm-var _)           = false
  occurs-in f (tm-pi _ d c)        = occurs-in f d ∨ occurs-in f c
  occurs-in f (tm-lam _ d b)       = occurs-in f d ∨ occurs-in f b
  occurs-in f (tm-let _ ty v b)    = occurs-in f ty ∨ occurs-in f v ∨ occurs-in f b
  occurs-in f (tm-app fn a)        = occurs-in f fn ∨ occurs-in f a
  occurs-in f (tm-data n ps is)    with n ≟ f
  ... | yes _ = true
  ... | no _  = occurs-list f ps ∨ occurs-list f is
  occurs-in f (tm-ctor _ args)     = occurs-list f args
  occurs-in f (tm-case s m brs)    = occurs-in f s ∨ occurs-in f m ∨ occurs-branches f brs
  occurs-in _ (tm-global _)        = false
  occurs-in _ tm-int_type          = false
  occurs-in _ (tm-int_lit _)       = false
  occurs-in _ (tm-nat_lit _)       = false
  occurs-in _ (tm-bounded_lit _)   = false
  occurs-in _ tm-float_type        = false
  occurs-in _ tm-float_lit         = false
  occurs-in _ tm-binary_type       = false
  occurs-in _ tm-atom_type         = false
  occurs-in _ (tm-atom_lit _)      = false
  occurs-in f (tm-effect_type t)   = occurs-in f t
  occurs-in f (tm-effect_pure t)   = occurs-in f t
  occurs-in f (tm-effect_bind e k) = occurs-in f e ∨ occurs-in f k
  occurs-in _ (tm-hole _)          = false
  occurs-in _ tm-absurd            = false

  occurs-list : Name → List Term → Bool
  occurs-list _ []       = false
  occurs-list f (t ∷ ts) = occurs-in f t ∨ occurs-list f ts

  occurs-branches : Name → List Branch → Bool
  occurs-branches _ []               = false
  occurs-branches f ((_ , _ , b) ∷ bs) = occurs-in f b ∨ occurs-branches f bs

occurs-self-data : ∀ (f : Name) (ps is : List Term) → occurs-in f (tm-data f ps is) ≡ true
occurs-self-data f ps is with f ≟ f
... | yes _  = refl
... | no neq = ⊥-elim (neq refl)

mutual
  data-heads : Term → List Name
  data-heads (tm-type _)          = []
  data-heads (tm-var _)           = []
  data-heads (tm-pi _ d c)        = data-heads d ++ data-heads c
  data-heads (tm-lam _ d b)       = data-heads d ++ data-heads b
  data-heads (tm-let _ ty v b)    = data-heads ty ++ data-heads v ++ data-heads b
  data-heads (tm-app fn a)        = data-heads fn ++ data-heads a
  data-heads (tm-data n ps is)    = n ∷ (data-heads-list ps ++ data-heads-list is)
  data-heads (tm-ctor _ args)     = data-heads-list args
  data-heads (tm-case s m brs)    = data-heads s ++ data-heads m ++ data-heads-branches brs
  data-heads (tm-global _)        = []
  data-heads tm-int_type          = []
  data-heads (tm-int_lit _)       = []
  data-heads (tm-nat_lit _)       = []
  data-heads (tm-bounded_lit _)   = []
  data-heads tm-float_type        = []
  data-heads tm-float_lit         = []
  data-heads tm-binary_type       = []
  data-heads tm-atom_type         = []
  data-heads (tm-atom_lit _)      = []
  data-heads (tm-effect_type t)   = data-heads t
  data-heads (tm-effect_pure t)   = data-heads t
  data-heads (tm-effect_bind e k) = data-heads e ++ data-heads k
  data-heads (tm-hole _)          = []
  data-heads tm-absurd            = []

  data-heads-list : List Term → List Name
  data-heads-list []       = []
  data-heads-list (t ∷ ts) = data-heads t ++ data-heads-list ts

  data-heads-branches : List Branch → List Name
  data-heads-branches []               = []
  data-heads-branches ((_ , _ , b) ∷ bs) = data-heads b ++ data-heads-branches bs

------------------------------------------------------------------------
-- Targeted substitution and constructor field instantiation
--
-- Mirrors `Cure.Core.Term.subst/3` + `Inductive.instantiate_fields/3`:
-- replaces index `j` with `val` without renumbering untouched binders,
-- shifting `val` under binders.
------------------------------------------------------------------------

mutual
  targeted-subst : ℕ → Term → Term → Term
  targeted-subst _ _ (tm-type l)          = tm-type l
  targeted-subst j v (tm-var k)           with k ≟ℕ j
  ... | yes _ = v
  ... | no _  = tm-var k
  targeted-subst j v (tm-pi g d c)        = tm-pi g (targeted-subst j v d)
                                              (targeted-subst (suc j) (shift 1 0 v) c)
  targeted-subst j v (tm-lam g d b)       = tm-lam g (targeted-subst j v d)
                                              (targeted-subst (suc j) (shift 1 0 v) b)
  targeted-subst j v (tm-let g ty val b)  = tm-let g (targeted-subst j v ty)
                                              (targeted-subst j v val)
                                              (targeted-subst (suc j) (shift 1 0 v) b)
  targeted-subst j v (tm-app f a)         = tm-app (targeted-subst j v f) (targeted-subst j v a)
  targeted-subst j v (tm-data n ps is)    = tm-data n (targeted-subst-list j v ps)
                                              (targeted-subst-list j v is)
  targeted-subst j v (tm-ctor n args)     = tm-ctor n (targeted-subst-list j v args)
  targeted-subst j v (tm-case s m brs)    = tm-case (targeted-subst j v s)
                                              (targeted-subst j v m)
                                              (targeted-subst-branches j v brs)
  targeted-subst _ _ (tm-global n)        = tm-global n
  targeted-subst _ _ tm-int_type          = tm-int_type
  targeted-subst _ _ (tm-int_lit k)       = tm-int_lit k
  targeted-subst _ _ (tm-nat_lit k)       = tm-nat_lit k
  targeted-subst _ _ (tm-bounded_lit k)   = tm-bounded_lit k
  targeted-subst _ _ tm-float_type        = tm-float_type
  targeted-subst _ _ tm-float_lit         = tm-float_lit
  targeted-subst _ _ tm-binary_type       = tm-binary_type
  targeted-subst _ _ tm-atom_type         = tm-atom_type
  targeted-subst _ _ (tm-atom_lit n)      = tm-atom_lit n
  targeted-subst j v (tm-effect_type t)   = tm-effect_type (targeted-subst j v t)
  targeted-subst j v (tm-effect_pure t)   = tm-effect_pure (targeted-subst j v t)
  targeted-subst j v (tm-effect_bind e k) = tm-effect_bind (targeted-subst j v e)
                                              (targeted-subst j v k)
  targeted-subst _ _ (tm-hole n)          = tm-hole n
  targeted-subst _ _ tm-absurd            = tm-absurd

  targeted-subst-list : ℕ → Term → List Term → List Term
  targeted-subst-list _ _ []       = []
  targeted-subst-list j v (t ∷ ts) = targeted-subst j v t ∷ targeted-subst-list j v ts

  targeted-subst-branches : ℕ → Term → List Branch → List Branch
  targeted-subst-branches _ _ []                = []
  targeted-subst-branches j v ((c , ar , b) ∷ bs) =
    (c , ar , targeted-subst (j + ar) (shift ar 0 v) b) ∷ targeted-subst-branches j v bs

-- Substitute `args` (outermost first) into field `i` of a constructor
-- under `nt` outer parameter/index binders.
subst-args-at : ℕ → ℕ → List Term → Term → Term
subst-args-at _ _ [] ty = ty
subst-args-at i remaining (a ∷ as) ty =
  let j   = i + (remaining ∸ 1)
      ty′ = targeted-subst j (shift i 0 a) ty
  in subst-args-at i (remaining ∸ 1) as ty′

instantiate-fields-from : ℕ → ℕ → List Term → List Term → List Term
instantiate-fields-from _ _ _ [] = []
instantiate-fields-from i nt args (ty ∷ rest) =
  subst-args-at i nt args ty ∷ instantiate-fields-from (suc i) nt args rest

instantiate-fields : ℕ → List Term → List Term → List Term
instantiate-fields = instantiate-fields-from 0

------------------------------------------------------------------------
-- Semantic judgments: `NotOccursDeep` and `StrictlyPositive`
------------------------------------------------------------------------

-- Classification of terms handled by the conservative fallback clause
-- (`not occurs-in`). Excludes `tm-pi`, beta-redex `tm-app (tm-lam ...)`,
-- and `tm-data`.
IsOtherTerm : Term → Set
IsOtherTerm (tm-pi _ _ _)            = ⊥
IsOtherTerm (tm-app (tm-lam _ _ _) _) = ⊥
IsOtherTerm (tm-data _ _ _)          = ⊥
IsOtherTerm _                        = ⊤

mutual
  -- `fname` does not occur in `ty`, neither directly nor hidden behind
  -- the constructor fields of any family referenced by `ty`.
  data NotOccursDeep (env : PosEnv) (seen : List Name) (fname : Name) (ty : Term) : Set where
    nod-intro :
        occurs-in fname ty ≡ false
      → AllHeadsClean env seen fname (data-heads ty)
      → NotOccursDeep env seen fname ty

  data AllHeadsClean (env : PosEnv) (seen : List Name) (fname : Name) : List Name → Set where
    ahc-nil : AllHeadsClean env seen fname []
    ahc-skip-self : ∀ {h hs}
      → h ≡ fname
      → AllHeadsClean env seen fname hs
      → AllHeadsClean env seen fname (h ∷ hs)
    ahc-skip-seen : ∀ {h hs}
      → mem-name h seen ≡ true
      → AllHeadsClean env seen fname hs
      → AllHeadsClean env seen fname (h ∷ hs)
    ahc-expand : ∀ {h hs}
      → h ≢ fname
      → mem-name h seen ≡ false
      → AllCtorsNOD env (h ∷ seen) fname (ctors-of env h)
      → AllHeadsClean env seen fname hs
      → AllHeadsClean env seen fname (h ∷ hs)

  data AllCtorsNOD (env : PosEnv) (seen : List Name) (fname : Name) : List (List Term) → Set where
    acn-nil  : AllCtorsNOD env seen fname []
    acn-cons : ∀ {fs cs}
      → AllFieldsNOD env seen fname fs
      → AllCtorsNOD env seen fname cs
      → AllCtorsNOD env seen fname (fs ∷ cs)

  data AllFieldsNOD (env : PosEnv) (seen : List Name) (fname : Name) : List Term → Set where
    afn-nil  : AllFieldsNOD env seen fname []
    afn-cons : ∀ {t ts}
      → NotOccursDeep env seen fname t
      → AllFieldsNOD env seen fname ts
      → AllFieldsNOD env seen fname (t ∷ ts)

mutual
  -- Semantic strict positivity judgment for a field type `ty` in `fname`.
  data StrictlyPositive (env : PosEnv) (seen : List Name) (fname : Name) : Term → Set where
    sp-pi : ∀ {g dom cod}
      → NotOccursDeep env seen fname dom
      → StrictlyPositive env seen fname cod
      → StrictlyPositive env seen fname (tm-pi g dom cod)

    sp-beta : ∀ {g dom body arg}
      → StrictlyPositive env seen fname (substTopT arg body)
      → StrictlyPositive env seen fname (tm-app (tm-lam g dom body) arg)

    sp-self : ∀ {ps is}
      → occurs-list fname (ps ++ is) ≡ false
      → StrictlyPositive env seen fname (tm-data fname ps is)

    sp-data-seen : ∀ {other ps is}
      → other ≢ fname
      → mem-name other seen ≡ true
      → StrictlyPositive env seen fname (tm-data other ps is)

    sp-data-mutual : ∀ {other ps is}
      → other ≢ fname
      → mem-name other seen ≡ false
      → occurs-list fname (ps ++ is) ≡ false
      → AllCtorsSP env (other ∷ seen) fname (ctors-of env other)
      → StrictlyPositive env seen fname (tm-data other ps is)

    sp-data-nested : ∀ {other ps is fam}
      → other ≢ fname
      → mem-name other seen ≡ false
      → occurs-list fname (ps ++ is) ≡ true
      → lookup-family env other ≡ just fam
      → is-opaque fam ≡ false
      → non-empty (ctors fam) ≡ true
      → param-count fam + index-count fam ≡ length (ps ++ is)
      → AllCtorsSP env (other ∷ seen) fname
          (map (instantiate-fields (param-count fam + index-count fam) (ps ++ is)) (ctors fam))
      → StrictlyPositive env seen fname (tm-data other ps is)

    sp-other : ∀ {t}
      → IsOtherTerm t
      → occurs-in fname t ≡ false
      → StrictlyPositive env seen fname t

  data AllCtorsSP (env : PosEnv) (seen : List Name) (fname : Name) : List (List Term) → Set where
    acs-nil  : AllCtorsSP env seen fname []
    acs-cons : ∀ {fs cs}
      → AllFieldsSP env seen fname fs
      → AllCtorsSP env seen fname cs
      → AllCtorsSP env seen fname (fs ∷ cs)

  data AllFieldsSP (env : PosEnv) (seen : List Name) (fname : Name) : List Term → Set where
    afs-nil  : AllFieldsSP env seen fname []
    afs-cons : ∀ {t ts}
      → StrictlyPositive env seen fname t
      → AllFieldsSP env seen fname ts
      → AllFieldsSP env seen fname (t ∷ ts)

FamilyPositive : PosEnv → Name → Set
FamilyPositive env fname = AllCtorsSP env [] fname (ctors-of env fname)

------------------------------------------------------------------------
-- Direct negative occurrence impossibility
------------------------------------------------------------------------

-- A direct negative occurrence `fname → cod` can NEVER be certified
-- strictly positive (regardless of `env`, `seen`, `g`, `ps`, `is`, `cod`).
pi-domain-self-impossible :
    ∀ {env seen fname g ps is cod}
  → ¬ StrictlyPositive env seen fname (tm-pi g (tm-data fname ps is) cod)
pi-domain-self-impossible {fname = fname} {ps = ps} {is = is} (sp-pi (nod-intro no-occ _) _) =
  true≢false (trans (sym (occurs-self-data fname ps is)) no-occ)

------------------------------------------------------------------------
-- Executable fail-closed checkers (mirroring `Inductive`)
------------------------------------------------------------------------

-- Fail-closed deep non-occurrence check: returns `true` only when
-- `fname` is verified NOT to occur deeply in `ty`. Running out of fuel
-- returns `false` (conservative).
mutual
  check-not-occurs-deep : ℕ → PosEnv → List Name → Name → Term → Bool
  check-not-occurs-deep zero _ _ _ _ = false
  check-not-occurs-deep (suc fuel) env seen fname ty =
    not (occurs-in fname ty) ∧ check-heads-clean fuel env seen fname (data-heads ty)

  check-heads-clean : ℕ → PosEnv → List Name → Name → List Name → Bool
  check-heads-clean _ _ _ _ [] = true
  check-heads-clean fuel env seen fname (h ∷ hs) with h ≟ fname
  ... | yes _ = check-heads-clean fuel env seen fname hs
  ... | no _ with mem-name h seen
  ... | true  = check-heads-clean fuel env seen fname hs
  ... | false =
    check-ctors-nod fuel env (h ∷ seen) fname (ctors-of env h) ∧
    check-heads-clean fuel env seen fname hs

  check-ctors-nod : ℕ → PosEnv → List Name → Name → List (List Term) → Bool
  check-ctors-nod _ _ _ _ [] = true
  check-ctors-nod fuel env seen fname (fs ∷ cs) =
    check-fields-nod fuel env seen fname fs ∧ check-ctors-nod fuel env seen fname cs

  check-fields-nod : ℕ → PosEnv → List Name → Name → List Term → Bool
  check-fields-nod _ _ _ _ [] = true
  check-fields-nod fuel env seen fname (t ∷ ts) =
    check-not-occurs-deep fuel env seen fname t ∧ check-fields-nod fuel env seen fname ts

-- Fail-closed strict positivity checker mirroring `Inductive.strictly_positive?/4`.
mutual
  check-strictly-positive : ℕ → PosEnv → List Name → Name → Term → Bool
  check-strictly-positive zero _ _ _ _ = false
  check-strictly-positive (suc fuel) env seen fname (tm-pi _ dom cod) =
    check-not-occurs-deep (suc fuel) env seen fname dom ∧
    check-strictly-positive fuel env seen fname cod
  check-strictly-positive (suc fuel) env seen fname (tm-app (tm-lam _ _ body) arg) =
    check-strictly-positive fuel env seen fname (substTopT arg body)
  check-strictly-positive (suc fuel) env seen fname (tm-data n ps is) with n ≟ fname
  ... | yes _ = not (occurs-list fname (ps ++ is))
  ... | no _ with mem-name n seen
  ... | true  = true
  ... | false with occurs-list fname (ps ++ is)
  ... | false = check-ctors-sp fuel env (n ∷ seen) fname (ctors-of env n)
  ... | true with lookup-family env n
  ... | nothing = false
  ... | just fam with is-opaque fam | non-empty (ctors fam)
  ... | true  | _     = false
  ... | false | false = false
  ... | false | true with (param-count fam + index-count fam) ≟ℕ length (ps ++ is)
  ... | no _  = false
  ... | yes _ =
    check-ctors-sp fuel env (n ∷ seen) fname
      (map (instantiate-fields (param-count fam + index-count fam) (ps ++ is)) (ctors fam))
  check-strictly-positive (suc _) _ _ fname (tm-type l)          = not (occurs-in fname (tm-type l))
  check-strictly-positive (suc _) _ _ fname (tm-var k)           = not (occurs-in fname (tm-var k))
  check-strictly-positive (suc _) _ _ fname (tm-lam g d b)       = not (occurs-in fname (tm-lam g d b))
  check-strictly-positive (suc _) _ _ fname (tm-let g ty v b)    = not (occurs-in fname (tm-let g ty v b))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-type l) a) =
    not (occurs-in fname (tm-app (tm-type l) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-var k) a) =
    not (occurs-in fname (tm-app (tm-var k) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-pi g d c) a) =
    not (occurs-in fname (tm-app (tm-pi g d c) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-let g ty v b) a) =
    not (occurs-in fname (tm-app (tm-let g ty v b) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-app f₁ a₁) a₂) =
    not (occurs-in fname (tm-app (tm-app f₁ a₁) a₂))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-data n ps is) a) =
    not (occurs-in fname (tm-app (tm-data n ps is) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-ctor n args) a) =
    not (occurs-in fname (tm-app (tm-ctor n args) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-case s m brs) a) =
    not (occurs-in fname (tm-app (tm-case s m brs) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-global n) a) =
    not (occurs-in fname (tm-app (tm-global n) a))
  check-strictly-positive (suc _) _ _ fname (tm-app tm-int_type a) =
    not (occurs-in fname (tm-app tm-int_type a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-int_lit k) a) =
    not (occurs-in fname (tm-app (tm-int_lit k) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-nat_lit k) a) =
    not (occurs-in fname (tm-app (tm-nat_lit k) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-bounded_lit k) a) =
    not (occurs-in fname (tm-app (tm-bounded_lit k) a))
  check-strictly-positive (suc _) _ _ fname (tm-app tm-float_type a) =
    not (occurs-in fname (tm-app tm-float_type a))
  check-strictly-positive (suc _) _ _ fname (tm-app tm-float_lit a) =
    not (occurs-in fname (tm-app tm-float_lit a))
  check-strictly-positive (suc _) _ _ fname (tm-app tm-binary_type a) =
    not (occurs-in fname (tm-app tm-binary_type a))
  check-strictly-positive (suc _) _ _ fname (tm-app tm-atom_type a) =
    not (occurs-in fname (tm-app tm-atom_type a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-atom_lit n) a) =
    not (occurs-in fname (tm-app (tm-atom_lit n) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-effect_type t) a) =
    not (occurs-in fname (tm-app (tm-effect_type t) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-effect_pure t) a) =
    not (occurs-in fname (tm-app (tm-effect_pure t) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-effect_bind e k) a) =
    not (occurs-in fname (tm-app (tm-effect_bind e k) a))
  check-strictly-positive (suc _) _ _ fname (tm-app (tm-hole n) a) =
    not (occurs-in fname (tm-app (tm-hole n) a))
  check-strictly-positive (suc _) _ _ fname (tm-app tm-absurd a) =
    not (occurs-in fname (tm-app tm-absurd a))
  check-strictly-positive (suc _) _ _ fname (tm-ctor n args)     = not (occurs-in fname (tm-ctor n args))
  check-strictly-positive (suc _) _ _ fname (tm-case s m brs)    = not (occurs-in fname (tm-case s m brs))
  check-strictly-positive (suc _) _ _ fname (tm-global n)        = not (occurs-in fname (tm-global n))
  check-strictly-positive (suc _) _ _ fname tm-int_type          = not (occurs-in fname tm-int_type)
  check-strictly-positive (suc _) _ _ fname (tm-int_lit k)       = not (occurs-in fname (tm-int_lit k))
  check-strictly-positive (suc _) _ _ fname (tm-nat_lit k)       = not (occurs-in fname (tm-nat_lit k))
  check-strictly-positive (suc _) _ _ fname (tm-bounded_lit k)   = not (occurs-in fname (tm-bounded_lit k))
  check-strictly-positive (suc _) _ _ fname tm-float_type        = not (occurs-in fname tm-float_type)
  check-strictly-positive (suc _) _ _ fname tm-float_lit         = not (occurs-in fname tm-float_lit)
  check-strictly-positive (suc _) _ _ fname tm-binary_type       = not (occurs-in fname tm-binary_type)
  check-strictly-positive (suc _) _ _ fname tm-atom_type         = not (occurs-in fname tm-atom_type)
  check-strictly-positive (suc _) _ _ fname (tm-atom_lit n)      = not (occurs-in fname (tm-atom_lit n))
  check-strictly-positive (suc _) _ _ fname (tm-effect_type t)   = not (occurs-in fname (tm-effect_type t))
  check-strictly-positive (suc _) _ _ fname (tm-effect_pure t)   = not (occurs-in fname (tm-effect_pure t))
  check-strictly-positive (suc _) _ _ fname (tm-effect_bind e k) = not (occurs-in fname (tm-effect_bind e k))
  check-strictly-positive (suc _) _ _ fname (tm-hole n)          = not (occurs-in fname (tm-hole n))
  check-strictly-positive (suc _) _ _ fname tm-absurd            = not (occurs-in fname tm-absurd)

  check-ctors-sp : ℕ → PosEnv → List Name → Name → List (List Term) → Bool
  check-ctors-sp _ _ _ _ [] = true
  check-ctors-sp fuel env seen fname (fs ∷ cs) =
    check-fields-sp fuel env seen fname fs ∧ check-ctors-sp fuel env seen fname cs

  check-fields-sp : ℕ → PosEnv → List Name → Name → List Term → Bool
  check-fields-sp _ _ _ _ [] = true
  check-fields-sp fuel env seen fname (t ∷ ts) =
    check-strictly-positive fuel env seen fname t ∧ check-fields-sp fuel env seen fname ts

check-family-positive : ℕ → PosEnv → Name → Bool
check-family-positive fuel env fname = check-ctors-sp fuel env [] fname (ctors-of env fname)

------------------------------------------------------------------------
-- Soundness of the executable checkers
------------------------------------------------------------------------

mutual
  check-nod-sound : ∀ fuel env seen fname ty
    → check-not-occurs-deep fuel env seen fname ty ≡ true
    → NotOccursDeep env seen fname ty
  check-nod-sound zero _ _ _ _ ()
  check-nod-sound (suc fuel) env seen fname ty ok with ∧-true ok
  ... | not-occ , heads-ok =
    nod-intro (not-true not-occ) (check-heads-clean-sound fuel env seen fname (data-heads ty) heads-ok)

  check-heads-clean-sound : ∀ fuel env seen fname hs
    → check-heads-clean fuel env seen fname hs ≡ true
    → AllHeadsClean env seen fname hs
  check-heads-clean-sound _ _ _ _ [] _ = ahc-nil
  check-heads-clean-sound fuel env seen fname (h ∷ hs) ok with h ≟ fname
  ... | yes eq  = ahc-skip-self eq (check-heads-clean-sound fuel env seen fname hs ok)
  ... | no neq with mem-name h seen in mem-eq
  ... | true  = ahc-skip-seen mem-eq (check-heads-clean-sound fuel env seen fname hs ok)
  ... | false with ∧-true ok
  ... | ctors-ok , rest-ok =
    ahc-expand neq mem-eq
      (check-ctors-nod-sound fuel env (h ∷ seen) fname (ctors-of env h) ctors-ok)
      (check-heads-clean-sound fuel env seen fname hs rest-ok)

  check-ctors-nod-sound : ∀ fuel env seen fname cs
    → check-ctors-nod fuel env seen fname cs ≡ true
    → AllCtorsNOD env seen fname cs
  check-ctors-nod-sound _ _ _ _ [] _ = acn-nil
  check-ctors-nod-sound fuel env seen fname (fs ∷ cs) ok with ∧-true ok
  ... | fs-ok , cs-ok =
    acn-cons (check-fields-nod-sound fuel env seen fname fs fs-ok)
             (check-ctors-nod-sound fuel env seen fname cs cs-ok)

  check-fields-nod-sound : ∀ fuel env seen fname fs
    → check-fields-nod fuel env seen fname fs ≡ true
    → AllFieldsNOD env seen fname fs
  check-fields-nod-sound _ _ _ _ [] _ = afn-nil
  check-fields-nod-sound fuel env seen fname (t ∷ ts) ok with ∧-true ok
  ... | t-ok , ts-ok =
    afn-cons (check-nod-sound fuel env seen fname t t-ok)
             (check-fields-nod-sound fuel env seen fname ts ts-ok)

mutual
  check-sp-sound : ∀ fuel env seen fname ty
    → check-strictly-positive fuel env seen fname ty ≡ true
    → StrictlyPositive env seen fname ty
  check-sp-sound zero _ _ _ _ ()
  check-sp-sound (suc fuel) env seen fname (tm-pi g dom cod) ok with ∧-true ok
  ... | dom-ok , cod-ok =
    sp-pi (check-nod-sound (suc fuel) env seen fname dom dom-ok)
          (check-sp-sound fuel env seen fname cod cod-ok)
  check-sp-sound (suc fuel) env seen fname (tm-app (tm-lam g dom body) arg) ok =
    sp-beta (check-sp-sound fuel env seen fname (substTopT arg body) ok)
  check-sp-sound (suc fuel) env seen fname (tm-data n ps is) ok with n ≟ fname
  ... | yes refl = sp-self (not-true ok)
  ... | no neq with mem-name n seen in mem-eq
  ... | true = sp-data-seen neq mem-eq
  ... | false with occurs-list fname (ps ++ is) in occ-eq
  ... | false =
    sp-data-mutual neq mem-eq occ-eq
      (check-ctors-sp-sound fuel env (n ∷ seen) fname (ctors-of env n) ok)
  ... | true with lookup-family env n in lk-eq
  ... | nothing = ⊥-elim (false≢true ok)
  ... | just fam with is-opaque fam in op-eq | non-empty (ctors fam) in ne-eq
  ... | true  | _     = ⊥-elim (false≢true ok)
  ... | false | false = ⊥-elim (false≢true ok)
  ... | false | true with (param-count fam + index-count fam) ≟ℕ length (ps ++ is)
  ... | no _     = ⊥-elim (false≢true ok)
  ... | yes arEq =
    sp-data-nested neq mem-eq occ-eq lk-eq op-eq ne-eq arEq
      (check-ctors-sp-sound fuel env (n ∷ seen) fname
        (map (instantiate-fields (param-count fam + index-count fam) (ps ++ is)) (ctors fam)) ok)
  check-sp-sound (suc _) _ _ fname (tm-type l) ok          = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-var k) ok           = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-lam g d b) ok       = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-let g ty v b) ok    = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-type l) a) ok          = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-var k) a) ok           = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-pi g d c) a) ok        = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-let g ty v b) a) ok    = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-app f₁ a₁) a₂) ok       = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-data n ps is) a) ok    = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-ctor n args) a) ok     = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-case s m brs) a) ok    = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-global n) a) ok        = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app tm-int_type a) ok          = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-int_lit k) a) ok       = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-nat_lit k) a) ok       = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-bounded_lit k) a) ok   = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app tm-float_type a) ok        = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app tm-float_lit a) ok         = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app tm-binary_type a) ok       = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app tm-atom_type a) ok         = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-atom_lit n) a) ok      = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-effect_type t) a) ok   = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-effect_pure t) a) ok   = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-effect_bind e k) a) ok = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app (tm-hole n) a) ok          = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-app tm-absurd a) ok            = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-ctor n args) ok     = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-case s m brs) ok    = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-global n) ok        = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname tm-int_type ok          = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-int_lit k) ok       = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-nat_lit k) ok       = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-bounded_lit k) ok   = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname tm-float_type ok        = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname tm-float_lit ok         = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname tm-binary_type ok       = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname tm-atom_type ok         = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-atom_lit n) ok      = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-effect_type t) ok   = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-effect_pure t) ok   = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-effect_bind e k) ok = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname (tm-hole n) ok          = sp-other tt (not-true ok)
  check-sp-sound (suc _) _ _ fname tm-absurd ok            = sp-other tt (not-true ok)

  check-ctors-sp-sound : ∀ fuel env seen fname cs
    → check-ctors-sp fuel env seen fname cs ≡ true
    → AllCtorsSP env seen fname cs
  check-ctors-sp-sound _ _ _ _ [] _ = acs-nil
  check-ctors-sp-sound fuel env seen fname (fs ∷ cs) ok with ∧-true ok
  ... | fs-ok , cs-ok =
    acs-cons (check-fields-sp-sound fuel env seen fname fs fs-ok)
             (check-ctors-sp-sound fuel env seen fname cs cs-ok)

  check-fields-sp-sound : ∀ fuel env seen fname fs
    → check-fields-sp fuel env seen fname fs ≡ true
    → AllFieldsSP env seen fname fs
  check-fields-sp-sound _ _ _ _ [] _ = afs-nil
  check-fields-sp-sound fuel env seen fname (t ∷ ts) ok with ∧-true ok
  ... | t-ok , ts-ok =
    afs-cons (check-sp-sound fuel env seen fname t t-ok)
             (check-fields-sp-sound fuel env seen fname ts ts-ok)

check-family-positive-sound : ∀ fuel env fname
  → check-family-positive fuel env fname ≡ true
  → FamilyPositive env fname
check-family-positive-sound fuel env fname =
  check-ctors-sp-sound fuel env [] fname (ctors-of env fname)

------------------------------------------------------------------------
-- Conservative opaque / constructorless rejection theorem
------------------------------------------------------------------------

-- If `other` is opaque or constructorless, `other ≢ fname`, `other` is
-- not already on the expansion stack, and `fname` occurs in `ps ++ is`,
-- then `check-strictly-positive` ALWAYS returns `false` for every fuel.
opaque-nested-rejected :
    ∀ fuel env seen fname other ps is
  → other ≢ fname
  → mem-name other seen ≡ false
  → occurs-list fname (ps ++ is) ≡ true
  → opaque-or-ctorless env other ≡ true
  → check-strictly-positive fuel env seen fname (tm-data other ps is) ≡ false
opaque-nested-rejected zero _ _ _ _ _ _ _ _ _ _ = refl
opaque-nested-rejected (suc fuel) env seen fname other ps is neq not-seen occ op-or-empty
  with other ≟ fname
... | yes eq = ⊥-elim (neq eq)
... | no _ rewrite not-seen | occ with lookup-family env other
... | nothing = refl
... | just fam with is-opaque fam | non-empty (ctors fam)
... | true  | _     = refl
... | false | false = refl
... | false | true  = ⊥-elim (false≢true op-or-empty)

------------------------------------------------------------------------
-- Semantic functoriality for the simple positive fragment
--
-- Shows *why* strict positivity is semantically sound: every strictly
-- positive field type in the non-dependent arrow/data fragment defines
-- a covariant endofunctor `⟦_⟧` on `Set` with a monotone `sp-map`
-- (requiring zero postulates).
------------------------------------------------------------------------

data SimpleSP (fname : Name) : Term → Set where
  ssp-self  : SimpleSP fname (tm-data fname [] [])
  ssp-const : ∀ {t} → occurs-in fname t ≡ false → SimpleSP fname t
  ssp-arrow : ∀ {g dom cod}
    → occurs-in fname dom ≡ false
    → SimpleSP fname cod
    → SimpleSP fname (tm-pi g dom cod)

-- Interpretation of a `SimpleSP` type with `fname` mapped to `X : Set`
-- and constant/external types mapped to `⊤` (or an arbitrary `Base : Term → Set`).
⟦_⟧ : ∀ {fname} (Base : Term → Set) (X : Set) {t : Term} → SimpleSP fname t → Set
⟦ _    ⟧ X ssp-self                = X
⟦ Base ⟧ _ (ssp-const {t} _)       = Base t
⟦ Base ⟧ X (ssp-arrow {dom = d} _ c) = Base d → ⟦ Base ⟧ X c

-- Covariant functoriality (`fmap`) of strictly positive field types.
sp-map : ∀ {fname Base A B t} (p : SimpleSP fname t)
  → (A → B) → ⟦ Base ⟧ A p → ⟦ Base ⟧ B p
sp-map ssp-self        f x = f x
sp-map (ssp-const _)   _ x = x
sp-map (ssp-arrow _ c) f g = λ d → sp-map c f (g d)
