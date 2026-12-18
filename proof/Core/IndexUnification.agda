------------------------------------------------------------------------
-- M7c: Three-valued indexed branch refinement and GADT coverage.
--
-- Mirrors `lib/cure/core/kernel.ex:1541-1980`:
--
--   1. `UnifyVerdict` separates `uv-solved`, `uv-undecided`, and
--      `uv-impossible`. Fuel exhaustion and non-rigid/open terms
--      (e.g. `tm-app`, `tm-global`, `tm-case`) ALWAYS yield
--      `uv-undecided`, NEVER `uv-impossible`.
--   2. `unify-one` / `unify-pairs` implement rigid constructor-head
--      decomposition, compact `Nat` literal ↔ `Z`/`S` bridging
--      (`kernel.ex:1907-1914`), compact `Bounded` literal ↔
--      `First`/`Next` clash (`kernel.ex:1973-1980`), rigid `Atom`
--      comparison, and undecided-pair dropping (`kernel.ex:1865`).
--   3. `unify-one-impossible-sound` and `unify-pairs-impossible-sound`
--      prove that whenever the unifier returns `uv-impossible`, NO
--      substitution `θ : Sub` can equate the expanded terms
--      (`expand (substS θ r) ≢ expand (substS θ s)`), using
--      `Core.LiteralExpansion.expand`.
--   4. `check-indexed-coverage` / `omitted-branch-unreachable` /
--      `undecided-cannot-be-omitted` prove that an omitted GADT branch
--      is accepted ONLY when its index constraints are provably
--      unsatisfiable — never when they are merely `uv-undecided`.
------------------------------------------------------------------------
module Core.IndexUnification where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String.Properties using (_≟_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Nullary using (yes; no; ¬_)

open import Core.Syntax
  using (Name; Term; Sub; substS; substTermsS;
         tm-var; tm-ctor; tm-nat_lit; tm-bounded_lit; tm-atom_lit)
open import Core.LiteralExpansion using (nat; bounded; expand; expandTerms)

------------------------------------------------------------------------
-- Three-valued unification verdict
------------------------------------------------------------------------

IndexSubst : Set
IndexSubst = List (ℕ × Term)

data UnifyVerdict : Set where
  uv-solved    : IndexSubst → UnifyVerdict
  uv-undecided : UnifyVerdict
  uv-impossible : UnifyVerdict

is-impossible : UnifyVerdict → Bool
is-impossible uv-impossible = true
is-impossible _             = false

private
  false≢true : false ≡ true → ⊥
  false≢true ()

  ∧-true : ∀ {a b : Bool} → (a ∧ b) ≡ true → a ≡ true × b ≡ true
  ∧-true {true}  {true}  refl = refl , refl
  ∧-true {true}  {false} ()
  ∧-true {false} {_}     ()

  ctor-name-inj : ∀ {c₁ c₂ as₁ as₂} → tm-ctor c₁ as₁ ≡ tm-ctor c₂ as₂ → c₁ ≡ c₂
  ctor-name-inj refl = refl

  ctor-args-inj : ∀ {c₁ c₂ as₁ as₂} → tm-ctor c₁ as₁ ≡ tm-ctor c₂ as₂ → as₁ ≡ as₂
  ctor-args-inj refl = refl

  atom-inj : ∀ {a b} → tm-atom_lit a ≡ tm-atom_lit b → a ≡ b
  atom-inj refl = refl

  nat-inj : ∀ {a b} → nat a ≡ nat b → a ≡ b
  nat-inj {zero}  {zero}  _  = refl
  nat-inj {zero}  {suc _} ()
  nat-inj {suc _} {zero}  ()
  nat-inj {suc a} {suc b} eq = cong suc (nat-inj (head-inj (ctor-args-inj eq)))
    where
      head-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
      head-inj refl = refl

------------------------------------------------------------------------
-- First-order index unifier (mirrors `kernel.ex:1841-1980`)
------------------------------------------------------------------------

nat-peel : ℕ → Term
nat-peel zero    = tm-ctor "Z" []
nat-peel (suc n) = tm-ctor "S" (tm-nat_lit n ∷ [])

expand-nat-peel : ∀ n → expand (nat-peel n) ≡ nat n
expand-nat-peel zero    = refl
expand-nat-peel (suc _) = refl

data IndexView : Term → Set where
  iv-var     : ∀ i → IndexView (tm-var i)
  iv-ctor    : ∀ c as → IndexView (tm-ctor c as)
  iv-nat     : ∀ n → IndexView (tm-nat_lit n)
  iv-bounded : ∀ n → IndexView (tm-bounded_lit n)
  iv-atom    : ∀ a → IndexView (tm-atom_lit a)
  iv-other   : ∀ {t} → IndexView t

view-index : (t : Term) → IndexView t
view-index (tm-var i)         = iv-var i
view-index (tm-ctor c as)     = iv-ctor c as
view-index (tm-nat_lit n)     = iv-nat n
view-index (tm-bounded_lit n) = iv-bounded n
view-index (tm-atom_lit a)    = iv-atom a
view-index _                  = iv-other

-- Unify one pair `(r, s)` and a list of pairs `(rs, ss)` with fuel.
-- Fuel exhaustion and open/non-rigid terms ALWAYS yield `uv-undecided`,
-- never `uv-impossible`. Dropping `uv-undecided` in `unify-pairs`
-- mirrors `kernel.ex:1865`.
mutual
  unify-one : ℕ → Term → Term → UnifyVerdict
  unify-one zero _ _ = uv-undecided
  unify-one (suc fuel) r s with view-index r | view-index s
  ... | iv-var i         | _                = uv-solved ((i , s) ∷ [])
  ... | _                | iv-var j         = uv-solved ((j , r) ∷ [])
  ... | iv-ctor c₁ as₁   | iv-ctor c₂ as₂   with c₁ ≟ c₂
  ...   | no  _ = uv-impossible
  ...   | yes _ = unify-pairs fuel as₁ as₂
  unify-one (suc _)    _ _ | iv-nat a | iv-nat b with a ≟ℕ b
  ... | yes _ = uv-solved []
  ... | no  _ = uv-impossible
  unify-one (suc fuel) _ _ | iv-nat n | iv-ctor c as =
    unify-one fuel (nat-peel n) (tm-ctor c as)
  unify-one (suc fuel) _ _ | iv-ctor c as | iv-nat n =
    unify-one fuel (tm-ctor c as) (nat-peel n)
  unify-one (suc _)    _ _ | iv-bounded zero | iv-ctor c _ with c ≟ "Next"
  ... | yes _ = uv-impossible
  ... | no  _ = uv-undecided
  unify-one (suc _)    _ _ | iv-ctor c _ | iv-bounded zero with c ≟ "Next"
  ... | yes _ = uv-impossible
  ... | no  _ = uv-undecided
  unify-one (suc _)    _ _ | iv-bounded (suc _) | iv-ctor c _ with c ≟ "First"
  ... | yes _ = uv-impossible
  ... | no  _ = uv-undecided
  unify-one (suc _)    _ _ | iv-ctor c _ | iv-bounded (suc _) with c ≟ "First"
  ... | yes _ = uv-impossible
  ... | no  _ = uv-undecided
  unify-one (suc _)    _ _ | iv-atom a | iv-atom b with a ≟ b
  ... | yes _ = uv-solved []
  ... | no  _ = uv-impossible
  unify-one (suc _)    _ _ | _ | _ = uv-undecided

  unify-pairs : ℕ → List Term → List Term → UnifyVerdict
  unify-pairs _ [] [] = uv-solved []
  unify-pairs _ [] (_ ∷ _) = uv-impossible
  unify-pairs _ (_ ∷ _) [] = uv-impossible
  unify-pairs fuel (r ∷ rs) (s ∷ ss) with unify-one fuel r s
  ... | uv-impossible = uv-impossible
  ... | uv-solved σ₁ with unify-pairs fuel rs ss
  ... | uv-impossible = uv-impossible
  ... | uv-undecided  = uv-undecided
  ... | uv-solved σ₂  = uv-solved (σ₁ ++ σ₂)
  unify-pairs fuel (r ∷ rs) (s ∷ ss) | uv-undecided with unify-pairs fuel rs ss
  ... | uv-impossible = uv-impossible
  ... | _             = uv-undecided

------------------------------------------------------------------------
-- Semantic Impossibility Soundness (modulo `Core.LiteralExpansion`)
------------------------------------------------------------------------

-- Pairwise expanded-equality of two term lists under a substitution `θ`.
AllExpandEq : Sub → List Term → List Term → Set
AllExpandEq _ [] [] = ⊤
AllExpandEq _ [] (_ ∷ _) = ⊥
AllExpandEq _ (_ ∷ _) [] = ⊥
AllExpandEq θ (r ∷ rs) (s ∷ ss) =
  (expand (substS θ r) ≡ expand (substS θ s)) × AllExpandEq θ rs ss

expandTerms-to-all : ∀ θ rs ss
  → expandTerms (substTermsS θ rs) ≡ expandTerms (substTermsS θ ss)
  → AllExpandEq θ rs ss
expandTerms-to-all _ [] [] _ = tt
expandTerms-to-all _ [] (_ ∷ _) ()
expandTerms-to-all _ (_ ∷ _) [] ()
expandTerms-to-all θ (r ∷ rs) (s ∷ ss) eq =
  head-inj eq , expandTerms-to-all θ rs ss (tail-inj eq)
  where
    head-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
    head-inj refl = refl
    tail-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
    tail-inj refl = refl

private
  subst-nat-peel : ∀ θ n → expand (substS θ (nat-peel n)) ≡ nat n
  subst-nat-peel _ zero    = refl
  subst-nat-peel _ (suc _) = refl

  impossible≢solved : ∀ {σ} → uv-solved σ ≡ uv-impossible → ⊥
  impossible≢solved ()

  impossible≢undecided : uv-undecided ≡ uv-impossible → ⊥
  impossible≢undecided ()

-- MAIN SOUNDNESS THEOREM (M7c):
-- Whenever `unify-one` returns `uv-impossible`, NO substitution `θ` can
-- equate the expanded terms; and whenever `unify-pairs` returns
-- `uv-impossible`, NO substitution `θ` can satisfy `AllExpandEq θ rs ss`.
mutual
  unify-one-impossible-sound :
      ∀ fuel r s (θ : Sub)
    → unify-one fuel r s ≡ uv-impossible
    → expand (substS θ r) ≢ expand (substS θ s)
  unify-one-impossible-sound zero _ _ _ ()
  unify-one-impossible-sound (suc fuel) r s θ imp eq with view-index r | view-index s
  ... | iv-var _         | _                = impossible≢solved imp
  ... | iv-ctor _ _      | iv-var _         = impossible≢solved imp
  ... | iv-nat _         | iv-var _         = impossible≢solved imp
  ... | iv-bounded _     | iv-var _         = impossible≢solved imp
  ... | iv-atom _        | iv-var _         = impossible≢solved imp
  ... | iv-other         | iv-var _         = impossible≢solved imp
  ... | iv-ctor c₁ as₁   | iv-ctor c₂ as₂   with c₁ ≟ c₂
  ...   | no neq = neq (ctor-name-inj eq)
  ...   | yes _  =
    unify-pairs-impossible-sound fuel as₁ as₂ θ imp
      (expandTerms-to-all θ as₁ as₂ (ctor-args-inj eq))
  unify-one-impossible-sound (suc _) _ _ _ imp eq | iv-nat a | iv-nat b with a ≟ℕ b
  ... | yes _  = impossible≢solved imp
  ... | no neq = neq (nat-inj eq)
  unify-one-impossible-sound (suc fuel) _ _ θ imp eq | iv-nat n | iv-ctor c as =
    unify-one-impossible-sound fuel (nat-peel n) (tm-ctor c as) θ imp
      (trans (subst-nat-peel θ n) eq)
  unify-one-impossible-sound (suc fuel) _ _ θ imp eq | iv-ctor c as | iv-nat n =
    unify-one-impossible-sound fuel (tm-ctor c as) (nat-peel n) θ imp
      (trans eq (sym (subst-nat-peel θ n)))
  unify-one-impossible-sound (suc _) _ _ _ imp eq | iv-bounded zero | iv-ctor c _ with c ≟ "Next"
  ... | yes refl = first≢next (ctor-name-inj eq)
    where
      first≢next : "First" ≡ "Next" → ⊥
      first≢next ()
  ... | no _ = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp eq | iv-ctor c _ | iv-bounded zero with c ≟ "Next"
  ... | yes refl = next≢first (ctor-name-inj eq)
    where
      next≢first : "Next" ≡ "First" → ⊥
      next≢first ()
  ... | no _ = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp eq | iv-bounded (suc _) | iv-ctor c _ with c ≟ "First"
  ... | yes refl = next≢first (ctor-name-inj eq)
    where
      next≢first : "Next" ≡ "First" → ⊥
      next≢first ()
  ... | no _ = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp eq | iv-ctor c _ | iv-bounded (suc _) with c ≟ "First"
  ... | yes refl = first≢next (ctor-name-inj eq)
    where
      first≢next : "First" ≡ "Next" → ⊥
      first≢next ()
  ... | no _ = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp eq | iv-atom a | iv-atom b with a ≟ b
  ... | yes _  = impossible≢solved imp
  ... | no neq = neq (atom-inj eq)
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-ctor _ _  | iv-atom _    = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-ctor _ _  | iv-other     = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-nat _     | iv-bounded _ = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-nat _     | iv-atom _    = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-nat _     | iv-other     = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-bounded _ | iv-nat _     = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-bounded _ | iv-bounded _ = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-bounded _ | iv-atom _    = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-bounded _ | iv-other     = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-atom _    | iv-ctor _ _  = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-atom _    | iv-nat _     = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-atom _    | iv-bounded _ = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-atom _    | iv-other     = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-other     | iv-ctor _ _  = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-other     | iv-nat _     = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-other     | iv-bounded _ = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-other     | iv-atom _    = impossible≢undecided imp
  unify-one-impossible-sound (suc _) _ _ _ imp _ | iv-other     | iv-other     = impossible≢undecided imp

  unify-pairs-impossible-sound :
      ∀ fuel rs ss (θ : Sub)
    → unify-pairs fuel rs ss ≡ uv-impossible
    → ¬ AllExpandEq θ rs ss
  unify-pairs-impossible-sound _ [] [] _ () _
  unify-pairs-impossible-sound _ [] (_ ∷ _) _ _ ()
  unify-pairs-impossible-sound _ (_ ∷ _) [] _ _ ()
  unify-pairs-impossible-sound fuel (r ∷ rs) (s ∷ ss) θ imp (hd , tl)
    with unify-one fuel r s in u1
  ... | uv-impossible = unify-one-impossible-sound fuel r s θ u1 hd
  ... | uv-solved _ with unify-pairs fuel rs ss in u2
  ... | uv-impossible = unify-pairs-impossible-sound fuel rs ss θ u2 tl
  ... | uv-undecided  with imp
  ... | ()
  unify-pairs-impossible-sound fuel (r ∷ rs) (s ∷ ss) θ imp (hd , tl)
    | uv-solved _ | uv-solved _ with imp
  ... | ()
  unify-pairs-impossible-sound fuel (r ∷ rs) (s ∷ ss) θ imp (hd , tl)
    | uv-undecided with unify-pairs fuel rs ss in u2
  ... | uv-impossible = unify-pairs-impossible-sound fuel rs ss θ u2 tl
  ... | uv-undecided  with imp
  ... | ()
  unify-pairs-impossible-sound fuel (r ∷ rs) (s ∷ ss) θ imp (hd , tl)
    | uv-undecided | uv-solved _ with imp
  ... | ()

------------------------------------------------------------------------
-- Indexed GADT branch coverage checker & soundness
------------------------------------------------------------------------

record CtorIndexSpec : Set where
  constructor ctor-index-spec
  field
    ctor-name    : Name
    result-idxs  : List Term

open CtorIndexSpec public

mem-name : Name → List Name → Bool
mem-name _ [] = false
mem-name n (x ∷ xs) with n ≟ x
... | yes _ = true
... | no  _ = mem-name n xs

-- A constructor is covered iff EITHER it has a branch in `branch-names`
-- OR its result indices unify with `scrut-idxs` as `uv-impossible`.
ctor-covered : ℕ → List Name → List Term → CtorIndexSpec → Bool
ctor-covered fuel branch-names scrut-idxs spec =
  mem-name (ctor-name spec) branch-names ∨
  is-impossible (unify-pairs fuel (result-idxs spec) scrut-idxs)

check-indexed-coverage : ℕ → List Name → List Term → List CtorIndexSpec → Bool
check-indexed-coverage _ _ _ [] = true
check-indexed-coverage fuel branch-names scrut-idxs (c ∷ cs) =
  ctor-covered fuel branch-names scrut-idxs c ∧
  check-indexed-coverage fuel branch-names scrut-idxs cs

-- Soundness theorem: if `check-indexed-coverage` succeeds and a declared
-- constructor `c` has NO branch (`mem-name (ctor-name c) branch-names ≡ false`),
-- then NO substitution `θ` can make its expanded result indices match
-- the scrutinee's expanded indices!
omitted-branch-unreachable :
    ∀ fuel branch-names scrut-idxs ctors c
  → check-indexed-coverage fuel branch-names scrut-idxs ctors ≡ true
  → c ∈ ctors
  → mem-name (ctor-name c) branch-names ≡ false
  → ∀ (θ : Sub) → ¬ AllExpandEq θ (result-idxs c) scrut-idxs
omitted-branch-unreachable _ _ _ [] _ _ () _ _
omitted-branch-unreachable fuel branch-names scrut-idxs (x ∷ cs) .x ok (here refl) not-in θ =
  let head-ok = proj₁ (∧-true ok)
  in unify-pairs-impossible-sound fuel (result-idxs x) scrut-idxs θ (extract-imp head-ok)
  where
    extract-imp : ctor-covered fuel branch-names scrut-idxs x ≡ true
      → unify-pairs fuel (result-idxs x) scrut-idxs ≡ uv-impossible
    extract-imp h rewrite not-in with unify-pairs fuel (result-idxs x) scrut-idxs
    ... | uv-impossible = refl
    ... | uv-solved _   = ⊥-elim (false≢true h)
    ... | uv-undecided  = ⊥-elim (false≢true h)
omitted-branch-unreachable fuel branch-names scrut-idxs (x ∷ cs) c ok (there p) not-in θ =
  omitted-branch-unreachable fuel branch-names scrut-idxs cs c (proj₂ (∧-true ok)) p not-in θ

-- Negative control theorem: an omitted constructor whose index verdict
-- is `uv-undecided` CANNOT pass `ctor-covered`!
undecided-cannot-be-omitted :
    ∀ fuel branch-names scrut-idxs spec
  → mem-name (ctor-name spec) branch-names ≡ false
  → unify-pairs fuel (result-idxs spec) scrut-idxs ≡ uv-undecided
  → ctor-covered fuel branch-names scrut-idxs spec ≡ false
undecided-cannot-be-omitted fuel branch-names scrut-idxs spec not-in undec
  rewrite not-in | undec = refl
