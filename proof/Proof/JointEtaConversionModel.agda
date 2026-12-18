------------------------------------------------------------------------
-- M5b: Joint η-Enabled `Conversion` Model.
--
-- Constructs a nonempty, postulate-free inhabitant `eta-conversion` of
-- the full `Core.Typing.Conversion` record (including rigid type-head
-- separation `≈-heads`, Π component injectivity `≈-pi-components`,
-- compact literal identifications, renaming stability `≈-rename`,
-- substitution stability `≈-subst`, and substitution congruence
-- `≈-subst-cong`) that ALSO satisfies open function η:
--
--     tm-lam g d (tm-app (rename wk f) (tm-var 0)) ≈ f
--
-- for EVERY term `f` (including open neutral functions `tm-var k` and
-- `tm-global "f"`).
--
-- Method:
--   1. Define parallel η-reduction `_⇉η_` on `Term` (contracting any
--      subset of `tm-lam g d (tm-app (rename wk f) (tm-var 0))` redexes
--      in one parallel step).
--   2. Prove renaming stability (`⇉η-rename`), `ext^`-weakening
--      inversion (`⇉η-rename-wk-inv`), the 1-step diamond property
--      (`⇉η-diamond`), and Church-Rosser confluence (`⇉η*-cr`).
--   3. Prove substitution stability (`⇉η-subst`) and substitution
--      congruence (`⇉η-subst-cong`).
--   4. Define `t ≈ηₘ u` as common `⇉η*`-reduct of `expand t` and
--      `expand u` (via `Core.LiteralExpansion.expand`), proving every
--      field of `Core.Typing.Conversion` plus `≈ηₘ-eta`!
------------------------------------------------------------------------
module Proof.JointEtaConversionModel where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (+-suc; ≤-refl; ≤-trans; m≤m+n; m≤n+m; n≤1+n)
open import Data.Product using (Σ; _×_; _,_; ∃; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)

open import Core.Grade using (Grade)
open import Core.Universe using (Level)
open import Core.Syntax
open import Core.TypeHeads
open import Core.Typing using (Conversion; All2; a2[]; a2∷)
open import Core.LiteralExpansion
  using (expand; expandTerms; expandBranches;
         expand-rename; expand-rename-terms;
         expand-subst; expand-subst-terms)
open import Proof.Substitution using (subst-extSub-wk)

------------------------------------------------------------------------
-- 1. Parallel η-reduction `_⇉η_`
------------------------------------------------------------------------

mutual
  data _⇉η_ : Term → Term → Set where
    p-type        : ∀ {l} → tm-type l ⇉η tm-type l
    p-var         : ∀ {k} → tm-var k ⇉η tm-var k
    p-pi          : ∀ {g d d′ c c′} → d ⇉η d′ → c ⇉η c′ → tm-pi g d c ⇉η tm-pi g d′ c′
    p-lam         : ∀ {g d d′ b b′} → d ⇉η d′ → b ⇉η b′ → tm-lam g d b ⇉η tm-lam g d′ b′
    p-eta         : ∀ {g d f f′} → f ⇉η f′ → tm-lam g d (tm-app (rename wk f) (tm-var 0)) ⇉η f′
    p-let         : ∀ {g ty ty′ v v′ b b′} → ty ⇉η ty′ → v ⇉η v′ → b ⇉η b′
                  → tm-let g ty v b ⇉η tm-let g ty′ v′ b′
    p-app         : ∀ {f f′ a a′} → f ⇉η f′ → a ⇉η a′ → tm-app f a ⇉η tm-app f′ a′
    p-data        : ∀ {n ps ps′ is is′} → ps ⇉ηˡ ps′ → is ⇉ηˡ is′ → tm-data n ps is ⇉η tm-data n ps′ is′
    p-ctor        : ∀ {n as as′} → as ⇉ηˡ as′ → tm-ctor n as ⇉η tm-ctor n as′
    p-case        : ∀ {s s′ m m′ bs bs′} → s ⇉η s′ → m ⇉η m′ → bs ⇉ηᵇ bs′
                  → tm-case s m bs ⇉η tm-case s′ m′ bs′
    p-global      : ∀ {n} → tm-global n ⇉η tm-global n
    p-int_type    : tm-int_type ⇉η tm-int_type
    p-int_lit     : ∀ {k} → tm-int_lit k ⇉η tm-int_lit k
    p-nat_lit     : ∀ {k} → tm-nat_lit k ⇉η tm-nat_lit k
    p-bounded_lit : ∀ {k} → tm-bounded_lit k ⇉η tm-bounded_lit k
    p-float_type  : tm-float_type ⇉η tm-float_type
    p-float_lit   : tm-float_lit ⇉η tm-float_lit
    p-binary_type : tm-binary_type ⇉η tm-binary_type
    p-atom_type   : tm-atom_type ⇉η tm-atom_type
    p-atom_lit    : ∀ {n} → tm-atom_lit n ⇉η tm-atom_lit n
    p-effect_type : ∀ {t t′} → t ⇉η t′ → tm-effect_type t ⇉η tm-effect_type t′
    p-effect_pure : ∀ {t t′} → t ⇉η t′ → tm-effect_pure t ⇉η tm-effect_pure t′
    p-effect_bind : ∀ {e e′ k k′} → e ⇉η e′ → k ⇉η k′ → tm-effect_bind e k ⇉η tm-effect_bind e′ k′
    p-hole        : ∀ {n} → tm-hole n ⇉η tm-hole n
    p-absurd      : tm-absurd ⇉η tm-absurd

  data _⇉ηˡ_ : List Term → List Term → Set where
    pl[] : [] ⇉ηˡ []
    pl∷  : ∀ {x x′ xs xs′} → x ⇉η x′ → xs ⇉ηˡ xs′ → (x ∷ xs) ⇉ηˡ (x′ ∷ xs′)

  data _⇉ηᵇ_ : List Branch → List Branch → Set where
    pb[] : [] ⇉ηᵇ []
    pb∷  : ∀ {c ar b b′ bs bs′} → b ⇉η b′ → bs ⇉ηᵇ bs′ → ((c , ar , b) ∷ bs) ⇉ηᵇ ((c , ar , b′) ∷ bs′)

mutual
  ⇉η-refl : ∀ {t} → t ⇉η t
  ⇉η-refl {tm-type _}          = p-type
  ⇉η-refl {tm-var _}           = p-var
  ⇉η-refl {tm-pi _ _ _}        = p-pi ⇉η-refl ⇉η-refl
  ⇉η-refl {tm-lam _ _ _}       = p-lam ⇉η-refl ⇉η-refl
  ⇉η-refl {tm-let _ _ _ _}     = p-let ⇉η-refl ⇉η-refl ⇉η-refl
  ⇉η-refl {tm-app _ _}         = p-app ⇉η-refl ⇉η-refl
  ⇉η-refl {tm-data _ _ _}      = p-data ⇉ηˡ-refl ⇉ηˡ-refl
  ⇉η-refl {tm-ctor _ _}        = p-ctor ⇉ηˡ-refl
  ⇉η-refl {tm-case _ _ _}      = p-case ⇉η-refl ⇉η-refl ⇉ηᵇ-refl
  ⇉η-refl {tm-global _}        = p-global
  ⇉η-refl {tm-int_type}        = p-int_type
  ⇉η-refl {tm-int_lit _}       = p-int_lit
  ⇉η-refl {tm-nat_lit _}       = p-nat_lit
  ⇉η-refl {tm-bounded_lit _}   = p-bounded_lit
  ⇉η-refl {tm-float_type}      = p-float_type
  ⇉η-refl {tm-float_lit}       = p-float_lit
  ⇉η-refl {tm-binary_type}     = p-binary_type
  ⇉η-refl {tm-atom_type}       = p-atom_type
  ⇉η-refl {tm-atom_lit _}      = p-atom_lit
  ⇉η-refl {tm-effect_type _}   = p-effect_type ⇉η-refl
  ⇉η-refl {tm-effect_pure _}   = p-effect_pure ⇉η-refl
  ⇉η-refl {tm-effect_bind _ _} = p-effect_bind ⇉η-refl ⇉η-refl
  ⇉η-refl {tm-hole _}          = p-hole
  ⇉η-refl {tm-absurd}          = p-absurd

  ⇉ηˡ-refl : ∀ {ts} → ts ⇉ηˡ ts
  ⇉ηˡ-refl {[]}     = pl[]
  ⇉ηˡ-refl {_ ∷ _}  = pl∷ ⇉η-refl ⇉ηˡ-refl

  ⇉ηᵇ-refl : ∀ {bs} → bs ⇉ηᵇ bs
  ⇉ηᵇ-refl {[]}    = pb[]
  ⇉ηᵇ-refl {_ ∷ _} = pb∷ ⇉η-refl ⇉ηᵇ-refl

------------------------------------------------------------------------
-- 2. Renaming & substitution stability of `_⇉η_`
------------------------------------------------------------------------

mutual
  ⇉η-rename : ∀ ρ {t u} → t ⇉η u → rename ρ t ⇉η rename ρ u
  ⇉η-rename _ p-type        = p-type
  ⇉η-rename _ p-var         = p-var
  ⇉η-rename ρ (p-pi d c)    = p-pi (⇉η-rename ρ d) (⇉η-rename (ext ρ) c)
  ⇉η-rename ρ (p-lam d b)   = p-lam (⇉η-rename ρ d) (⇉η-rename (ext ρ) b)
  ⇉η-rename ρ (p-eta {g} {d} {f} {f′} pf) =
    subst (λ x → tm-lam g (rename ρ d) (tm-app x (tm-var 0)) ⇉η rename ρ f′)
          (ext-wk-rename ρ f)
          (p-eta (⇉η-rename ρ pf))
  ⇉η-rename ρ (p-let ty v b) = p-let (⇉η-rename ρ ty) (⇉η-rename ρ v) (⇉η-rename (ext ρ) b)
  ⇉η-rename ρ (p-app f a)   = p-app (⇉η-rename ρ f) (⇉η-rename ρ a)
  ⇉η-rename ρ (p-data ps is) = p-data (⇉ηˡ-rename ρ ps) (⇉ηˡ-rename ρ is)
  ⇉η-rename ρ (p-ctor as)   = p-ctor (⇉ηˡ-rename ρ as)
  ⇉η-rename ρ (p-case s m bs) = p-case (⇉η-rename ρ s) (⇉η-rename ρ m) (⇉ηᵇ-rename ρ bs)
  ⇉η-rename _ p-global      = p-global
  ⇉η-rename _ p-int_type    = p-int_type
  ⇉η-rename _ p-int_lit     = p-int_lit
  ⇉η-rename _ p-nat_lit     = p-nat_lit
  ⇉η-rename _ p-bounded_lit = p-bounded_lit
  ⇉η-rename _ p-float_type  = p-float_type
  ⇉η-rename _ p-float_lit   = p-float_lit
  ⇉η-rename _ p-binary_type = p-binary_type
  ⇉η-rename _ p-atom_type   = p-atom_type
  ⇉η-rename _ p-atom_lit    = p-atom_lit
  ⇉η-rename ρ (p-effect_type t) = p-effect_type (⇉η-rename ρ t)
  ⇉η-rename ρ (p-effect_pure t) = p-effect_pure (⇉η-rename ρ t)
  ⇉η-rename ρ (p-effect_bind e k) = p-effect_bind (⇉η-rename ρ e) (⇉η-rename ρ k)
  ⇉η-rename _ p-hole        = p-hole
  ⇉η-rename _ p-absurd      = p-absurd

  ⇉ηˡ-rename : ∀ ρ {ts us} → ts ⇉ηˡ us → renameTerms ρ ts ⇉ηˡ renameTerms ρ us
  ⇉ηˡ-rename _ pl[]        = pl[]
  ⇉ηˡ-rename ρ (pl∷ x xs)  = pl∷ (⇉η-rename ρ x) (⇉ηˡ-rename ρ xs)

  ⇉ηᵇ-rename : ∀ ρ {bs bs′} → bs ⇉ηᵇ bs′ → renameBranches ρ bs ⇉ηᵇ renameBranches ρ bs′
  ⇉ηᵇ-rename _ pb[]        = pb[]
  ⇉ηᵇ-rename ρ (pb∷ {ar = ar} b bs) = pb∷ (⇉η-rename (ext^ ar ρ) b) (⇉ηᵇ-rename ρ bs)

-- Parallel substitution stability (`t ⇉η u` and `∀ k → σ k ⇉η σ′ k` implies
-- `substS σ t ⇉η substS σ′ u`).
private
  extSub-⇉η : ∀ {σ σ′} → (∀ k → σ k ⇉η σ′ k) → ∀ k → extSub σ k ⇉η extSub σ′ k
  extSub-⇉η _ zero    = p-var
  extSub-⇉η h (suc k) = ⇉η-rename wk (h k)

  extSub^-⇉η : ∀ n {σ σ′} → (∀ k → σ k ⇉η σ′ k) → ∀ k → extSub^ n σ k ⇉η extSub^ n σ′ k
  extSub^-⇉η zero    h = h
  extSub^-⇉η (suc n) h = extSub-⇉η (extSub^-⇉η n h)

mutual
  ⇉η-subst-both : ∀ {σ σ′} → (∀ k → σ k ⇉η σ′ k) → ∀ {t u} → t ⇉η u → substS σ t ⇉η substS σ′ u
  ⇉η-subst-both _ p-type        = p-type
  ⇉η-subst-both h (p-var {k})   = h k
  ⇉η-subst-both h (p-pi d c)    = p-pi (⇉η-subst-both h d) (⇉η-subst-both (extSub-⇉η h) c)
  ⇉η-subst-both h (p-lam d b)   = p-lam (⇉η-subst-both h d) (⇉η-subst-both (extSub-⇉η h) b)
  ⇉η-subst-both {σ} {σ′} h (p-eta {g} {d} {f} {f′} pf) =
    subst (λ x → tm-lam g (substS σ d) (tm-app x (tm-var 0)) ⇉η substS σ′ f′)
          (sym (subst-extSub-wk σ f))
          (p-eta (⇉η-subst-both h pf))
  ⇉η-subst-both h (p-let ty v b) =
    p-let (⇉η-subst-both h ty) (⇉η-subst-both h v) (⇉η-subst-both (extSub-⇉η h) b)
  ⇉η-subst-both h (p-app f a)   = p-app (⇉η-subst-both h f) (⇉η-subst-both h a)
  ⇉η-subst-both h (p-data ps is) = p-data (⇉ηˡ-subst-both h ps) (⇉ηˡ-subst-both h is)
  ⇉η-subst-both h (p-ctor as)   = p-ctor (⇉ηˡ-subst-both h as)
  ⇉η-subst-both h (p-case s m bs) = p-case (⇉η-subst-both h s) (⇉η-subst-both h m) (⇉ηᵇ-subst-both h bs)
  ⇉η-subst-both _ p-global      = p-global
  ⇉η-subst-both _ p-int_type    = p-int_type
  ⇉η-subst-both _ p-int_lit     = p-int_lit
  ⇉η-subst-both _ p-nat_lit     = p-nat_lit
  ⇉η-subst-both _ p-bounded_lit = p-bounded_lit
  ⇉η-subst-both _ p-float_type  = p-float_type
  ⇉η-subst-both _ p-float_lit   = p-float_lit
  ⇉η-subst-both _ p-binary_type = p-binary_type
  ⇉η-subst-both _ p-atom_type   = p-atom_type
  ⇉η-subst-both _ p-atom_lit    = p-atom_lit
  ⇉η-subst-both h (p-effect_type t) = p-effect_type (⇉η-subst-both h t)
  ⇉η-subst-both h (p-effect_pure t) = p-effect_pure (⇉η-subst-both h t)
  ⇉η-subst-both h (p-effect_bind e k) = p-effect_bind (⇉η-subst-both h e) (⇉η-subst-both h k)
  ⇉η-subst-both _ p-hole        = p-hole
  ⇉η-subst-both _ p-absurd      = p-absurd

  ⇉ηˡ-subst-both : ∀ {σ σ′} → (∀ k → σ k ⇉η σ′ k) → ∀ {ts us} → ts ⇉ηˡ us → substTermsS σ ts ⇉ηˡ substTermsS σ′ us
  ⇉ηˡ-subst-both _ pl[]        = pl[]
  ⇉ηˡ-subst-both h (pl∷ x xs)  = pl∷ (⇉η-subst-both h x) (⇉ηˡ-subst-both h xs)

  ⇉ηᵇ-subst-both : ∀ {σ σ′} → (∀ k → σ k ⇉η σ′ k) → ∀ {bs bs′} → bs ⇉ηᵇ bs′ → substBranchesS σ bs ⇉ηᵇ substBranchesS σ′ bs′
  ⇉ηᵇ-subst-both _ pb[]        = pb[]
  ⇉ηᵇ-subst-both h (pb∷ {ar = ar} b bs) = pb∷ (⇉η-subst-both (extSub^-⇉η ar h) b) (⇉ηᵇ-subst-both h bs)

------------------------------------------------------------------------
-- 3. Renaming inversion under `ext^ n wk` & 1-Step Diamond Property
------------------------------------------------------------------------

-- `ext^ n wk` is injective and omits `n`.
private
  ext^-wk-inj : ∀ n {i j} → ext^ n wk i ≡ ext^ n wk j → i ≡ j
  ext^-wk-inj zero    refl = refl
  ext^-wk-inj (suc _) {zero}  {zero}  _    = refl
  ext^-wk-inj (suc _) {zero}  {suc _} ()
  ext^-wk-inj (suc _) {suc _} {zero}  ()
  ext^-wk-inj (suc n) {suc i} {suc j} eq   = cong suc (ext^-wk-inj n (suc-inj eq))
    where
      suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
      suc-inj refl = refl

  -- Tiny constructor injectivity helpers (avoiding unification stuck on `rename`).
  pi-inj : ∀ {g₁ g₂ d₁ d₂ c₁ c₂} → tm-pi g₁ d₁ c₁ ≡ tm-pi g₂ d₂ c₂
    → (g₁ ≡ g₂) × (d₁ ≡ d₂) × (c₁ ≡ c₂)
  pi-inj refl = refl , (refl , refl)

  lam-inj : ∀ {g₁ g₂ d₁ d₂ b₁ b₂} → tm-lam g₁ d₁ b₁ ≡ tm-lam g₂ d₂ b₂
    → (g₁ ≡ g₂) × (d₁ ≡ d₂) × (b₁ ≡ b₂)
  lam-inj refl = refl , (refl , refl)

  let-inj : ∀ {g₁ g₂ t₁ t₂ v₁ v₂ b₁ b₂} → tm-let g₁ t₁ v₁ b₁ ≡ tm-let g₂ t₂ v₂ b₂
    → (g₁ ≡ g₂) × (t₁ ≡ t₂) × (v₁ ≡ v₂) × (b₁ ≡ b₂)
  let-inj refl = refl , (refl , (refl , refl))

  app-inj : ∀ {f₁ f₂ a₁ a₂} → tm-app f₁ a₁ ≡ tm-app f₂ a₂ → (f₁ ≡ f₂) × (a₁ ≡ a₂)
  app-inj refl = refl , refl

  data-inj : ∀ {n₁ n₂ p₁ p₂ i₁ i₂} → tm-data n₁ p₁ i₁ ≡ tm-data n₂ p₂ i₂
    → (n₁ ≡ n₂) × (p₁ ≡ p₂) × (i₁ ≡ i₂)
  data-inj refl = refl , (refl , refl)

  ctor-inj : ∀ {n₁ n₂ a₁ a₂} → tm-ctor n₁ a₁ ≡ tm-ctor n₂ a₂ → (n₁ ≡ n₂) × (a₁ ≡ a₂)
  ctor-inj refl = refl , refl

  case-inj : ∀ {s₁ s₂ m₁ m₂ b₁ b₂} → tm-case s₁ m₁ b₁ ≡ tm-case s₂ m₂ b₂
    → (s₁ ≡ s₂) × (m₁ ≡ m₂) × (b₁ ≡ b₂)
  case-inj refl = refl , (refl , refl)

  efft-inj : ∀ {t₁ t₂} → tm-effect_type t₁ ≡ tm-effect_type t₂ → t₁ ≡ t₂
  efft-inj refl = refl

  effp-inj : ∀ {t₁ t₂} → tm-effect_pure t₁ ≡ tm-effect_pure t₂ → t₁ ≡ t₂
  effp-inj refl = refl

  effb-inj : ∀ {e₁ e₂ k₁ k₂} → tm-effect_bind e₁ k₁ ≡ tm-effect_bind e₂ k₂ → (e₁ ≡ e₂) × (k₁ ≡ k₂)
  effb-inj refl = refl , refl

  -- If `rename (ext^ (suc m) (ext^ n wk)) b ≡ rename (ext^ m wk) h`, then
  -- `b = rename (ext^ m wk) b₀` and `h = rename (ext^ m (ext^ n wk)) b₀`.
  mutual
    split-wk : ∀ m n (b h : Term)
      → rename (ext^ (suc m) (ext^ n wk)) b ≡ rename (ext^ m wk) h
      → Σ Term (λ b₀ → (b ≡ rename (ext^ m wk) b₀) × (h ≡ rename (ext^ m (ext^ n wk)) b₀))
    split-wk _ _ (tm-type l) (tm-type .l) refl = tm-type l , (refl , refl)
    split-wk m n (tm-var i) (tm-var j) eq =
      let k , i≡ , j≡ = split-wk-var m n i j (var-inj eq)
      in tm-var k , (cong tm-var i≡ , cong tm-var j≡)
      where
        var-inj : ∀ {a b} → tm-var a ≡ tm-var b → a ≡ b
        var-inj refl = refl

        split-wk-var : ∀ m n i j
          → ext^ (suc m) (ext^ n wk) i ≡ ext^ m wk j
          → Σ ℕ (λ k → (i ≡ ext^ m wk k) × (j ≡ ext^ m (ext^ n wk) k))
        split-wk-var zero n zero j ()
        split-wk-var zero n (suc i) j eq′ =
          i , (refl , sym (suc-inj eq′))
          where
            suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
            suc-inj refl = refl
        split-wk-var (suc _) n zero zero _ = zero , (refl , refl)
        split-wk-var (suc _) n zero (suc _) ()
        split-wk-var (suc _) n (suc _) zero ()
        split-wk-var (suc m) n (suc i) (suc j) eq′ =
          let k , i≡ , j≡ = split-wk-var m n i j (suc-inj eq′)
          in suc k , (cong suc i≡ , cong suc j≡)
          where
            suc-inj : ∀ {a b} → suc a ≡ suc b → a ≡ b
            suc-inj refl = refl
    split-wk m n (tm-pi g d c) (tm-pi g′ d′ c′) eq with pi-inj eq
    ... | refl , deq , ceq =
      let d₀ , de₁ , de₂ = split-wk m n d d′ deq
          c₀ , ce₁ , ce₂ = split-wk (suc m) n c c′ ceq
      in tm-pi g d₀ c₀ , (cong₂ (tm-pi g) de₁ ce₁ , cong₂ (tm-pi g) de₂ ce₂)
    split-wk m n (tm-lam g d b) (tm-lam g′ d′ b′) eq with lam-inj eq
    ... | refl , deq , beq =
      let d₀ , de₁ , de₂ = split-wk m n d d′ deq
          b₀ , be₁ , be₂ = split-wk (suc m) n b b′ beq
      in tm-lam g d₀ b₀ , (cong₂ (tm-lam g) de₁ be₁ , cong₂ (tm-lam g) de₂ be₂)
    split-wk m n (tm-let g ty v b) (tm-let g′ ty′ v′ b′) eq with let-inj eq
    ... | refl , tyeq , veq , beq =
      let ty₀ , tye₁ , tye₂ = split-wk m n ty ty′ tyeq
          v₀  , ve₁  , ve₂  = split-wk m n v v′ veq
          b₀  , be₁  , be₂  = split-wk (suc m) n b b′ beq
      in tm-let g ty₀ v₀ b₀ , (cong₃ (tm-let g) tye₁ ve₁ be₁ , cong₃ (tm-let g) tye₂ ve₂ be₂)
    split-wk m n (tm-app f a) (tm-app f′ a′) eq with app-inj eq
    ... | feq , aeq =
      let f₀ , fe₁ , fe₂ = split-wk m n f f′ feq
          a₀ , ae₁ , ae₂ = split-wk m n a a′ aeq
      in tm-app f₀ a₀ , (cong₂ tm-app fe₁ ae₁ , cong₂ tm-app fe₂ ae₂)
    split-wk m n (tm-data nm ps is) (tm-data nm′ ps′ is′) eq with data-inj eq
    ... | refl , peq , ieq =
      let ps₀ , pe₁ , pe₂ = split-wk-list m n ps ps′ peq
          is₀ , ie₁ , ie₂ = split-wk-list m n is is′ ieq
      in tm-data nm ps₀ is₀ , (cong₂ (tm-data nm) pe₁ ie₁ , cong₂ (tm-data nm) pe₂ ie₂)
    split-wk m n (tm-ctor nm as) (tm-ctor nm′ as′) eq with ctor-inj eq
    ... | refl , aeq =
      let as₀ , ae₁ , ae₂ = split-wk-list m n as as′ aeq
      in tm-ctor nm as₀ , (cong (tm-ctor nm) ae₁ , cong (tm-ctor nm) ae₂)
    split-wk m n (tm-case s mo bs) (tm-case s′ mo′ bs′) eq with case-inj eq
    ... | seq , meq , beq =
      let s₀  , se₁ , se₂ = split-wk m n s s′ seq
          mo₀ , me₁ , me₂ = split-wk m n mo mo′ meq
          bs₀ , be₁ , be₂ = split-wk-brs m n bs bs′ beq
      in tm-case s₀ mo₀ bs₀ , (cong₃ tm-case se₁ me₁ be₁ , cong₃ tm-case se₂ me₂ be₂)
    split-wk _ _ (tm-global nm) (tm-global .nm) refl = tm-global nm , (refl , refl)
    split-wk _ _ tm-int_type tm-int_type refl = tm-int_type , (refl , refl)
    split-wk _ _ (tm-int_lit k) (tm-int_lit .k) refl = tm-int_lit k , (refl , refl)
    split-wk _ _ (tm-nat_lit k) (tm-nat_lit .k) refl = tm-nat_lit k , (refl , refl)
    split-wk _ _ (tm-bounded_lit k) (tm-bounded_lit .k) refl = tm-bounded_lit k , (refl , refl)
    split-wk _ _ tm-float_type tm-float_type refl = tm-float_type , (refl , refl)
    split-wk _ _ tm-float_lit tm-float_lit refl = tm-float_lit , (refl , refl)
    split-wk _ _ tm-binary_type tm-binary_type refl = tm-binary_type , (refl , refl)
    split-wk _ _ tm-atom_type tm-atom_type refl = tm-atom_type , (refl , refl)
    split-wk _ _ (tm-atom_lit nm) (tm-atom_lit .nm) refl = tm-atom_lit nm , (refl , refl)
    split-wk m n (tm-effect_type t) (tm-effect_type t′) eq =
      let t₀ , te₁ , te₂ = split-wk m n t t′ (efft-inj eq)
      in tm-effect_type t₀ , (cong tm-effect_type te₁ , cong tm-effect_type te₂)
    split-wk m n (tm-effect_pure t) (tm-effect_pure t′) eq =
      let t₀ , te₁ , te₂ = split-wk m n t t′ (effp-inj eq)
      in tm-effect_pure t₀ , (cong tm-effect_pure te₁ , cong tm-effect_pure te₂)
    split-wk m n (tm-effect_bind e k) (tm-effect_bind e′ k′) eq with effb-inj eq
    ... | eeq , keq =
      let e₀ , ee₁ , ee₂ = split-wk m n e e′ eeq
          k₀ , ke₁ , ke₂ = split-wk m n k k′ keq
      in tm-effect_bind e₀ k₀ , (cong₂ tm-effect_bind ee₁ ke₁ , cong₂ tm-effect_bind ee₂ ke₂)
    split-wk _ _ (tm-hole nm) (tm-hole .nm) refl = tm-hole nm , (refl , refl)
    split-wk _ _ tm-absurd tm-absurd refl = tm-absurd , (refl , refl)

    split-wk-list : ∀ m n (ts us : List Term)
      → renameTerms (ext^ (suc m) (ext^ n wk)) ts ≡ renameTerms (ext^ m wk) us
      → Σ (List Term) (λ zs → (ts ≡ renameTerms (ext^ m wk) zs) × (us ≡ renameTerms (ext^ m (ext^ n wk)) zs))
    split-wk-list _ _ [] [] _ = [] , (refl , refl)
    split-wk-list m n (t ∷ ts) (u ∷ us) eq =
      let z  , ze₁ , ze₂ = split-wk m n t u (head-inj eq)
          zs , zse₁ , zse₂ = split-wk-list m n ts us (tail-inj eq)
      in (z ∷ zs) , (cong₂ _∷_ ze₁ zse₁ , cong₂ _∷_ ze₂ zse₂)
      where
        head-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
        head-inj refl = refl
        tail-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
        tail-inj refl = refl

    split-wk-brs : ∀ m n (bs bs′ : List Branch)
      → renameBranches (ext^ (suc m) (ext^ n wk)) bs ≡ renameBranches (ext^ m wk) bs′
      → Σ (List Branch) (λ zs → (bs ≡ renameBranches (ext^ m wk) zs) × (bs′ ≡ renameBranches (ext^ m (ext^ n wk)) zs))
    split-wk-brs _ _ [] [] _ = [] , (refl , refl)
    split-wk-brs m n ((c , ar , b) ∷ bs) ((c′ , ar′ , b′) ∷ bs′) eq =
      let c≡ , ar≡ , b≡ = br-inj (head-inj eq)
          zs , zse₁ , zse₂ = split-wk-brs m n bs bs′ (tail-inj eq)
      in helper c≡ ar≡ b≡ zs zse₁ zse₂
      where
        head-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
        head-inj refl = refl
        tail-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
        tail-inj refl = refl
        br-inj : ∀ {c₁ c₂ ar₁ ar₂ b₁ b₂}
          → (c₁ , ar₁ , b₁) ≡ (c₂ , ar₂ , b₂) → (c₁ ≡ c₂) × (ar₁ ≡ ar₂) × (b₁ ≡ b₂)
        br-inj refl = refl , (refl , refl)

        ext^-add : ∀ a b ρ k → ext^ a (ext^ b ρ) k ≡ ext^ (a + b) ρ k
        ext^-add zero    _ _ _ = refl
        ext^-add (suc a) b ρ zero = refl
        ext^-add (suc a) b ρ (suc k) = cong suc (ext^-add a b ρ k)

        helper : c ≡ c′ → ar ≡ ar′
          → rename (ext^ ar (ext^ (suc m) (ext^ n wk))) b ≡ rename (ext^ ar′ (ext^ m wk)) b′
          → (zs : List Branch)
          → bs ≡ renameBranches (ext^ m wk) zs
          → bs′ ≡ renameBranches (ext^ m (ext^ n wk)) zs
          → Σ (List Branch) (λ ws → ((c , ar , b) ∷ bs ≡ renameBranches (ext^ m wk) ws) × ((c′ , ar′ , b′) ∷ bs′ ≡ renameBranches (ext^ m (ext^ n wk)) ws))
        helper refl refl beq zs zse₁ zse₂ =
          let b₀ , be₁ , be₂ = split-wk (ar + m) n b b′
                                 (trans (cong (λ ρ → rename ρ b) (funext-ren (λ k → trans (sym (cong (λ x → ext^ x (ext^ n wk) k) (+-suc ar m))) (sym (ext^-add ar (suc m) (ext^ n wk) k)))))
                                        (trans beq (cong (λ ρ → rename ρ b′) (funext-ren (ext^-add ar m wk)))))
          in ((c , ar , b₀) ∷ zs)
           , (cong₂ _∷_ (cong (λ x → c , ar , x) (trans be₁ (cong (λ ρ → rename ρ b₀) (funext-ren (λ k → sym (ext^-add ar m wk k)))))) zse₁
           , cong₂ _∷_ (cong (λ x → c , ar , x) (trans be₂ (cong (λ ρ → rename ρ b₀) (funext-ren (λ k → sym (ext^-add ar m (ext^ n wk) k)))))) zse₂)

-- Inversion of `rename (ext^ n wk) t ⇉η u`: every parallel η-reduct of
-- a weakened term is itself a weakened term!
mutual
  ⇉η-rename-wk-inv-eq : ∀ n (t s u : Term) → s ≡ rename (ext^ n wk) t → s ⇉η u
    → Σ Term (λ t′ → (u ≡ rename (ext^ n wk) t′) × (t ⇉η t′))
  ⇉η-rename-wk-inv-eq _ (tm-type l) _ _ refl p-type = tm-type l , (refl , p-type)
  ⇉η-rename-wk-inv-eq _ (tm-var k) _ _ refl p-var = tm-var k , (refl , p-var)
  ⇉η-rename-wk-inv-eq n (tm-pi g d c) _ _ eq (p-pi pd pc) with pi-inj eq
  ... | refl , de , ce =
    let d′ , de′ , pd′ = ⇉η-rename-wk-inv-eq n d _ _ de pd
        c′ , ce′ , pc′ = ⇉η-rename-wk-inv-eq (suc n) c _ _ ce pc
    in tm-pi g d′ c′ , (cong₂ (tm-pi g) de′ ce′ , p-pi pd′ pc′)
  ⇉η-rename-wk-inv-eq n (tm-lam g d b) _ _ eq (p-lam pd pb) with lam-inj eq
  ... | refl , de , be =
    let d′ , de′ , pd′ = ⇉η-rename-wk-inv-eq n d _ _ de pd
        b′ , be′ , pb′ = ⇉η-rename-wk-inv-eq (suc n) b _ _ be pb
    in tm-lam g d′ b′ , (cong₂ (tm-lam g) de′ be′ , p-lam pd′ pb′)
  ⇉η-rename-wk-inv-eq n (tm-lam g d (tm-app b₁ (tm-var zero))) _ u eq (p-eta {f = h} pf)
    with lam-inj eq
  ... | refl , _ , beq with app-inj beq
  ... | b1eq , _ =
    let b₀ , b₁≡ , h≡ = split-wk 0 n b₁ h (sym b1eq)
        b₀′ , ue , pb₀ = ⇉η-rename-wk-inv-eq n b₀ h u h≡ pf
    in b₀′ , (ue , subst (λ x → tm-lam g d (tm-app x (tm-var 0)) ⇉η b₀′) (sym b₁≡) (p-eta pb₀))
  ⇉η-rename-wk-inv-eq n (tm-lam g d (tm-app _ (tm-var (suc _)))) _ _ eq (p-eta _)
    with lam-inj eq
  ... | _ , _ , beq with app-inj beq
  ... | _ , ()
  ⇉η-rename-wk-inv-eq n (tm-let g ty v b) _ _ eq (p-let pty pv pb) with let-inj eq
  ... | refl , tye , ve , be =
    let ty′ , tye′ , pty′ = ⇉η-rename-wk-inv-eq n ty _ _ tye pty
        v′  , ve′  , pv′  = ⇉η-rename-wk-inv-eq n v _ _ ve pv
        b′  , be′  , pb′  = ⇉η-rename-wk-inv-eq (suc n) b _ _ be pb
    in tm-let g ty′ v′ b′ , (cong₃ (tm-let g) tye′ ve′ be′ , p-let pty′ pv′ pb′)
  ⇉η-rename-wk-inv-eq n (tm-app f a) _ _ eq (p-app pf pa) with app-inj eq
  ... | fe , ae =
    let f′ , fe′ , pf′ = ⇉η-rename-wk-inv-eq n f _ _ fe pf
        a′ , ae′ , pa′ = ⇉η-rename-wk-inv-eq n a _ _ ae pa
    in tm-app f′ a′ , (cong₂ tm-app fe′ ae′ , p-app pf′ pa′)
  ⇉η-rename-wk-inv-eq n (tm-data nm ps is) _ _ eq (p-data pps pis) with data-inj eq
  ... | refl , pe , ie =
    let ps′ , pse , pps′ = ⇉ηˡ-rename-wk-inv-eq n ps _ _ pe pps
        is′ , ise , pis′ = ⇉ηˡ-rename-wk-inv-eq n is _ _ ie pis
    in tm-data nm ps′ is′ , (cong₂ (tm-data nm) pse ise , p-data pps′ pis′)
  ⇉η-rename-wk-inv-eq n (tm-ctor nm as) _ _ eq (p-ctor pas) with ctor-inj eq
  ... | refl , ae =
    let as′ , ase , pas′ = ⇉ηˡ-rename-wk-inv-eq n as _ _ ae pas
    in tm-ctor nm as′ , (cong (tm-ctor nm) ase , p-ctor pas′)
  ⇉η-rename-wk-inv-eq n (tm-case s m bs) _ _ eq (p-case ps pm pbs) with case-inj eq
  ... | se , me , be =
    let s′  , se′  , ps′  = ⇉η-rename-wk-inv-eq n s _ _ se ps
        m′  , me′  , pm′  = ⇉η-rename-wk-inv-eq n m _ _ me pm
        bs′ , bse′ , pbs′ = ⇉ηᵇ-rename-wk-inv-eq n bs _ _ be pbs
    in tm-case s′ m′ bs′ , (cong₃ tm-case se′ me′ bse′ , p-case ps′ pm′ pbs′)
  ⇉η-rename-wk-inv-eq _ (tm-global nm) _ _ refl p-global = tm-global nm , (refl , p-global)
  ⇉η-rename-wk-inv-eq _ tm-int_type _ _ refl p-int_type = tm-int_type , (refl , p-int_type)
  ⇉η-rename-wk-inv-eq _ (tm-int_lit k) _ _ refl p-int_lit = tm-int_lit k , (refl , p-int_lit)
  ⇉η-rename-wk-inv-eq _ (tm-nat_lit k) _ _ refl p-nat_lit = tm-nat_lit k , (refl , p-nat_lit)
  ⇉η-rename-wk-inv-eq _ (tm-bounded_lit k) _ _ refl p-bounded_lit = tm-bounded_lit k , (refl , p-bounded_lit)
  ⇉η-rename-wk-inv-eq _ tm-float_type _ _ refl p-float_type = tm-float_type , (refl , p-float_type)
  ⇉η-rename-wk-inv-eq _ tm-float_lit _ _ refl p-float_lit = tm-float_lit , (refl , p-float_lit)
  ⇉η-rename-wk-inv-eq _ tm-binary_type _ _ refl p-binary_type = tm-binary_type , (refl , p-binary_type)
  ⇉η-rename-wk-inv-eq _ tm-atom_type _ _ refl p-atom_type = tm-atom_type , (refl , p-atom_type)
  ⇉η-rename-wk-inv-eq _ (tm-atom_lit nm) _ _ refl p-atom_lit = tm-atom_lit nm , (refl , p-atom_lit)
  ⇉η-rename-wk-inv-eq n (tm-effect_type t) _ _ eq (p-effect_type pt) =
    let t′ , te , pt′ = ⇉η-rename-wk-inv-eq n t _ _ (efft-inj eq) pt
    in tm-effect_type t′ , (cong tm-effect_type te , p-effect_type pt′)
  ⇉η-rename-wk-inv-eq n (tm-effect_pure t) _ _ eq (p-effect_pure pt) =
    let t′ , te , pt′ = ⇉η-rename-wk-inv-eq n t _ _ (effp-inj eq) pt
    in tm-effect_pure t′ , (cong tm-effect_pure te , p-effect_pure pt′)
  ⇉η-rename-wk-inv-eq n (tm-effect_bind e k) _ _ eq (p-effect_bind pe pk) with effb-inj eq
  ... | ee , ke =
    let e′ , ee′ , pe′ = ⇉η-rename-wk-inv-eq n e _ _ ee pe
        k′ , ke′ , pk′ = ⇉η-rename-wk-inv-eq n k _ _ ke pk
    in tm-effect_bind e′ k′ , (cong₂ tm-effect_bind ee′ ke′ , p-effect_bind pe′ pk′)
  ⇉η-rename-wk-inv-eq _ (tm-hole nm) _ _ refl p-hole = tm-hole nm , (refl , p-hole)
  ⇉η-rename-wk-inv-eq _ tm-absurd _ _ refl p-absurd = tm-absurd , (refl , p-absurd)

  ⇉ηˡ-rename-wk-inv-eq : ∀ n (ts ss us : List Term) → ss ≡ renameTerms (ext^ n wk) ts → ss ⇉ηˡ us
    → Σ (List Term) (λ ts′ → (us ≡ renameTerms (ext^ n wk) ts′) × (ts ⇉ηˡ ts′))
  ⇉ηˡ-rename-wk-inv-eq _ [] _ _ refl pl[] = [] , (refl , pl[])
  ⇉ηˡ-rename-wk-inv-eq n (t ∷ ts) _ _ eq (pl∷ pt pts) =
    let t′  , te  , pt′  = ⇉η-rename-wk-inv-eq n t _ _ (head-inj eq) pt
        ts′ , tse , pts′ = ⇉ηˡ-rename-wk-inv-eq n ts _ _ (tail-inj eq) pts
    in (t′ ∷ ts′) , (cong₂ _∷_ te tse , pl∷ pt′ pts′)
    where
      head-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
      head-inj refl = refl
      tail-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
      tail-inj refl = refl

  ⇉ηᵇ-rename-wk-inv-eq : ∀ n (bs ss bs′ : List Branch) → ss ≡ renameBranches (ext^ n wk) bs → ss ⇉ηᵇ bs′
    → Σ (List Branch) (λ ws → (bs′ ≡ renameBranches (ext^ n wk) ws) × (bs ⇉ηᵇ ws))
  ⇉ηᵇ-rename-wk-inv-eq _ [] _ _ refl pb[] = [] , (refl , pb[])
  ⇉ηᵇ-rename-wk-inv-eq n ((c , ar , b) ∷ bs) _ _ eq (pb∷ pb pbs) =
    helper (br-inj (head-inj eq)) pb (⇉ηᵇ-rename-wk-inv-eq n bs _ _ (tail-inj eq) pbs)
    where
      head-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
      head-inj refl = refl
      tail-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
      tail-inj refl = refl
      br-inj : ∀ {c₁ c₂ ar₁ ar₂ b₁ b₂}
        → (c₁ , ar₁ , b₁) ≡ (c₂ , ar₂ , b₂) → (c₁ ≡ c₂) × (ar₁ ≡ ar₂) × (b₁ ≡ b₂)
      br-inj refl = refl , (refl , refl)
      ext^-add : ∀ a b ρ k → ext^ a (ext^ b ρ) k ≡ ext^ (a + b) ρ k
      ext^-add zero    _ _ _ = refl
      ext^-add (suc a) b ρ zero = refl
      ext^-add (suc a) b ρ (suc k) = cong suc (ext^-add a b ρ k)
      helper : ∀ {c′ ar′ b₁ b₂ bs′′}
        → (c′ ≡ c) × (ar′ ≡ ar) × (b₁ ≡ rename (ext^ ar (ext^ n wk)) b)
        → b₁ ⇉η b₂
        → Σ (List Branch) (λ ws → (bs′′ ≡ renameBranches (ext^ n wk) ws) × (bs ⇉ηᵇ ws))
        → Σ (List Branch) (λ ws → (((c′ , ar′ , b₂) ∷ bs′′) ≡ renameBranches (ext^ n wk) ws) × (((c , ar , b) ∷ bs) ⇉ηᵇ ws))
      helper {b₁ = b₁} {b₂ = b₂} (refl , refl , beq) pb₀ (bs′ , bse , pbs′) =
        let b′ , be , pb′ = ⇉η-rename-wk-inv-eq (ar + n) b b₁ b₂
                              (trans beq (cong (λ ρ → rename ρ b) (funext-ren (ext^-add ar n wk)))) pb₀
        in ((c , ar , b′) ∷ bs′)
         , (cong₂ _∷_ (cong (λ x → c , ar , x) (trans be (cong (λ ρ → rename ρ b′) (funext-ren (λ k → sym (ext^-add ar n wk k)))))) bse
         , pb∷ pb′ pbs′)

  ⇉η-rename-wk-inv : ∀ n (t u : Term) → rename (ext^ n wk) t ⇉η u
    → Σ Term (λ t′ → (u ≡ rename (ext^ n wk) t′) × (t ⇉η t′))
  ⇉η-rename-wk-inv n t u p = ⇉η-rename-wk-inv-eq n t (rename (ext^ n wk) t) u refl p

-- Helper: any `_⇉η_` step out of an η-redex is either an η-contraction
-- (`f ⇉η u`) or a structural `p-lam` preserving the η-redex shape.
private
  mutual
    rename-ext^-wk-inj : ∀ n (a b : Term) → rename (ext^ n wk) a ≡ rename (ext^ n wk) b → a ≡ b
    rename-ext^-wk-inj _ (tm-type l) (tm-type .l) refl = refl
    rename-ext^-wk-inj n (tm-var i) (tm-var j) eq = cong tm-var (ext^-wk-inj n (var-inj eq))
      where
        var-inj : ∀ {x y} → tm-var x ≡ tm-var y → x ≡ y
        var-inj refl = refl
    rename-ext^-wk-inj n (tm-pi g d₁ c₁) (tm-pi g′ d₂ c₂) eq with pi-inj eq
    ... | refl , deq , ceq =
      cong₂ (tm-pi g) (rename-ext^-wk-inj n d₁ d₂ deq) (rename-ext^-wk-inj (suc n) c₁ c₂ ceq)
    rename-ext^-wk-inj n (tm-lam g d₁ b₁) (tm-lam g′ d₂ b₂) eq with lam-inj eq
    ... | refl , deq , beq =
      cong₂ (tm-lam g) (rename-ext^-wk-inj n d₁ d₂ deq) (rename-ext^-wk-inj (suc n) b₁ b₂ beq)
    rename-ext^-wk-inj n (tm-let g ty₁ v₁ b₁) (tm-let g′ ty₂ v₂ b₂) eq with let-inj eq
    ... | refl , tyeq , veq , beq =
      cong₃ (tm-let g) (rename-ext^-wk-inj n ty₁ ty₂ tyeq)
                       (rename-ext^-wk-inj n v₁ v₂ veq)
                       (rename-ext^-wk-inj (suc n) b₁ b₂ beq)
    rename-ext^-wk-inj n (tm-app f₁ a₁) (tm-app f₂ a₂) eq with app-inj eq
    ... | feq , aeq =
      cong₂ tm-app (rename-ext^-wk-inj n f₁ f₂ feq) (rename-ext^-wk-inj n a₁ a₂ aeq)
    rename-ext^-wk-inj n (tm-data nm ps₁ is₁) (tm-data nm′ ps₂ is₂) eq with data-inj eq
    ... | refl , peq , ieq =
      cong₂ (tm-data nm) (rename-list-inj n ps₁ ps₂ peq) (rename-list-inj n is₁ is₂ ieq)
    rename-ext^-wk-inj n (tm-ctor nm as₁) (tm-ctor nm′ as₂) eq with ctor-inj eq
    ... | refl , aeq =
      cong (tm-ctor nm) (rename-list-inj n as₁ as₂ aeq)
    rename-ext^-wk-inj n (tm-case s₁ m₁ bs₁) (tm-case s₂ m₂ bs₂) eq with case-inj eq
    ... | seq , meq , beq =
      cong₃ tm-case (rename-ext^-wk-inj n s₁ s₂ seq)
                    (rename-ext^-wk-inj n m₁ m₂ meq)
                    (rename-brs-inj n bs₁ bs₂ beq)
    rename-ext^-wk-inj _ (tm-global nm) (tm-global .nm) refl = refl
    rename-ext^-wk-inj _ tm-int_type tm-int_type refl = refl
    rename-ext^-wk-inj _ (tm-int_lit k) (tm-int_lit .k) refl = refl
    rename-ext^-wk-inj _ (tm-nat_lit k) (tm-nat_lit .k) refl = refl
    rename-ext^-wk-inj _ (tm-bounded_lit k) (tm-bounded_lit .k) refl = refl
    rename-ext^-wk-inj _ tm-float_type tm-float_type refl = refl
    rename-ext^-wk-inj _ tm-float_lit tm-float_lit refl = refl
    rename-ext^-wk-inj _ tm-binary_type tm-binary_type refl = refl
    rename-ext^-wk-inj _ tm-atom_type tm-atom_type refl = refl
    rename-ext^-wk-inj _ (tm-atom_lit nm) (tm-atom_lit .nm) refl = refl
    rename-ext^-wk-inj n (tm-effect_type t₁) (tm-effect_type t₂) eq =
      cong tm-effect_type (rename-ext^-wk-inj n t₁ t₂ (efft-inj eq))
    rename-ext^-wk-inj n (tm-effect_pure t₁) (tm-effect_pure t₂) eq =
      cong tm-effect_pure (rename-ext^-wk-inj n t₁ t₂ (effp-inj eq))
    rename-ext^-wk-inj n (tm-effect_bind e₁ k₁) (tm-effect_bind e₂ k₂) eq with effb-inj eq
    ... | eeq , keq =
      cong₂ tm-effect_bind (rename-ext^-wk-inj n e₁ e₂ eeq) (rename-ext^-wk-inj n k₁ k₂ keq)
    rename-ext^-wk-inj _ (tm-hole nm) (tm-hole .nm) refl = refl
    rename-ext^-wk-inj _ tm-absurd tm-absurd refl = refl

    rename-list-inj : ∀ n (as bs : List Term) → renameTerms (ext^ n wk) as ≡ renameTerms (ext^ n wk) bs → as ≡ bs
    rename-list-inj _ [] [] _ = refl
    rename-list-inj n (a ∷ as) (b ∷ bs) eq =
      cong₂ _∷_ (rename-ext^-wk-inj n a b (head-inj eq)) (rename-list-inj n as bs (tail-inj eq))
      where
        head-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
        head-inj refl = refl
        tail-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
        tail-inj refl = refl

    rename-brs-inj : ∀ n (as bs : List Branch) → renameBranches (ext^ n wk) as ≡ renameBranches (ext^ n wk) bs → as ≡ bs
    rename-brs-inj _ [] [] _ = refl
    rename-brs-inj n ((c₁ , ar₁ , b₁) ∷ as) ((c₂ , ar₂ , b₂) ∷ bs) eq =
      helper (br-inj (head-inj eq)) (rename-brs-inj n as bs (tail-inj eq))
      where
        head-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → x ≡ y
        head-inj refl = refl
        tail-inj : ∀ {A : Set} {x y : A} {xs ys} → x ∷ xs ≡ y ∷ ys → xs ≡ ys
        tail-inj refl = refl
        ext^-add : ∀ a b ρ k → ext^ a (ext^ b ρ) k ≡ ext^ (a + b) ρ k
        ext^-add zero    _ _ _ = refl
        ext^-add (suc a) b ρ zero = refl
        ext^-add (suc a) b ρ (suc k) = cong suc (ext^-add a b ρ k)
        br-inj : ∀ {c₁ c₂ ar₁ ar₂ b₁ b₂}
          → (c₁ , ar₁ , b₁) ≡ (c₂ , ar₂ , b₂) → (c₁ ≡ c₂) × (ar₁ ≡ ar₂) × (b₁ ≡ b₂)
        br-inj refl = refl , (refl , refl)
        helper : (c₁ ≡ c₂) × (ar₁ ≡ ar₂) × (rename (ext^ ar₁ (ext^ n wk)) b₁ ≡ rename (ext^ ar₂ (ext^ n wk)) b₂)
          → as ≡ bs → (c₁ , ar₁ , b₁) ∷ as ≡ (c₂ , ar₂ , b₂) ∷ bs
        helper (refl , refl , beq) rest =
          cong₂ _∷_ (cong (λ x → c₁ , ar₁ , x)
            (rename-ext^-wk-inj (ar₁ + n) b₁ b₂
              (trans (cong (λ ρ → rename ρ b₁) (funext-ren (λ k → sym (ext^-add ar₁ n wk k))))
                     (trans beq (cong (λ ρ → rename ρ b₂) (funext-ren (ext^-add ar₁ n wk))))))) rest

  data EtaOrLam (g : Grade) (d f u : Term) : Set where
    eol-eta : f ⇉η u → EtaOrLam g d f u
    eol-lam : ∀ {d′ f′} → u ≡ tm-lam g d′ (tm-app (rename wk f′) (tm-var 0)) → f ⇉η f′ → EtaOrLam g d f u

  eta-or-lam : ∀ {g d f s u} → s ≡ tm-lam g d (tm-app (rename wk f) (tm-var 0)) → s ⇉η u → EtaOrLam g d f u
  eta-or-lam {f = f} eq (p-eta {f = f₂} pf₂) with lam-inj eq
  ... | refl , _ , beq with app-inj beq
  ... | feq , _ = eol-eta (subst (_⇉η _) (rename-ext^-wk-inj 0 f₂ f feq) pf₂)
  eta-or-lam {g = g} {f = f} eq (p-lam pd pb) with lam-inj eq
  ... | refl , _ , beq = aux beq pb
    where
      aux : ∀ {b b′} → b ≡ tm-app (rename wk f) (tm-var 0) → b ⇉η b′
        → EtaOrLam g _ f (tm-lam g _ b′)
      aux eq′ (p-app pf pa) with app-inj eq′
      ... | feq , aeq = aux2 aeq pa (⇉η-rename-wk-inv 0 f _ (subst (_⇉η _) feq pf))
        where
          aux2 : ∀ {a a′} → a ≡ tm-var 0 → a ⇉η a′
            → Σ Term (λ f′ → (_ ≡ rename wk f′) × (f ⇉η f′))
            → EtaOrLam g _ f (tm-lam g _ (tm-app _ a′))
          aux2 refl p-var (f′ , fe , pf′) = eol-lam (cong (λ x → tm-lam g _ (tm-app x (tm-var 0))) fe) pf′

-- Structural term size (invariant under renaming) for well-founded
-- 1-step diamond recursion.
private
  mutual
    term-size : Term → ℕ
    term-size (tm-type _)          = 1
    term-size (tm-var _)           = 1
    term-size (tm-pi _ d c)        = suc (term-size d + term-size c)
    term-size (tm-lam _ d b)       = suc (term-size d + term-size b)
    term-size (tm-let _ ty v b)    = suc (term-size ty + (term-size v + term-size b))
    term-size (tm-app f a)         = suc (term-size f + term-size a)
    term-size (tm-data _ ps is)    = suc (terms-size ps + terms-size is)
    term-size (tm-ctor _ as)       = suc (terms-size as)
    term-size (tm-case s m bs)     = suc (term-size s + (term-size m + brs-size bs))
    term-size (tm-global _)        = 1
    term-size tm-int_type          = 1
    term-size (tm-int_lit _)       = 1
    term-size (tm-nat_lit _)       = 1
    term-size (tm-bounded_lit _)   = 1
    term-size tm-float_type        = 1
    term-size tm-float_lit         = 1
    term-size tm-binary_type       = 1
    term-size tm-atom_type         = 1
    term-size (tm-atom_lit _)      = 1
    term-size (tm-effect_type t)   = suc (term-size t)
    term-size (tm-effect_pure t)   = suc (term-size t)
    term-size (tm-effect_bind e k) = suc (term-size e + term-size k)
    term-size (tm-hole _)          = 1
    term-size tm-absurd            = 1

    terms-size : List Term → ℕ
    terms-size []       = 0
    terms-size (t ∷ ts) = suc (term-size t + terms-size ts)

    brs-size : List Branch → ℕ
    brs-size []                = 0
    brs-size ((_ , _ , b) ∷ bs) = suc (term-size b + brs-size bs)

  mutual
    term-size-rename : ∀ ρ t → term-size (rename ρ t) ≡ term-size t
    term-size-rename _ (tm-type _)          = refl
    term-size-rename _ (tm-var _)           = refl
    term-size-rename ρ (tm-pi _ d c)        = cong suc (cong₂ _+_ (term-size-rename ρ d) (term-size-rename (ext ρ) c))
    term-size-rename ρ (tm-lam _ d b)       = cong suc (cong₂ _+_ (term-size-rename ρ d) (term-size-rename (ext ρ) b))
    term-size-rename ρ (tm-let _ ty v b)    =
      cong suc (cong₂ _+_ (term-size-rename ρ ty) (cong₂ _+_ (term-size-rename ρ v) (term-size-rename (ext ρ) b)))
    term-size-rename ρ (tm-app f a)         = cong suc (cong₂ _+_ (term-size-rename ρ f) (term-size-rename ρ a))
    term-size-rename ρ (tm-data _ ps is)    = cong suc (cong₂ _+_ (terms-size-rename ρ ps) (terms-size-rename ρ is))
    term-size-rename ρ (tm-ctor _ as)       = cong suc (terms-size-rename ρ as)
    term-size-rename ρ (tm-case s m bs)     =
      cong suc (cong₂ _+_ (term-size-rename ρ s) (cong₂ _+_ (term-size-rename ρ m) (brs-size-rename ρ bs)))
    term-size-rename _ (tm-global _)        = refl
    term-size-rename _ tm-int_type          = refl
    term-size-rename _ (tm-int_lit _)       = refl
    term-size-rename _ (tm-nat_lit _)       = refl
    term-size-rename _ (tm-bounded_lit _)   = refl
    term-size-rename _ tm-float_type        = refl
    term-size-rename _ tm-float_lit         = refl
    term-size-rename _ tm-binary_type       = refl
    term-size-rename _ tm-atom_type         = refl
    term-size-rename _ (tm-atom_lit _)      = refl
    term-size-rename ρ (tm-effect_type t)   = cong suc (term-size-rename ρ t)
    term-size-rename ρ (tm-effect_pure t)   = cong suc (term-size-rename ρ t)
    term-size-rename ρ (tm-effect_bind e k) = cong suc (cong₂ _+_ (term-size-rename ρ e) (term-size-rename ρ k))
    term-size-rename _ (tm-hole _)          = refl
    term-size-rename _ tm-absurd            = refl

    terms-size-rename : ∀ ρ ts → terms-size (renameTerms ρ ts) ≡ terms-size ts
    terms-size-rename _ []       = refl
    terms-size-rename ρ (t ∷ ts) = cong suc (cong₂ _+_ (term-size-rename ρ t) (terms-size-rename ρ ts))

    brs-size-rename : ∀ ρ bs → brs-size (renameBranches ρ bs) ≡ brs-size bs
    brs-size-rename _ []                = refl
    brs-size-rename ρ ((_ , ar , b) ∷ bs) = cong suc (cong₂ _+_ (term-size-rename (ext^ ar ρ) b) (brs-size-rename ρ bs))

  ≤-left : ∀ {a b n} → a + b ≤ n → a ≤ n
  ≤-left {a} {b} p = ≤-trans (m≤m+n a b) p

  ≤-right : ∀ {a b n} → a + b ≤ n → b ≤ n
  ≤-right {a} {b} p = ≤-trans (m≤n+m b a) p

  ≤-suc-inv : ∀ {a n} → suc a ≤ suc n → a ≤ n
  ≤-suc-inv (s≤s p) = p

  eta-body-≤ : ∀ {d f n} → suc (term-size d + suc (term-size (rename wk f) + 1)) ≤ suc n → term-size f ≤ n
  eta-body-≤ {d} {f} p =
    subst (_≤ _) (term-size-rename wk f)
      (≤-left (≤-trans (n≤1+n _) (≤-right (≤-suc-inv p))))

  term-size-nonzero : ∀ t → term-size t ≤ 0 → ⊥
  term-size-nonzero (tm-type _) ()
  term-size-nonzero (tm-var _) ()
  term-size-nonzero (tm-pi _ _ _) ()
  term-size-nonzero (tm-lam _ _ _) ()
  term-size-nonzero (tm-let _ _ _ _) ()
  term-size-nonzero (tm-app _ _) ()
  term-size-nonzero (tm-data _ _ _) ()
  term-size-nonzero (tm-ctor _ _) ()
  term-size-nonzero (tm-case _ _ _) ()
  term-size-nonzero (tm-global _) ()
  term-size-nonzero tm-int_type ()
  term-size-nonzero (tm-int_lit _) ()
  term-size-nonzero (tm-nat_lit _) ()
  term-size-nonzero (tm-bounded_lit _) ()
  term-size-nonzero tm-float_type ()
  term-size-nonzero tm-float_lit ()
  term-size-nonzero tm-binary_type ()
  term-size-nonzero tm-atom_type ()
  term-size-nonzero (tm-atom_lit _) ()
  term-size-nonzero (tm-effect_type _) ()
  term-size-nonzero (tm-effect_pure _) ()
  term-size-nonzero (tm-effect_bind _ _) ()
  term-size-nonzero (tm-hole _) ()
  term-size-nonzero tm-absurd ()

  mutual
    ⇉η-diamond-n : ∀ n {t u₁ u₂} → term-size t ≤ n → t ⇉η u₁ → t ⇉η u₂ → Σ Term (λ w → (u₁ ⇉η w) × (u₂ ⇉η w))
    ⇉η-diamond-n zero {t} sz _ _ = ⊥-elim (term-size-nonzero t sz)
    ⇉η-diamond-n (suc _) _ p-type p-type = _ , (p-type , p-type)
    ⇉η-diamond-n (suc _) _ p-var p-var = _ , (p-var , p-var)
    ⇉η-diamond-n (suc n) sz (p-pi d₁ c₁) (p-pi d₂ c₂) =
      let dw , dw₁ , dw₂ = ⇉η-diamond-n n (≤-left (≤-suc-inv sz)) d₁ d₂
          cw , cw₁ , cw₂ = ⇉η-diamond-n n (≤-right (≤-suc-inv sz)) c₁ c₂
      in tm-pi _ dw cw , (p-pi dw₁ cw₁ , p-pi dw₂ cw₂)
    ⇉η-diamond-n (suc n) sz (p-lam d₁ b₁) (p-lam d₂ b₂) =
      let dw , dw₁ , dw₂ = ⇉η-diamond-n n (≤-left (≤-suc-inv sz)) d₁ d₂
          bw , bw₁ , bw₂ = ⇉η-diamond-n n (≤-right (≤-suc-inv sz)) b₁ b₂
      in tm-lam _ dw bw , (p-lam dw₁ bw₁ , p-lam dw₂ bw₂)
    ⇉η-diamond-n (suc n) sz (p-eta pf₁) q with eta-or-lam refl q
    ... | eol-eta pf₂ = ⇉η-diamond-n n (eta-body-≤ sz) pf₁ pf₂
    ... | eol-lam refl pf₂ =
      let w , w₁ , w₂ = ⇉η-diamond-n n (eta-body-≤ sz) pf₁ pf₂
      in w , (w₁ , p-eta w₂)
    ⇉η-diamond-n (suc n) sz (p-lam d₁ b₁) (p-eta pf₂) with eta-or-lam refl (p-lam d₁ b₁)
    ... | eol-eta pf₁ = ⇉η-diamond-n n (eta-body-≤ sz) pf₁ pf₂
    ... | eol-lam eq pf₁ =
      let w , w₁ , w₂ = ⇉η-diamond-n n (eta-body-≤ sz) pf₁ pf₂
      in w , (subst (_⇉η w) (sym eq) (p-eta w₁) , w₂)
    ⇉η-diamond-n (suc n) sz (p-let {ty = ty} {v = v} {b = b} ty₁ v₁ b₁) (p-let ty₂ v₂ b₂) =
      let tyw , tyw₁ , tyw₂ = ⇉η-diamond-n n (≤-left {term-size ty} {term-size v + term-size b} (≤-suc-inv sz)) ty₁ ty₂
          vw  , vw₁  , vw₂  = ⇉η-diamond-n n (≤-left {term-size v} {term-size b} (≤-right {term-size ty} {term-size v + term-size b} (≤-suc-inv sz))) v₁ v₂
          bw  , bw₁  , bw₂  = ⇉η-diamond-n n (≤-right {term-size v} {term-size b} (≤-right {term-size ty} {term-size v + term-size b} (≤-suc-inv sz))) b₁ b₂
      in tm-let _ tyw vw bw , (p-let tyw₁ vw₁ bw₁ , p-let tyw₂ vw₂ bw₂)
    ⇉η-diamond-n (suc n) sz (p-app f₁ a₁) (p-app f₂ a₂) =
      let fw , fw₁ , fw₂ = ⇉η-diamond-n n (≤-left (≤-suc-inv sz)) f₁ f₂
          aw , aw₁ , aw₂ = ⇉η-diamond-n n (≤-right (≤-suc-inv sz)) a₁ a₂
      in tm-app fw aw , (p-app fw₁ aw₁ , p-app fw₂ aw₂)
    ⇉η-diamond-n (suc n) sz (p-data ps₁ is₁) (p-data ps₂ is₂) =
      let psw , psw₁ , psw₂ = ⇉ηˡ-diamond-n n (≤-left (≤-suc-inv sz)) ps₁ ps₂
          isw , isw₁ , isw₂ = ⇉ηˡ-diamond-n n (≤-right (≤-suc-inv sz)) is₁ is₂
      in tm-data _ psw isw , (p-data psw₁ isw₁ , p-data psw₂ isw₂)
    ⇉η-diamond-n (suc n) sz (p-ctor as₁) (p-ctor as₂) =
      let asw , asw₁ , asw₂ = ⇉ηˡ-diamond-n n (≤-suc-inv sz) as₁ as₂
      in tm-ctor _ asw , (p-ctor asw₁ , p-ctor asw₂)
    ⇉η-diamond-n (suc n) sz (p-case {s = s} {m = m} {bs = bs} s₁ m₁ bs₁) (p-case s₂ m₂ bs₂) =
      let sw  , sw₁  , sw₂  = ⇉η-diamond-n n (≤-left {term-size s} {term-size m + brs-size bs} (≤-suc-inv sz)) s₁ s₂
          mw  , mw₁  , mw₂  = ⇉η-diamond-n n (≤-left {term-size m} {brs-size bs} (≤-right {term-size s} {term-size m + brs-size bs} (≤-suc-inv sz))) m₁ m₂
          bsw , bsw₁ , bsw₂ = ⇉ηᵇ-diamond-n n (≤-right {term-size m} {brs-size bs} (≤-right {term-size s} {term-size m + brs-size bs} (≤-suc-inv sz))) bs₁ bs₂
      in tm-case sw mw bsw , (p-case sw₁ mw₁ bsw₁ , p-case sw₂ mw₂ bsw₂)
    ⇉η-diamond-n (suc _) _ p-global p-global = _ , (p-global , p-global)
    ⇉η-diamond-n (suc _) _ p-int_type p-int_type = _ , (p-int_type , p-int_type)
    ⇉η-diamond-n (suc _) _ p-int_lit p-int_lit = _ , (p-int_lit , p-int_lit)
    ⇉η-diamond-n (suc _) _ p-nat_lit p-nat_lit = _ , (p-nat_lit , p-nat_lit)
    ⇉η-diamond-n (suc _) _ p-bounded_lit p-bounded_lit = _ , (p-bounded_lit , p-bounded_lit)
    ⇉η-diamond-n (suc _) _ p-float_type p-float_type = _ , (p-float_type , p-float_type)
    ⇉η-diamond-n (suc _) _ p-float_lit p-float_lit = _ , (p-float_lit , p-float_lit)
    ⇉η-diamond-n (suc _) _ p-binary_type p-binary_type = _ , (p-binary_type , p-binary_type)
    ⇉η-diamond-n (suc _) _ p-atom_type p-atom_type = _ , (p-atom_type , p-atom_type)
    ⇉η-diamond-n (suc _) _ p-atom_lit p-atom_lit = _ , (p-atom_lit , p-atom_lit)
    ⇉η-diamond-n (suc n) sz (p-effect_type t₁) (p-effect_type t₂) =
      let tw , tw₁ , tw₂ = ⇉η-diamond-n n (≤-suc-inv sz) t₁ t₂
      in tm-effect_type tw , (p-effect_type tw₁ , p-effect_type tw₂)
    ⇉η-diamond-n (suc n) sz (p-effect_pure t₁) (p-effect_pure t₂) =
      let tw , tw₁ , tw₂ = ⇉η-diamond-n n (≤-suc-inv sz) t₁ t₂
      in tm-effect_pure tw , (p-effect_pure tw₁ , p-effect_pure tw₂)
    ⇉η-diamond-n (suc n) sz (p-effect_bind e₁ k₁) (p-effect_bind e₂ k₂) =
      let ew , ew₁ , ew₂ = ⇉η-diamond-n n (≤-left (≤-suc-inv sz)) e₁ e₂
          kw , kw₁ , kw₂ = ⇉η-diamond-n n (≤-right (≤-suc-inv sz)) k₁ k₂
      in tm-effect_bind ew kw , (p-effect_bind ew₁ kw₁ , p-effect_bind ew₂ kw₂)
    ⇉η-diamond-n (suc _) _ p-hole p-hole = _ , (p-hole , p-hole)
    ⇉η-diamond-n (suc _) _ p-absurd p-absurd = _ , (p-absurd , p-absurd)

    ⇉ηˡ-diamond-n : ∀ n {ts us₁ us₂} → terms-size ts ≤ n → ts ⇉ηˡ us₁ → ts ⇉ηˡ us₂
      → Σ (List Term) (λ ws → (us₁ ⇉ηˡ ws) × (us₂ ⇉ηˡ ws))
    ⇉ηˡ-diamond-n _ _ pl[] pl[] = [] , (pl[] , pl[])
    ⇉ηˡ-diamond-n zero () (pl∷ _ _) _
    ⇉ηˡ-diamond-n (suc n) sz (pl∷ x₁ xs₁) (pl∷ x₂ xs₂) =
      let xw  , xw₁  , xw₂  = ⇉η-diamond-n n (≤-left (≤-suc-inv sz)) x₁ x₂
          xsw , xsw₁ , xsw₂ = ⇉ηˡ-diamond-n n (≤-right (≤-suc-inv sz)) xs₁ xs₂
      in (xw ∷ xsw) , (pl∷ xw₁ xsw₁ , pl∷ xw₂ xsw₂)

    ⇉ηᵇ-diamond-n : ∀ n {bs bs₁ bs₂} → brs-size bs ≤ n → bs ⇉ηᵇ bs₁ → bs ⇉ηᵇ bs₂
      → Σ (List Branch) (λ ws → (bs₁ ⇉ηᵇ ws) × (bs₂ ⇉ηᵇ ws))
    ⇉ηᵇ-diamond-n _ _ pb[] pb[] = [] , (pb[] , pb[])
    ⇉ηᵇ-diamond-n zero () (pb∷ _ _) _
    ⇉ηᵇ-diamond-n (suc n) sz (pb∷ b₁ bs₁) (pb∷ b₂ bs₂) =
      let bw  , bw₁  , bw₂  = ⇉η-diamond-n n (≤-left (≤-suc-inv sz)) b₁ b₂
          bsw , bsw₁ , bsw₂ = ⇉ηᵇ-diamond-n n (≤-right (≤-suc-inv sz)) bs₁ bs₂
      in ((_ , _ , bw) ∷ bsw) , (pb∷ bw₁ bsw₁ , pb∷ bw₂ bsw₂)

-- 1-Step Diamond Property for `_⇉η_`!
⇉η-diamond : ∀ {t u₁ u₂} → t ⇉η u₁ → t ⇉η u₂ → Σ Term (λ w → (u₁ ⇉η w) × (u₂ ⇉η w))
⇉η-diamond {t} = ⇉η-diamond-n (term-size t) ≤-refl

------------------------------------------------------------------------
-- 4. Multi-step `_⇉η*_`, Confluence, and Head/Pi Preservation
------------------------------------------------------------------------

data _⇉η*_ : Term → Term → Set where
  η*-refl : ∀ {t} → t ⇉η* t
  η*-step : ∀ {t u v} → t ⇉η u → u ⇉η* v → t ⇉η* v

η*-trans : ∀ {t u v} → t ⇉η* u → u ⇉η* v → t ⇉η* v
η*-trans η*-refl       q = q
η*-trans (η*-step p r) q = η*-step p (η*-trans r q)

η*-strip : ∀ {t u v} → t ⇉η u → t ⇉η* v → Σ Term (λ w → (u ⇉η* w) × (v ⇉η w))
η*-strip p η*-refl = _ , (η*-refl , p)
η*-strip p (η*-step q r) =
  let w₁ , pw₁ , qw₁ = ⇉η-diamond p q
      w₂ , w₁w₂ , vw₂ = η*-strip qw₁ r
  in w₂ , (η*-step pw₁ w₁w₂ , vw₂)

⇉η*-cr : ∀ {t u v} → t ⇉η* u → t ⇉η* v → Σ Term (λ w → (u ⇉η* w) × (v ⇉η* w))
⇉η*-cr η*-refl       q = _ , (q , η*-refl)
⇉η*-cr (η*-step p r) q =
  let w₁ , rw₁ , qw₁ = η*-strip p q
      w₂ , uw₂ , w₁w₂ = ⇉η*-cr r rw₁
  in w₂ , (uw₂ , η*-step qw₁ w₁w₂)

⇉η*-rename : ∀ ρ {t u} → t ⇉η* u → rename ρ t ⇉η* rename ρ u
⇉η*-rename _ η*-refl       = η*-refl
⇉η*-rename ρ (η*-step p r) = η*-step (⇉η-rename ρ p) (⇉η*-rename ρ r)

⇉η*-subst : ∀ σ {t u} → t ⇉η* u → substS σ t ⇉η* substS σ u
⇉η*-subst _ η*-refl       = η*-refl
⇉η*-subst σ (η*-step p r) = η*-step (⇉η-subst-both (λ _ → ⇉η-refl) p) (⇉η*-subst σ r)

-- Rigid type-head preservation under `_⇉η_` and `_⇉η*_`:
⇉η-preserves-head : ∀ {t u h} → HasTypeHead t h → t ⇉η u → HasTypeHead u h
⇉η-preserves-head ty-universe p-type            = ty-universe
⇉η-preserves-head ty-pi       (p-pi _ _)        = ty-pi
⇉η-preserves-head ty-data     (p-data _ _)      = ty-data
⇉η-preserves-head ty-int      p-int_type        = ty-int
⇉η-preserves-head ty-float    p-float_type      = ty-float
⇉η-preserves-head ty-binary   p-binary_type     = ty-binary
⇉η-preserves-head ty-atom     p-atom_type       = ty-atom
⇉η-preserves-head ty-effect   (p-effect_type _) = ty-effect

⇉η*-preserves-head : ∀ {t u h} → HasTypeHead t h → t ⇉η* u → HasTypeHead u h
⇉η*-preserves-head th η*-refl       = th
⇉η*-preserves-head th (η*-step p r) = ⇉η*-preserves-head (⇉η-preserves-head th p) r

expand-preserves-head : ∀ {t h} → HasTypeHead t h → HasTypeHead (expand t) h
expand-preserves-head ty-universe = ty-universe
expand-preserves-head ty-pi       = ty-pi
expand-preserves-head ty-data     = ty-data
expand-preserves-head ty-int      = ty-int
expand-preserves-head ty-float    = ty-float
expand-preserves-head ty-binary   = ty-binary
expand-preserves-head ty-atom     = ty-atom
expand-preserves-head ty-effect   = ty-effect

-- Π inversion under `_⇉η*_`:
⇉η*-pi-inv : ∀ {g d c w} → tm-pi g d c ⇉η* w
  → Σ Term (λ d′ → Σ Term (λ c′ → (w ≡ tm-pi g d′ c′) × (d ⇉η* d′) × (c ⇉η* c′)))
⇉η*-pi-inv η*-refl = _ , _ , (refl , (η*-refl , η*-refl))
⇉η*-pi-inv (η*-step (p-pi pd pc) rest) =
  let d′ , c′ , eq , dr , cr = ⇉η*-pi-inv rest
  in d′ , c′ , (eq , (η*-step pd dr , η*-step pc cr))

-- Congruence lifts for `_⇉η*_`:
η*-pi : ∀ {g d d′ c c′} → d ⇉η* d′ → c ⇉η* c′ → tm-pi g d c ⇉η* tm-pi g d′ c′
η*-pi η*-refl       η*-refl       = η*-refl
η*-pi η*-refl       (η*-step c r) = η*-step (p-pi ⇉η-refl c) (η*-pi η*-refl r)
η*-pi (η*-step d r) c             = η*-step (p-pi d ⇉η-refl) (η*-pi r c)

η*-app : ∀ {f f′ a a′} → f ⇉η* f′ → a ⇉η* a′ → tm-app f a ⇉η* tm-app f′ a′
η*-app η*-refl       η*-refl       = η*-refl
η*-app η*-refl       (η*-step a r) = η*-step (p-app ⇉η-refl a) (η*-app η*-refl r)
η*-app (η*-step f r) a             = η*-step (p-app f ⇉η-refl) (η*-app r a)

η*-effect_type : ∀ {t t′} → t ⇉η* t′ → tm-effect_type t ⇉η* tm-effect_type t′
η*-effect_type η*-refl       = η*-refl
η*-effect_type (η*-step p r) = η*-step (p-effect_type p) (η*-effect_type r)

η*-effect_pure : ∀ {t t′} → t ⇉η* t′ → tm-effect_pure t ⇉η* tm-effect_pure t′
η*-effect_pure η*-refl       = η*-refl
η*-effect_pure (η*-step p r) = η*-step (p-effect_pure p) (η*-effect_pure r)

η*-effect_bind : ∀ {e e′ k k′} → e ⇉η* e′ → k ⇉η* k′ → tm-effect_bind e k ⇉η* tm-effect_bind e′ k′
η*-effect_bind η*-refl       η*-refl       = η*-refl
η*-effect_bind η*-refl       (η*-step k r) = η*-step (p-effect_bind ⇉η-refl k) (η*-effect_bind η*-refl r)
η*-effect_bind (η*-step e r) k             = η*-step (p-effect_bind e ⇉η-refl) (η*-effect_bind r k)

------------------------------------------------------------------------
-- 5. Common-reduct η-conversion `_≈ηₘ_` and full `Conversion` instance!
------------------------------------------------------------------------

record _≈ηₘ_ (t u : Term) : Set where
  constructor common-η
  field
    reduct : Term
    left*  : expand t ⇉η* reduct
    right* : expand u ⇉η* reduct

open _≈ηₘ_ public

≈ηₘ-refl : ∀ {t} → t ≈ηₘ t
≈ηₘ-refl = common-η _ η*-refl η*-refl

≈ηₘ-sym : ∀ {t u} → t ≈ηₘ u → u ≈ηₘ t
≈ηₘ-sym (common-η w l r) = common-η w r l

≈ηₘ-trans : ∀ {t u v} → t ≈ηₘ u → u ≈ηₘ v → t ≈ηₘ v
≈ηₘ-trans (common-η w₁ l₁ r₁) (common-η w₂ l₂ r₂) =
  let w , p₁ , p₂ = ⇉η*-cr r₁ l₂
  in common-η w (η*-trans l₁ p₁) (η*-trans r₂ p₂)

-- THE OPEN FUNCTION η LAW IN THIS `Conversion` MODEL:
≈ηₘ-eta : ∀ {g d f} → tm-lam g d (tm-app (rename wk f) (tm-var 0)) ≈ηₘ f
≈ηₘ-eta {g} {d} {f} =
  common-η (expand f)
    (η*-step (subst (λ x → tm-lam g (expand d) (tm-app x (tm-var 0)) ⇉η expand f)
                    (sym (expand-rename wk f))
                    (p-eta ⇉η-refl))
             η*-refl)
    η*-refl

-- Pointwise list lifting for `≈ηₘ`:
private
  data _⇉ηˡ*_ : List Term → List Term → Set where
    pl*-refl : ∀ {ts} → ts ⇉ηˡ* ts
    pl*-step : ∀ {ts us vs} → ts ⇉ηˡ us → us ⇉ηˡ* vs → ts ⇉ηˡ* vs

  pl*-trans : ∀ {ts us vs} → ts ⇉ηˡ* us → us ⇉ηˡ* vs → ts ⇉ηˡ* vs
  pl*-trans pl*-refl       q = q
  pl*-trans (pl*-step p r) q = pl*-step p (pl*-trans r q)

  pl*-cons : ∀ {x x′ xs xs′} → x ⇉η* x′ → xs ⇉ηˡ* xs′ → (x ∷ xs) ⇉ηˡ* (x′ ∷ xs′)
  pl*-cons η*-refl       pl*-refl        = pl*-refl
  pl*-cons η*-refl       (pl*-step xs r) = pl*-step (pl∷ ⇉η-refl xs) (pl*-cons η*-refl r)
  pl*-cons (η*-step x r) xs              = pl*-step (pl∷ x ⇉ηˡ-refl) (pl*-cons r xs)

  all2-common : ∀ {ps ps′} → All2 _≈ηₘ_ ps ps′
    → Σ (List Term) (λ ws → (expandTerms ps ⇉ηˡ* ws) × (expandTerms ps′ ⇉ηˡ* ws))
  all2-common a2[] = [] , (pl*-refl , pl*-refl)
  all2-common (a2∷ (common-η w l r) rest) =
    let ws , ls , rs = all2-common rest
    in (w ∷ ws) , (pl*-cons l ls , pl*-cons r rs)

  η*-ctor : ∀ {n as as′} → as ⇉ηˡ* as′ → tm-ctor n as ⇉η* tm-ctor n as′
  η*-ctor pl*-refl       = η*-refl
  η*-ctor (pl*-step p r) = η*-step (p-ctor p) (η*-ctor r)

  η*-data : ∀ {n ps ps′ is is′} → ps ⇉ηˡ* ps′ → is ⇉ηˡ* is′ → tm-data n ps is ⇉η* tm-data n ps′ is′
  η*-data pl*-refl       pl*-refl       = η*-refl
  η*-data pl*-refl       (pl*-step i r) = η*-step (p-data ⇉ηˡ-refl i) (η*-data pl*-refl r)
  η*-data (pl*-step p r) i              = η*-step (p-data p ⇉ηˡ-refl) (η*-data r i)

  -- Substitution congruence for `_⇉η*_`:
  data _⇉ηᵇ*_ : List Branch → List Branch → Set where
    pb*-refl : ∀ {bs} → bs ⇉ηᵇ* bs
    pb*-step : ∀ {bs bs′ bs″} → bs ⇉ηᵇ bs′ → bs′ ⇉ηᵇ* bs″ → bs ⇉ηᵇ* bs″

  pb*-cons : ∀ {c ar b b′ bs bs′} → b ⇉η* b′ → bs ⇉ηᵇ* bs′ → ((c , ar , b) ∷ bs) ⇉ηᵇ* ((c , ar , b′) ∷ bs′)
  pb*-cons η*-refl       pb*-refl        = pb*-refl
  pb*-cons η*-refl       (pb*-step bs r) = pb*-step (pb∷ ⇉η-refl bs) (pb*-cons η*-refl r)
  pb*-cons (η*-step b r) bs              = pb*-step (pb∷ b ⇉ηᵇ-refl) (pb*-cons r bs)

  η*-lam : ∀ {g d d′ b b′} → d ⇉η* d′ → b ⇉η* b′ → tm-lam g d b ⇉η* tm-lam g d′ b′
  η*-lam η*-refl       η*-refl       = η*-refl
  η*-lam η*-refl       (η*-step b r) = η*-step (p-lam ⇉η-refl b) (η*-lam η*-refl r)
  η*-lam (η*-step d r) b             = η*-step (p-lam d ⇉η-refl) (η*-lam r b)

  η*-let : ∀ {g ty ty′ v v′ b b′} → ty ⇉η* ty′ → v ⇉η* v′ → b ⇉η* b′
         → tm-let g ty v b ⇉η* tm-let g ty′ v′ b′
  η*-let η*-refl        η*-refl       η*-refl       = η*-refl
  η*-let η*-refl        η*-refl       (η*-step b r) = η*-step (p-let ⇉η-refl ⇉η-refl b) (η*-let η*-refl η*-refl r)
  η*-let η*-refl        (η*-step v r) b             = η*-step (p-let ⇉η-refl v ⇉η-refl) (η*-let η*-refl r b)
  η*-let (η*-step ty r) v             b             = η*-step (p-let ty ⇉η-refl ⇉η-refl) (η*-let r v b)

  η*-case : ∀ {s s′ m m′ bs bs′} → s ⇉η* s′ → m ⇉η* m′ → bs ⇉ηᵇ* bs′
          → tm-case s m bs ⇉η* tm-case s′ m′ bs′
  η*-case η*-refl       η*-refl       pb*-refl        = η*-refl
  η*-case η*-refl       η*-refl       (pb*-step bs r) = η*-step (p-case ⇉η-refl ⇉η-refl bs) (η*-case η*-refl η*-refl r)
  η*-case η*-refl       (η*-step m r) bs              = η*-step (p-case ⇉η-refl m ⇉ηᵇ-refl) (η*-case η*-refl r bs)
  η*-case (η*-step s r) m             bs              = η*-step (p-case s ⇉η-refl ⇉ηᵇ-refl) (η*-case r m bs)

  extSub-≈ηₘ : ∀ {σ σ′} → (∀ k → σ k ≈ηₘ σ′ k) → ∀ k → extSub σ k ≈ηₘ extSub σ′ k
  extSub-≈ηₘ _ zero    = ≈ηₘ-refl
  extSub-≈ηₘ {σ} {σ′} h (suc k) with h k
  ... | common-η w l r =
    common-η (rename wk w)
      (subst (_⇉η* rename wk w) (sym (expand-rename wk (σ k))) (⇉η*-rename wk l))
      (subst (_⇉η* rename wk w) (sym (expand-rename wk (σ′ k))) (⇉η*-rename wk r))

  extSub^-≈ηₘ : ∀ n {σ σ′} → (∀ k → σ k ≈ηₘ σ′ k) → ∀ k → extSub^ n σ k ≈ηₘ extSub^ n σ′ k
  extSub^-≈ηₘ zero    h = h
  extSub^-≈ηₘ (suc n) h = extSub-≈ηₘ (extSub^-≈ηₘ n h)

  mutual
    subst-cong-≈ηₘ : ∀ {σ σ′} → (∀ k → σ k ≈ηₘ σ′ k) → ∀ t → substS σ t ≈ηₘ substS σ′ t
    subst-cong-≈ηₘ _ (tm-type _)          = ≈ηₘ-refl
    subst-cong-≈ηₘ h (tm-var k)           = h k
    subst-cong-≈ηₘ h (tm-pi g d c)        with subst-cong-≈ηₘ h d | subst-cong-≈ηₘ (extSub-≈ηₘ h) c
    ... | common-η dw dl dr | common-η cw cl cr = common-η (tm-pi g dw cw) (η*-pi dl cl) (η*-pi dr cr)
    subst-cong-≈ηₘ h (tm-lam g d b)       with subst-cong-≈ηₘ h d | subst-cong-≈ηₘ (extSub-≈ηₘ h) b
    ... | common-η dw dl dr | common-η bw bl br = common-η (tm-lam g dw bw) (η*-lam dl bl) (η*-lam dr br)
    subst-cong-≈ηₘ h (tm-let g ty v b)
      with subst-cong-≈ηₘ h ty | subst-cong-≈ηₘ h v | subst-cong-≈ηₘ (extSub-≈ηₘ h) b
    ... | common-η tyw tyl tyr | common-η vw vl vr | common-η bw bl br =
      common-η (tm-let g tyw vw bw) (η*-let tyl vl bl) (η*-let tyr vr br)
    subst-cong-≈ηₘ h (tm-app f a)         with subst-cong-≈ηₘ h f | subst-cong-≈ηₘ h a
    ... | common-η fw fl fr | common-η aw al ar = common-η (tm-app fw aw) (η*-app fl al) (η*-app fr ar)
    subst-cong-≈ηₘ h (tm-data nm ps is)   with subst-cong-list h ps | subst-cong-list h is
    ... | psw , psl , psr | isw , isl , isr = common-η (tm-data nm psw isw) (η*-data psl isl) (η*-data psr isr)
    subst-cong-≈ηₘ h (tm-ctor nm as)      with subst-cong-list h as
    ... | asw , asl , asr = common-η (tm-ctor nm asw) (η*-ctor asl) (η*-ctor asr)
    subst-cong-≈ηₘ h (tm-case s m bs)
      with subst-cong-≈ηₘ h s | subst-cong-≈ηₘ h m | subst-cong-brs h bs
    ... | common-η sw sl sr | common-η mw ml mr | bsw , bsl , bsr =
      common-η (tm-case sw mw bsw) (η*-case sl ml bsl) (η*-case sr mr bsr)
    subst-cong-≈ηₘ _ (tm-global _)        = ≈ηₘ-refl
    subst-cong-≈ηₘ _ tm-int_type          = ≈ηₘ-refl
    subst-cong-≈ηₘ _ (tm-int_lit _)       = ≈ηₘ-refl
    subst-cong-≈ηₘ _ (tm-nat_lit _)       = ≈ηₘ-refl
    subst-cong-≈ηₘ _ (tm-bounded_lit _)   = ≈ηₘ-refl
    subst-cong-≈ηₘ _ tm-float_type        = ≈ηₘ-refl
    subst-cong-≈ηₘ _ tm-float_lit         = ≈ηₘ-refl
    subst-cong-≈ηₘ _ tm-binary_type       = ≈ηₘ-refl
    subst-cong-≈ηₘ _ tm-atom_type         = ≈ηₘ-refl
    subst-cong-≈ηₘ _ (tm-atom_lit _)      = ≈ηₘ-refl
    subst-cong-≈ηₘ h (tm-effect_type t)   with subst-cong-≈ηₘ h t
    ... | common-η tw tl tr = common-η (tm-effect_type tw) (η*-effect_type tl) (η*-effect_type tr)
    subst-cong-≈ηₘ h (tm-effect_pure t)   with subst-cong-≈ηₘ h t
    ... | common-η tw tl tr = common-η (tm-effect_pure tw) (η*-effect_pure tl) (η*-effect_pure tr)
    subst-cong-≈ηₘ h (tm-effect_bind e k) with subst-cong-≈ηₘ h e | subst-cong-≈ηₘ h k
    ... | common-η ew el er | common-η kw kl kr =
      common-η (tm-effect_bind ew kw) (η*-effect_bind el kl) (η*-effect_bind er kr)
    subst-cong-≈ηₘ _ (tm-hole _)          = ≈ηₘ-refl
    subst-cong-≈ηₘ _ tm-absurd            = ≈ηₘ-refl

    subst-cong-list : ∀ {σ σ′} → (∀ k → σ k ≈ηₘ σ′ k) → ∀ ts
      → Σ (List Term) (λ ws → (expandTerms (substTermsS σ ts) ⇉ηˡ* ws) × (expandTerms (substTermsS σ′ ts) ⇉ηˡ* ws))
    subst-cong-list _ [] = [] , (pl*-refl , pl*-refl)
    subst-cong-list h (t ∷ ts) with subst-cong-≈ηₘ h t | subst-cong-list h ts
    ... | common-η w l r | ws , ls , rs = (w ∷ ws) , (pl*-cons l ls , pl*-cons r rs)

    subst-cong-brs : ∀ {σ σ′} → (∀ k → σ k ≈ηₘ σ′ k) → ∀ bs
      → Σ (List Branch) (λ ws → (expandBranches (substBranchesS σ bs) ⇉ηᵇ* ws) × (expandBranches (substBranchesS σ′ bs) ⇉ηᵇ* ws))
    subst-cong-brs _ [] = [] , (pb*-refl , pb*-refl)
    subst-cong-brs h ((c , ar , b) ∷ bs) with subst-cong-≈ηₘ (extSub^-≈ηₘ ar h) b | subst-cong-brs h bs
    ... | common-η w l r | ws , ls , rs = ((c , ar , w) ∷ ws) , (pb*-cons l ls , pb*-cons r rs)

-- FULL JOINT η-ENABLED `Conversion` INSTANCE!
eta-conversion : Conversion
eta-conversion = record
  { _≈_ = _≈ηₘ_
  ; ≈-refl = ≈ηₘ-refl
  ; ≈-sym = ≈ηₘ-sym
  ; ≈-trans = ≈ηₘ-trans
  ; ≈-pi = λ { (common-η dw dl dr) (common-η cw cl cr) →
               common-η (tm-pi _ dw cw) (η*-pi dl cl) (η*-pi dr cr) }
  ; ≈-app = λ { (common-η fw fl fr) (common-η aw al ar) →
                common-η (tm-app fw aw) (η*-app fl al) (η*-app fr ar) }
  ; ≈-data = λ ps is →
      let psw , psl , psr = all2-common ps
          isw , isl , isr = all2-common is
      in common-η (tm-data _ psw isw) (η*-data psl isl) (η*-data psr isr)
  ; ≈-ctor = λ as →
      let asw , asl , asr = all2-common as
      in common-η (tm-ctor _ asw) (η*-ctor asl) (η*-ctor asr)
  ; ≈-effect_type = λ { (common-η tw tl tr) → common-η (tm-effect_type tw) (η*-effect_type tl) (η*-effect_type tr) }
  ; ≈-effect_pure = λ { (common-η tw tl tr) → common-η (tm-effect_pure tw) (η*-effect_pure tl) (η*-effect_pure tr) }
  ; ≈-effect_bind = λ { (common-η ew el er) (common-η kw kl kr) →
                        common-η (tm-effect_bind ew kw) (η*-effect_bind el kl) (η*-effect_bind er kr) }
  ; ≈-rename = λ {t} {u} ρ (common-η w l r) →
      common-η (rename ρ w)
        (subst (_⇉η* rename ρ w) (sym (expand-rename ρ t)) (⇉η*-rename ρ l))
        (subst (_⇉η* rename ρ w) (sym (expand-rename ρ u)) (⇉η*-rename ρ r))
  ; ≈-subst = λ {t} {u} σ (common-η w l r) →
      common-η (substS (λ k → expand (σ k)) w)
        (subst (_⇉η* substS (λ k → expand (σ k)) w) (sym (expand-subst σ t)) (⇉η*-subst (λ k → expand (σ k)) l))
        (subst (_⇉η* substS (λ k → expand (σ k)) w) (sym (expand-subst σ u)) (⇉η*-subst (λ k → expand (σ k)) r))
  ; ≈-subst-cong = λ {t} h → subst-cong-≈ηₘ h t
  ; ≈-heads = λ th th′ (common-η _ l r) →
      type-head-unique (⇉η*-preserves-head (expand-preserves-head th) l)
                       (⇉η*-preserves-head (expand-preserves-head th′) r)
  ; ≈-pi-components = λ { (common-η _ l r) →
      let d₁ , c₁ , eq₁ , dl₁ , cl₁ = ⇉η*-pi-inv l
          d₂ , c₂ , eq₂ , dr₂ , cr₂ = ⇉η*-pi-inv r
      in pi-join eq₁ eq₂ dl₁ cl₁ dr₂ cr₂ }
  ; ≈-nat-zero = common-η _ η*-refl η*-refl
  ; ≈-nat-suc = common-η _ η*-refl η*-refl
  ; ≈-bounded-zero = common-η _ η*-refl η*-refl
  ; ≈-bounded-suc = common-η _ η*-refl η*-refl
  }
  where
    pi-join : ∀ {g₁ g₂ d₁ d₂ d₁′ d₂′ c₁ c₂ c₁′ c₂′ w}
      → w ≡ tm-pi g₁ d₁′ c₁′ → w ≡ tm-pi g₂ d₂′ c₂′
      → expand d₁ ⇉η* d₁′ → expand c₁ ⇉η* c₁′
      → expand d₂ ⇉η* d₂′ → expand c₂ ⇉η* c₂′
      → g₁ ≡ g₂ × (d₁ ≈ηₘ d₂) × (c₁ ≈ηₘ c₂)
    pi-join refl refl dl cl dr cr = refl , (common-η _ dl dr , common-η _ cl cr)
