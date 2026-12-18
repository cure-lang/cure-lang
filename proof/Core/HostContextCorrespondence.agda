------------------------------------------------------------------------
-- M3 (Host Context Correspondence):
--
-- Pure functional transcription of `lib/cure/core/context.ex`
-- (`empty/1`, `extend/3`, `extend_def/3`, `lookup/2`, `grade/2`,
-- `env/1`, `neutral_env/1`) and universal correspondence with
-- `Core.ClosureContext.Store`:
--
--   1. `ContextRel hc sc` relates the unindexed list-based Elixir
--      `HostContext` to the length-indexed `Core.ClosureContext.Store`.
--   2. `empty-corresponds`, `extend-corresponds`, and
--      `extend-def-corresponds` prove every context operation preserves
--      `ContextRel` and the immutable signature.
--   3. `lookup-corresponds` and `grade-corresponds` prove in-bounds
--      `Enum.at` lookup matches `Vec.lookup` at every de Bruijn index;
--      `lookup-oob-nothing` proves out-of-bounds indices return `nothing`.
--   4. `opaque-only-is-neutral-env` proves the docstring invariant of
--      `Context.env/1` (`context.ex:102-104`): any context built purely
--      via `extend` has `host-env hc ≡ host-neutral-env (host-length hc)`.
--   5. `host-defined-survives-extend` proves `extend_def` values survive
--      subsequent `extend` calls intact rather than turning into neutrals.
------------------------------------------------------------------------
module Core.HostContextCorrespondence where

open import Data.Fin using (Fin; zero; suc; toℕ)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Vec as V using (Vec; []; _∷_; toList)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

open import Core.Grade using (Grade; unrestricted)
import Core.ClosureEval as E
import Core.ClosureContext as CC

------------------------------------------------------------------------
-- 1. Pure functional model of `Cure.Core.Context` (`lib/cure/core/context.ex`)
------------------------------------------------------------------------

record HostContext (Sig : Set) : Set where
  constructor host-context
  field
    hc-types     : List E.Value
    hc-grades    : List Grade
    hc-env       : List E.Value
    hc-length    : ℕ
    hc-signature : Sig

open HostContext public

-- `Enum.at/2` on a non-negative de Bruijn index.
list-at : ∀ {A : Set} → List A → ℕ → Maybe A
list-at []       _       = nothing
list-at (x ∷ _)  zero    = just x
list-at (_ ∷ xs) (suc k) = list-at xs k

host-empty : ∀ {Sig : Set} → Sig → HostContext Sig
host-empty sig = host-context [] [] [] 0 sig

host-extend : ∀ {Sig : Set} → HostContext Sig → E.Value → Grade → HostContext Sig
host-extend hc ty g =
  host-context
    (ty ∷ hc-types hc)
    (g ∷ hc-grades hc)
    (E.v-neutral (E.n-var (hc-length hc)) ∷ hc-env hc)
    (suc (hc-length hc))
    (hc-signature hc)

host-extend-def : ∀ {Sig : Set} → HostContext Sig → E.Value → E.Value → HostContext Sig
host-extend-def hc ty val =
  host-context
    (ty ∷ hc-types hc)
    (unrestricted ∷ hc-grades hc)
    (val ∷ hc-env hc)
    (suc (hc-length hc))
    (hc-signature hc)

host-lookup : ∀ {Sig : Set} → HostContext Sig → ℕ → Maybe E.Value
host-lookup hc k = list-at (hc-types hc) k

host-grade : ∀ {Sig : Set} → HostContext Sig → ℕ → Maybe Grade
host-grade hc k = list-at (hc-grades hc) k

-- `Context.neutral_env/1`: `[vneutral (nvar (n-1)), ..., vneutral (nvar 0)]`.
host-neutral-env : ℕ → List E.Value
host-neutral-env zero    = []
host-neutral-env (suc n) = E.v-neutral (E.n-var n) ∷ host-neutral-env n

------------------------------------------------------------------------
-- 2. Representation relation with `Core.ClosureContext.Store`
------------------------------------------------------------------------

record ContextRel {Sig : Set} {sig : Sig} {n : ℕ}
                  (hc : HostContext Sig) (sc : CC.Store sig n) : Set where
  constructor context-rel
  field
    sig-eq    : hc-signature hc ≡ sig
    len-eq    : hc-length hc ≡ n
    types-eq  : hc-types hc ≡ toList (CC.types sc)
    grades-eq : hc-grades hc ≡ toList (CC.grades sc)
    env-eq    : hc-env hc ≡ toList (CC.environment sc)

open ContextRel public

------------------------------------------------------------------------
-- 3. Operation & lookup correspondence theorems
------------------------------------------------------------------------

empty-corresponds : ∀ {Sig : Set} (sig : Sig)
  → ContextRel (host-empty sig) (CC.empty sig)
empty-corresponds _ = context-rel refl refl refl refl refl

extend-corresponds :
    ∀ {Sig : Set} {sig : Sig} {n : ℕ}
      {hc : HostContext Sig} {sc : CC.Store sig n}
      (ty : E.Value) (g : Grade)
  → ContextRel hc sc
  → ContextRel (host-extend hc ty g) (CC.extend-opaque sc ty g)
extend-corresponds {hc = hc} ty g (context-rel se le te ge ee) =
  context-rel se (cong suc le) (cong (ty ∷_) te) (cong (g ∷_) ge)
    (trans (cong (λ k → E.v-neutral (E.n-var k) ∷ hc-env hc) le)
           (cong (E.v-neutral (E.n-var _) ∷_) ee))

extend-def-corresponds :
    ∀ {Sig : Set} {sig : Sig} {n : ℕ}
      {hc : HostContext Sig} {sc : CC.Store sig n}
      (ty val : E.Value)
  → ContextRel hc sc
  → ContextRel (host-extend-def hc ty val) (CC.defined sc ty val)
extend-def-corresponds ty val (context-rel se le te ge ee) =
  context-rel se (cong suc le) (cong (ty ∷_) te) (cong (unrestricted ∷_) ge)
    (cong (val ∷_) ee)

private
  list-at-toList : ∀ {A : Set} {n : ℕ} (v : Vec A n) (i : Fin n)
    → list-at (toList v) (toℕ i) ≡ just (V.lookup v i)
  list-at-toList (x ∷ _)  zero    = refl
  list-at-toList (_ ∷ xs) (suc i) = list-at-toList xs i

  list-at-toList-oob : ∀ {A : Set} {n : ℕ} (v : Vec A n) (k : ℕ)
    → n ≤ k → list-at (toList v) k ≡ nothing
  list-at-toList-oob []       _       _       = refl
  list-at-toList-oob (_ ∷ xs) (suc k) (s≤s p) = list-at-toList-oob xs k p

lookup-corresponds :
    ∀ {Sig : Set} {sig : Sig} {n : ℕ}
      {hc : HostContext Sig} {sc : CC.Store sig n}
  → ContextRel hc sc
  → (i : Fin n)
  → host-lookup hc (toℕ i) ≡ just (V.lookup (CC.types sc) i)
lookup-corresponds {hc = hc} {sc = sc} rel i =
  trans (cong (λ xs → list-at xs (toℕ i)) (types-eq rel))
        (list-at-toList (CC.types sc) i)

grade-corresponds :
    ∀ {Sig : Set} {sig : Sig} {n : ℕ}
      {hc : HostContext Sig} {sc : CC.Store sig n}
  → ContextRel hc sc
  → (i : Fin n)
  → host-grade hc (toℕ i) ≡ just (V.lookup (CC.grades sc) i)
grade-corresponds {hc = hc} {sc = sc} rel i =
  trans (cong (λ xs → list-at xs (toℕ i)) (grades-eq rel))
        (list-at-toList (CC.grades sc) i)

lookup-oob-nothing :
    ∀ {Sig : Set} {sig : Sig} {n : ℕ}
      {hc : HostContext Sig} {sc : CC.Store sig n}
  → ContextRel hc sc
  → ∀ k → n ≤ k → host-lookup hc k ≡ nothing
lookup-oob-nothing {sc = sc} rel k oob =
  trans (cong (λ xs → list-at xs k) (types-eq rel))
        (list-at-toList-oob (CC.types sc) k oob)

------------------------------------------------------------------------
-- 4. Opaque-only neutral-env invariant & defined-local preservation
------------------------------------------------------------------------

data OpaqueBuilt {Sig : Set} (sig : Sig) : HostContext Sig → Set where
  ob-empty  : OpaqueBuilt sig (host-empty sig)
  ob-extend : ∀ {hc ty g}
    → OpaqueBuilt sig hc
    → OpaqueBuilt sig (host-extend hc ty g)

-- Matches `lib/cure/core/context.ex:102-104`: any context built purely
-- via `extend/3` has `hc-env hc ≡ host-neutral-env (hc-length hc)`.
opaque-only-is-neutral-env :
    ∀ {Sig : Set} {sig : Sig} {hc : HostContext Sig}
  → OpaqueBuilt sig hc
  → hc-env hc ≡ host-neutral-env (hc-length hc)
opaque-only-is-neutral-env ob-empty = refl
opaque-only-is-neutral-env (ob-extend {hc = hc} p) =
  cong (E.v-neutral (E.n-var (hc-length hc)) ∷_) (opaque-only-is-neutral-env p)

-- Defined locals survive subsequent opaque extensions intact.
host-defined-survives-extend :
    ∀ {Sig : Set} (hc : HostContext Sig) (def-ty def-val next-ty : E.Value) (g : Grade)
  → list-at (hc-env (host-extend (host-extend-def hc def-ty def-val) next-ty g)) 1 ≡ just def-val
host-defined-survives-extend _ _ _ _ _ = refl
