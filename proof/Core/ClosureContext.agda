------------------------------------------------------------------------
-- M3: Closure-valued semantic contexts and defined locals.
-- Generalizes Core.FlatContext from flat values to admitted closures,
-- constructors, canonical data types, and residual cases (Core.ClosureEval).
-- Every stored value carries BOTH ValueScoped and Denotes so weakening
-- across later binders preserves captured bodies and defined values
-- without replacing them by invented fresh neutrals.
------------------------------------------------------------------------
module Core.ClosureContext where

open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Data.List using (List; []; _∷_)
open import Data.Nat using (ℕ; zero; suc; _<_; _∸_)
import Data.Nat.Properties as Nat
import Data.Vec as V
import Data.Fin as Fin
open import Data.Vec using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; subst)
open import Core.Syntax using (Term; tm-var; rename; wk)
open import Core.Grade using (Grade; unrestricted)
open import Core.Typing using (Ctx; ⟨⟩; _▷_; extend; renameCtx; lookup)
import Core.ClosureEval as E
import Core.ClosureScope as S
import Core.FlatContext as Flat
import Proof.ClosureEvaluation as M
import Proof.ClosureWeakening as W

-- An admitted semantic value at depth `d` carries both structural scope
-- (including captured closure/motive/branch syntax) and its denotation.
record Admitted (depth : ℕ) (value : E.Value) (term : Term) : Set where
  constructor admitted
  field
    scoped : S.ValueScoped depth value
    denotes : M.Denotes depth value term
open Admitted public

weaken : ∀ {d v t} → Admitted d v t → Admitted (suc d) v (rename wk t)
weaken (admitted sc dn) = admitted (S.raise-value sc) (W.value sc dn)

fresh : ∀ n → Admitted (suc n) (E.v-neutral (E.n-var n)) (tm-var 0)
fresh n = admitted
  (S.s-neutral (S.s-var (Nat.n<1+n n)))
  (M.d-neutral (subst (M.Neutrals (suc n) (E.n-var n))
    (cong tm-var (Nat.n∸n≡0 n))
    (M.d-var (Nat.n<1+n n))))

embed-flat-scoped : ∀ {d v t} → Flat.Reads d v t → S.ValueScoped d (M.embed-flat v)
embed-flat-scoped Flat.q-sort = S.s-type
embed-flat-scoped Flat.q-atom-type = S.s-atom-type
embed-flat-scoped Flat.q-atom = S.s-atom
embed-flat-scoped (Flat.q-neutral inside) = S.s-neutral (S.s-var inside)

embed-flat : ∀ {d v t} → Flat.Reads d v t → Admitted d (M.embed-flat v) t
embed-flat read = admitted (embed-flat-scoped read) (M.flat-denotation read)

data AdmittedVec (depth : ℕ) : ∀ {n} → Vec E.Value n → Vec Term n → Set where
  a[] : AdmittedVec depth [] []
  a∷ : ∀ {n v t} {vs : Vec E.Value n} {ts}
    → Admitted depth v t → AdmittedVec depth vs ts → AdmittedVec depth (v ∷ vs) (t ∷ ts)

weaken-vec : ∀ {d n} {vs : Vec E.Value n} {ts} → AdmittedVec d vs ts
  → AdmittedVec (suc d) vs (V.map (rename wk) ts)
weaken-vec a[] = a[]
weaken-vec (a∷ head rest) = a∷ (weaken head) (weaken-vec rest)

admitted-lookup : ∀ {d n} {vs : Vec E.Value n} {ts} → AdmittedVec d vs ts
  → (i : Fin.Fin n) → Admitted d (V.lookup vs i) (V.lookup ts i)
admitted-lookup (a∷ head rest) Fin.zero = head
admitted-lookup (a∷ head rest) (Fin.suc i) = admitted-lookup rest i

to-scoped : ∀ {d n} {vs : Vec E.Value n} {ts} → AdmittedVec d vs ts
  → S.EnvironmentScoped d (V.toList vs)
to-scoped a[] = S.s[]
to-scoped (a∷ head rest) = S.s∷ (scoped head) (to-scoped rest)

to-environments : ∀ {d n} {vs : Vec E.Value n} {ts} → AdmittedVec d vs ts
  → M.Environments d (V.toList vs) (V.toList ts)
to-environments a[] = M.d[]
to-environments (a∷ head rest) = M.d∷ (denotes head) (to-environments rest)

-- Signature is a fixed immutable parameter; all operations preserve it.
record Store {Sig : Set} (signature : Sig) (size : ℕ) : Set where
  constructor store
  field
    types : Vec E.Value size
    grades : Vec Grade size
    environment : Vec E.Value size
open Store public

empty : ∀ {Sig : Set} (signature : Sig) → Store signature 0
empty signature = store [] [] []

extend-opaque : ∀ {Sig : Set} {signature : Sig} {n}
  → Store signature n → E.Value → Grade → Store signature (suc n)
extend-opaque {n = n} ctx ty grade =
  store (ty ∷ types ctx) (grade ∷ grades ctx) (E.v-neutral (E.n-var n) ∷ environment ctx)

defined : ∀ {Sig : Set} {signature : Sig} {n}
  → Store signature n → E.Value → E.Value → Store signature (suc n)
defined ctx ty value =
  store (ty ∷ types ctx) (unrestricted ∷ grades ctx) (value ∷ environment ctx)

-- Defined locals survive subsequent opaque extensions intact:
-- slot 1 holds the exact original semantic value, never a fresh neutral.
defined-survives-opaque : ∀ {Sig : Set} {signature : Sig} {n}
  (ctx : Store signature n) (def-ty def-val next-ty : E.Value) (g : Grade)
  → V.lookup (environment (extend-opaque (defined ctx def-ty def-val) next-ty g)) (Fin.suc Fin.zero)
    ≡ def-val
defined-survives-opaque ctx def-ty def-val next-ty g = refl

data Built {Sig : Set} {signature : Sig} : ∀ {n} → Store signature n → Ctx n → Set where
  b-empty : Built (empty signature) ⟨⟩
  b-opaque : ∀ {n} {ctx : Store signature n} {Γ ty T} → Built ctx Γ
    → Admitted n ty T → (grade : Grade)
    → Built (extend-opaque ctx ty grade) (extend Γ T)
  b-defined : ∀ {n} {ctx : Store signature n} {Γ ty T value term} → Built ctx Γ
    → Admitted n ty T → Admitted n value term
    → Built (defined ctx ty value) (extend Γ T)

weaken-types : ∀ {d n} (Γ : Ctx n) {vs} → AdmittedVec d vs (Flat.context-types Γ)
  → AdmittedVec (suc d) vs (Flat.context-types (renameCtx wk Γ))
weaken-types ⟨⟩ a[] = a[]
weaken-types (Γ ▷ T) (a∷ head rest) = a∷ (weaken head) (weaken-types Γ rest)

type-view : ∀ {Sig : Set} {signature : Sig} {n} {ctx : Store signature n} {Γ}
  → Built ctx Γ → AdmittedVec n (types ctx) (Flat.context-types Γ)
type-view b-empty = a[]
type-view (b-opaque {Γ = Γ} built ty grade) = a∷ (weaken ty) (weaken-types Γ (type-view built))
type-view (b-defined {Γ = Γ} built ty value) = a∷ (weaken ty) (weaken-types Γ (type-view built))

environment-terms : ∀ {Sig : Set} {signature : Sig} {n} {ctx : Store signature n} {Γ}
  → Built ctx Γ → Vec Term n
environment-terms b-empty = []
environment-terms (b-opaque built ty grade) =
  tm-var 0 ∷ V.map (rename wk) (environment-terms built)
environment-terms (b-defined {term = term} built ty value) =
  rename wk term ∷ V.map (rename wk) (environment-terms built)

environment-view : ∀ {Sig : Set} {signature : Sig} {n} {ctx : Store signature n} {Γ}
  → (built : Built ctx Γ) → AdmittedVec n (environment ctx) (environment-terms built)
environment-view b-empty = a[]
environment-view (b-opaque {n = n} built ty grade) =
  a∷ (fresh n) (weaken-vec (environment-view built))
environment-view (b-defined built ty value) =
  a∷ (weaken value) (weaken-vec (environment-view built))

environment-scoped : ∀ {Sig : Set} {signature : Sig} {n} {ctx : Store signature n} {Γ}
  → (built : Built ctx Γ) → S.EnvironmentScoped n (V.toList (environment ctx))
environment-scoped built = to-scoped (environment-view built)

environment-denotes : ∀ {Sig : Set} {signature : Sig} {n} {ctx : Store signature n} {Γ}
  → (built : Built ctx Γ)
  → M.Environments n (V.toList (environment ctx)) (V.toList (environment-terms built))
environment-denotes built = to-environments (environment-view built)

lookup-view : ∀ {Sig : Set} {signature : Sig} {n} {ctx : Store signature n} {Γ}
  → Built ctx Γ → (i : Fin.Fin n) → Admitted n (V.lookup (types ctx) i) (lookup Γ i)
lookup-view {Γ = Γ} built i =
  subst (Admitted _ _) (Flat.native-lookup Γ i) (admitted-lookup (type-view built) i)

OpaqueOnly : ∀ {Sig : Set} {signature : Sig} {n} {ctx : Store signature n} {Γ} → Built ctx Γ → Set
OpaqueOnly b-empty = ⊤
OpaqueOnly (b-opaque built ty grade) = OpaqueOnly built
OpaqueOnly (b-defined built ty value) = ⊥

opaque-identity : ∀ {Sig : Set} {signature : Sig} {n} {ctx : Store signature n} {Γ}
  → (built : Built ctx Γ) → OpaqueOnly built → environment-terms built ≡ Flat.identity-terms n
opaque-identity b-empty opaque-only = refl
opaque-identity (b-opaque built ty grade) opaque-only =
  cong (tm-var 0 ∷_) (cong (V.map (rename wk)) (opaque-identity built opaque-only))
opaque-identity (b-defined built ty value) ()
