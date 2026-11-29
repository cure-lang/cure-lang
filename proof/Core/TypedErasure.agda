------------------------------------------------------------------------
-- M8/M9: Typed relevance filtering & erased runtime Core simulation.
--
-- Defines:
--   1. Grade-filtered survivor spines (`erase-spine`, M8) using
--      `Core.Grade.present?` (preserving `:unrestricted`, `:linear`,
--      and `:affine`, dropping only `:erased`).
--   2. The erased runtime Core AST (`ErasedTerm`), runtime values
--      (`ErasedVal`), and fuel-indexed big-step evaluator (`eval-erased`).
--   3. The erasure translation (`erase-term`) with administrative
--      `let x = v in x` collapse (matching `lib/cure/elab/erase.ex:53-65`).
--   4. Fuel monotonicity (`eval-erased-mono`) and the M9 forward
--      simulation theorem (`erase-simulates`): every finite evaluation
--      of a runtime-fragment Core term in `Core.FuelValueEval` simulates
--      directly to the erased value under `eval-erased`.
--   5. Constructive negative controls: holes are rejected from the
--      runtime fragment (`hole-not-runtime`), `:erased` fields are
--      dropped (`erased-grade-dropped`), and `:linear`/`:affine` fields
--      survive (`linear-grade-preserved`, `affine-grade-preserved`).
--
-- No new postulate, hole, or checking override is introduced.
------------------------------------------------------------------------
module Core.TypedErasure where

open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_; reverse; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as Nat
open import Data.Product using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.String.Properties using (_≟_)
open import Data.Unit using (⊤; tt)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)

open import Core.Grade using (Grade; erased; linear; affine; unrestricted; present?)
open import Core.Syntax using (Name; Term; Branch; tm-var; tm-atom_lit; tm-lam; tm-let;
  tm-app; tm-ctor; tm-case; tm-hole)
open import Core.Reduction using (findBranch)
import Core.ClosureEval as CE
import Core.FuelValueEval as FV
open import Core.FailureImpossibility using (done≠stop)

------------------------------------------------------------------------
-- 1. M8: Grade-filtered survivor spines (`present?` preserves linear,
--    affine, and unrestricted; drops only erased).
------------------------------------------------------------------------

filter-present : ∀ {A : Set} → List Grade → List A → List A
filter-present [] xs = xs
filter-present (_ ∷ _) [] = []
filter-present (g ∷ gs) (x ∷ xs) with present? g
... | true  = x ∷ filter-present gs xs
... | false = filter-present gs xs

erased-grade-dropped : ∀ {A : Set} (x : A) → filter-present (erased ∷ []) (x ∷ []) ≡ []
erased-grade-dropped x = refl

linear-grade-preserved : ∀ {A : Set} (x : A) → filter-present (linear ∷ []) (x ∷ []) ≡ x ∷ []
linear-grade-preserved x = refl

affine-grade-preserved : ∀ {A : Set} (x : A) → filter-present (affine ∷ []) (x ∷ []) ≡ x ∷ []
affine-grade-preserved x = refl

unrestricted-grade-preserved : ∀ {A : Set} (x : A) → filter-present (unrestricted ∷ []) (x ∷ []) ≡ x ∷ []
unrestricted-grade-preserved x = refl

------------------------------------------------------------------------
-- 2. M9: Erased runtime Core AST & values.
------------------------------------------------------------------------

mutual
  data ErasedTerm : Set where
    e-var  : ℕ → ErasedTerm
    e-atom : Name → ErasedTerm
    e-lam  : ErasedTerm → ErasedTerm
    e-let  : ErasedTerm → ErasedTerm → ErasedTerm
    e-app  : ErasedTerm → ErasedTerm → ErasedTerm
    e-ctor : Name → List ErasedTerm → ErasedTerm
    e-case : ErasedTerm → List ErasedBranch → ErasedTerm

  ErasedBranch : Set
  ErasedBranch = Name × ℕ × ErasedTerm

data ErasedVal : Set where
  ev-atom : Name → ErasedVal
  ev-lam  : List ErasedVal → ErasedTerm → ErasedVal
  ev-ctor : Name → List ErasedVal → ErasedVal

data ErasedFailure : Set where
  ef-exhausted       : ErasedFailure
  ef-unbound         : ErasedFailure
  ef-non-function    : ErasedFailure
  ef-missing-branch  : ErasedFailure
  ef-arity-mismatch  : ErasedFailure
  ef-non-constructor : ErasedFailure

data EResult (A : Set) : Set where
  edone : A → EResult A
  estop : ErasedFailure → EResult A

edone-inj : ∀ {A : Set} {x y : A} → edone x ≡ edone y → x ≡ y
edone-inj refl = refl

edone≠estop : ∀ {A : Set} {x : A} {f : ErasedFailure} → edone x ≡ estop f → ⊥
edone≠estop ()

------------------------------------------------------------------------
-- 3. Erased lookup, branch lookup, and fuel-indexed evaluator.
------------------------------------------------------------------------

elookup : List ErasedVal → ℕ → Maybe ErasedVal
elookup [] _ = nothing
elookup (v ∷ _) zero = just v
elookup (_ ∷ vs) (suc k) = elookup vs k

find-ebranch : Name → List ErasedBranch → Maybe ErasedBranch
find-ebranch _ [] = nothing
find-ebranch cn ((c , ar , b) ∷ rest) with cn ≟ c
... | yes _ = just (c , ar , b)
... | no _  = find-ebranch cn rest

mutual
  eval-erased : ℕ → List ErasedVal → ErasedTerm → EResult ErasedVal
  eval-erased zero env term = estop ef-exhausted
  eval-erased (suc fuel) env (e-var k) with elookup env k
  ... | nothing = estop ef-unbound
  ... | just v  = edone v
  eval-erased (suc fuel) env (e-atom a) = edone (ev-atom a)
  eval-erased (suc fuel) env (e-lam body) = edone (ev-lam env body)
  eval-erased (suc fuel) env (e-let val body) with eval-erased fuel env val
  ... | estop f = estop f
  ... | edone v = eval-erased fuel (v ∷ env) body
  eval-erased (suc fuel) env (e-app fn arg) with eval-erased fuel env fn
  ... | estop f = estop f
  ... | edone vf with eval-erased fuel env arg
  ... | estop f = estop f
  ... | edone va = apply-erased fuel vf va
  eval-erased (suc fuel) env (e-ctor cname args) with spine-erased fuel env args
  ... | estop f = estop f
  ... | edone vs = edone (ev-ctor cname vs)
  eval-erased (suc fuel) env (e-case scrut brs) with eval-erased fuel env scrut
  ... | estop f = estop f
  ... | edone sv = case-erased fuel env brs sv

  apply-erased : ℕ → ErasedVal → ErasedVal → EResult ErasedVal
  apply-erased zero _ _ = estop ef-exhausted
  apply-erased (suc fuel) (ev-lam cenv body) arg = eval-erased fuel (arg ∷ cenv) body
  apply-erased (suc fuel) _ _ = estop ef-non-function

  spine-erased : ℕ → List ErasedVal → List ErasedTerm → EResult (List ErasedVal)
  spine-erased zero _ _ = estop ef-exhausted
  spine-erased (suc fuel) env [] = edone []
  spine-erased (suc fuel) env (t ∷ ts) with eval-erased fuel env t
  ... | estop f = estop f
  ... | edone v with spine-erased fuel env ts
  ... | estop f = estop f
  ... | edone vs = edone (v ∷ vs)

  case-erased : ℕ → List ErasedVal → List ErasedBranch → ErasedVal → EResult ErasedVal
  case-erased zero _ _ _ = estop ef-exhausted
  case-erased (suc fuel) env brs (ev-ctor cname vs) with find-ebranch cname brs
  ... | nothing = estop ef-missing-branch
  ... | just (cn , ar , body) with cname ≟ cn
  ... | no _ = estop ef-missing-branch
  ... | yes refl with length vs Nat.≟ ar
  ... | no _ = estop ef-arity-mismatch
  ... | yes _ = eval-erased fuel (reverse vs ++ env) body
  case-erased (suc fuel) _ _ _ = estop ef-non-constructor

------------------------------------------------------------------------
-- 4. Fuel monotonicity of `eval-erased`.
------------------------------------------------------------------------

mutual
  eval-erased-mono : ∀ {f₁ f₂} → f₁ ≤ f₂ → ∀ env term v
    → eval-erased f₁ env term ≡ edone v
    → eval-erased f₂ env term ≡ edone v
  eval-erased-mono z≤n env term v eq = ⊥-elim (edone≠estop (sym eq))
  eval-erased-mono (s≤s le) env (e-var k) v eq = eq
  eval-erased-mono (s≤s le) env (e-atom a) v eq = eq
  eval-erased-mono (s≤s le) env (e-lam body) v eq = eq
  eval-erased-mono {suc f₁} {suc f₂} (s≤s le) env (e-let val body) v eq
    with eval-erased f₁ env val in ev1
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone av rewrite eval-erased-mono le env val av ev1 =
    eval-erased-mono le (av ∷ env) body v eq
  eval-erased-mono {suc f₁} {suc f₂} (s≤s le) env (e-app fn arg) v eq
    with eval-erased f₁ env fn in ef1
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone vf with eval-erased f₁ env arg in ea1
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone va
    rewrite eval-erased-mono le env fn vf ef1
          | eval-erased-mono le env arg va ea1 =
    apply-erased-mono le vf va v eq
  eval-erased-mono {suc f₁} {suc f₂} (s≤s le) env (e-ctor cname args) v eq
    with spine-erased f₁ env args in es1
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone vs rewrite spine-erased-mono le env args vs es1 = eq
  eval-erased-mono {suc f₁} {suc f₂} (s≤s le) env (e-case scrut brs) v eq
    with eval-erased f₁ env scrut in esc1
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone sv rewrite eval-erased-mono le env scrut sv esc1 =
    case-erased-mono le env brs sv v eq

  apply-erased-mono : ∀ {f₁ f₂} → f₁ ≤ f₂ → ∀ vf va v
    → apply-erased f₁ vf va ≡ edone v
    → apply-erased f₂ vf va ≡ edone v
  apply-erased-mono z≤n _ _ _ eq = ⊥-elim (edone≠estop (sym eq))
  apply-erased-mono (s≤s le) (ev-lam cenv body) va v eq =
    eval-erased-mono le (va ∷ cenv) body v eq
  apply-erased-mono (s≤s le) (ev-atom _) _ _ eq = ⊥-elim (edone≠estop (sym eq))
  apply-erased-mono (s≤s le) (ev-ctor _ _) _ _ eq = ⊥-elim (edone≠estop (sym eq))

  spine-erased-mono : ∀ {f₁ f₂} → f₁ ≤ f₂ → ∀ env ts vs
    → spine-erased f₁ env ts ≡ edone vs
    → spine-erased f₂ env ts ≡ edone vs
  spine-erased-mono z≤n _ _ _ eq = ⊥-elim (edone≠estop (sym eq))
  spine-erased-mono (s≤s le) env [] vs eq = eq
  spine-erased-mono {suc f₁} {suc f₂} (s≤s le) env (t ∷ ts) vs eq
    with eval-erased f₁ env t in eh
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone hv with spine-erased f₁ env ts in et
  ... | estop _ = ⊥-elim (edone≠estop (sym eq))
  ... | edone tv
    rewrite eval-erased-mono le env t hv eh
          | spine-erased-mono le env ts tv et = eq

  case-erased-mono : ∀ {f₁ f₂} → f₁ ≤ f₂ → ∀ env brs sv v
    → case-erased f₁ env brs sv ≡ edone v
    → case-erased f₂ env brs sv ≡ edone v
  case-erased-mono z≤n _ _ _ _ eq = ⊥-elim (edone≠estop (sym eq))
  case-erased-mono (s≤s le) env brs (ev-ctor cname vs) v eq
    with find-ebranch cname brs
  ... | nothing = ⊥-elim (edone≠estop (sym eq))
  ... | just (cn , ar , body) with cname ≟ cn
  ... | no _ = ⊥-elim (edone≠estop (sym eq))
  ... | yes refl with length vs Nat.≟ ar
  ... | no _ = ⊥-elim (edone≠estop (sym eq))
  ... | yes _ = eval-erased-mono le (reverse vs ++ env) body v eq
  case-erased-mono (s≤s le) _ _ (ev-atom _) _ eq = ⊥-elim (edone≠estop (sym eq))
  case-erased-mono (s≤s le) _ _ (ev-lam _ _) _ eq = ⊥-elim (edone≠estop (sym eq))

------------------------------------------------------------------------
-- 5. Erasure translation from Core `Term` to `ErasedTerm` with
--    `let x = v in x` administrative collapse.
------------------------------------------------------------------------

is-evar0 : ErasedTerm → Bool
is-evar0 (e-var zero) = true
is-evar0 _ = false

e-let-step : Bool → ErasedTerm → ErasedTerm → ErasedTerm
e-let-step true  val body = val
e-let-step false val body = e-let val body

-- Runtime fragment predicate: excludes holes, types, and non-runtime leaves.
mutual
  data RuntimeTerm : Term → Set where
    rt-var  : ∀ {k} → RuntimeTerm (tm-var k)
    rt-atom : ∀ {a} → RuntimeTerm (tm-atom_lit a)
    rt-lam  : ∀ {g dom body} → RuntimeTerm body → RuntimeTerm (tm-lam g dom body)
    rt-let  : ∀ {g ty val body} → RuntimeTerm val → RuntimeTerm body → RuntimeTerm (tm-let g ty val body)
    rt-app  : ∀ {fn arg} → RuntimeTerm fn → RuntimeTerm arg → RuntimeTerm (tm-app fn arg)
    rt-ctor : ∀ {c args} → RuntimeTerms args → RuntimeTerm (tm-ctor c args)
    rt-case : ∀ {s m brs} → RuntimeTerm s → RuntimeBranches brs → RuntimeTerm (tm-case s m brs)

  data RuntimeTerms : List Term → Set where
    rt[] : RuntimeTerms []
    rt∷  : ∀ {t ts} → RuntimeTerm t → RuntimeTerms ts → RuntimeTerms (t ∷ ts)

  data RuntimeBranches : List Branch → Set where
    rtb[] : RuntimeBranches []
    rtb∷  : ∀ {c ar b bs} → RuntimeTerm b → RuntimeBranches bs → RuntimeBranches ((c , ar , b) ∷ bs)

-- Negative control: an unfilled hole is NEVER a runtime term.
hole-not-runtime : ∀ n → ¬ RuntimeTerm (tm-hole n)
hole-not-runtime n ()

mutual
  erase-term : Term → ErasedTerm
  erase-term (tm-var k) = e-var k
  erase-term (tm-atom_lit a) = e-atom a
  erase-term (tm-lam g dom body) = e-lam (erase-term body)
  erase-term (tm-let g ty val body) =
    let ev = erase-term val
        eb = erase-term body
    in e-let-step (is-evar0 eb) ev eb
  erase-term (tm-app fn arg) = e-app (erase-term fn) (erase-term arg)
  erase-term (tm-ctor c args) = e-ctor c (erase-terms args)
  erase-term (tm-case s m brs) = e-case (erase-term s) (erase-branches brs)
  erase-term _ = e-atom "cure_erased"

  erase-terms : List Term → List ErasedTerm
  erase-terms [] = []
  erase-terms (t ∷ ts) = erase-term t ∷ erase-terms ts

  erase-branches : List Branch → List ErasedBranch
  erase-branches [] = []
  erase-branches ((c , ar , b) ∷ bs) = (c , ar , erase-term b) ∷ erase-branches bs

------------------------------------------------------------------------
-- 6. Value relation between Core `CE.Value` and `ErasedVal`.
------------------------------------------------------------------------

mutual
  data ValRel : CE.Value → ErasedVal → Set where
    vr-atom : ∀ {a} → ValRel (CE.v-atom a) (ev-atom a)
    vr-lam  : ∀ {g dom env eenv body}
      → EnvRel env eenv
      → RuntimeTerm body
      → ValRel (CE.v-lam g dom env body) (ev-lam eenv (erase-term body))
    vr-ctor : ∀ {c vs evs}
      → EnvRel vs evs
      → ValRel (CE.v-ctor c vs) (ev-ctor c evs)

  data EnvRel : List CE.Value → List ErasedVal → Set where
    er[] : EnvRel [] []
    er∷  : ∀ {v ev vs evs} → ValRel v ev → EnvRel vs evs → EnvRel (v ∷ vs) (ev ∷ evs)

env-rel-lookup : ∀ {env eenv k v}
  → EnvRel env eenv
  → CE.lookup-value env k ≡ just v
  → ∃ λ ev → (elookup eenv k ≡ just ev) × ValRel v ev
env-rel-lookup er[] ()
env-rel-lookup {k = zero} (er∷ vr _) refl = _ , (refl , vr)
env-rel-lookup {k = suc k} (er∷ _ er) eq = env-rel-lookup er eq

env-rel-length : ∀ {vs evs} → EnvRel vs evs → length vs ≡ length evs
env-rel-length er[] = refl
env-rel-length (er∷ _ er) = cong suc (env-rel-length er)

env-rel-++ : ∀ {vs₁ evs₁ vs₂ evs₂}
  → EnvRel vs₁ evs₁ → EnvRel vs₂ evs₂ → EnvRel (vs₁ ++ vs₂) (evs₁ ++ evs₂)
env-rel-++ er[] er2 = er2
env-rel-++ (er∷ vr er1) er2 = er∷ vr (env-rel-++ er1 er2)

env-rel-reverse : ∀ {vs evs} → EnvRel vs evs → EnvRel (reverse vs) (reverse evs)
env-rel-reverse er[] = er[]
env-rel-reverse {v ∷ vs} {ev ∷ evs} (er∷ vr er) =
  go (er∷ vr er) er[]
  where
    go : ∀ {xs exs acc eacc} → EnvRel xs exs → EnvRel acc eacc
      → EnvRel (Data.List.foldl (λ a x → x ∷ a) acc xs)
               (Data.List.foldl (λ a x → x ∷ a) eacc exs)
    go er[] acc = acc
    go (er∷ vr' er') acc = go er' (er∷ vr' acc)

find-branch-erase : ∀ cname {brs} → RuntimeBranches brs
  → ∀ {cn ar body}
  → findBranch cname brs ≡ just (cn , ar , body)
  → (find-ebranch cname (erase-branches brs) ≡ just (cn , ar , erase-term body)) × RuntimeTerm body
find-branch-erase cname rtb[] ()
find-branch-erase cname (rtb∷ {c} {ar'} {b} rtb rtbs) eq with cname ≟ c
... | yes refl with eq
...   | refl = refl , rtb
find-branch-erase cname (rtb∷ {c} {ar'} {b} rtb rtbs) eq | no _ =
  find-branch-erase cname rtbs eq

------------------------------------------------------------------------
-- 7. M9 Forward Simulation Theorem:
--    Core `FuelValueEval` simulates directly to `eval-erased`!
------------------------------------------------------------------------

-- Helper for `let x = v in x` collapse when `erase-term body` is `e-var 0`.
let-collapse-sim : ∀ fuel eenv ev ebody rv
  → eval-erased fuel eenv ev ≡ edone rv
  → ∀ rv' → eval-erased fuel (rv ∷ eenv) ebody ≡ edone rv'
  → eval-erased (suc fuel) eenv (e-let-step (is-evar0 ebody) ev ebody) ≡ edone rv'
let-collapse-sim fuel eenv ev (e-var zero) rv ev-ok rv' body-ok
  with fuel
... | zero = ⊥-elim (edone≠estop (sym body-ok))
... | suc f with edone-inj body-ok
...   | refl = eval-erased-mono (Nat.n≤1+n (suc f)) eenv ev rv ev-ok
let-collapse-sim fuel eenv ev (e-var (suc k)) rv ev-ok rv' body-ok
  rewrite ev-ok = body-ok
let-collapse-sim fuel eenv ev (e-atom a) rv ev-ok rv' body-ok
  rewrite ev-ok = body-ok
let-collapse-sim fuel eenv ev (e-lam b) rv ev-ok rv' body-ok
  rewrite ev-ok = body-ok
let-collapse-sim fuel eenv ev (e-let v b) rv ev-ok rv' body-ok
  rewrite ev-ok = body-ok
let-collapse-sim fuel eenv ev (e-app f a) rv ev-ok rv' body-ok
  rewrite ev-ok = body-ok
let-collapse-sim fuel eenv ev (e-ctor c as) rv ev-ok rv' body-ok
  rewrite ev-ok = body-ok
let-collapse-sim fuel eenv ev (e-case s bs) rv ev-ok rv' body-ok
  rewrite ev-ok = body-ok

mutual
  erase-simulates : ∀ fuel {term env eenv v}
    → RuntimeTerm term
    → EnvRel env eenv
    → FV.eval-val false nothing fuel term env ≡ CE.done v
    → ∃ λ ev → (eval-erased fuel eenv (erase-term term) ≡ edone ev) × ValRel v ev
  erase-simulates zero _ _ eq = ⊥-elim (done≠stop (sym eq))
  erase-simulates (suc fuel) {env = env} (rt-var {k}) er eq with CE.lookup-value env k in found
  ... | nothing = ⊥-elim (done≠stop (sym eq))
  ... | just val with FV.done-inj eq
  ...   | refl with env-rel-lookup er found
  ...     | ev , elook , vr rewrite elook = ev , (refl , vr)
  erase-simulates (suc fuel) rt-atom er eq with FV.done-inj eq
  ... | refl = ev-atom _ , (refl , vr-atom)
  erase-simulates (suc fuel) {env = env} {eenv = eenv} (rt-lam {g} {dom} {body} rtb) er eq
    with FV.eval-val false nothing fuel dom env
  ... | CE.stop _ = ⊥-elim (done≠stop (sym eq))
  ... | CE.done dv with FV.done-inj eq
  ...   | refl = ev-lam eenv (erase-term body) , (refl , vr-lam er rtb)
  erase-simulates (suc fuel) {env = env} {eenv = eenv} (rt-let {g} {ty} {val} {body} rtv rtb) er eq
    with FV.eval-val false nothing fuel val env in ev-core
  ... | CE.stop _ = ⊥-elim (done≠stop (sym eq))
  ... | CE.done av with erase-simulates fuel rtv er ev-core
  ...   | eav , ev-ok , vr-av with erase-simulates fuel rtb (er∷ vr-av er) eq
  ...     | erv , eb-ok , vr-rv =
    erv , (let-collapse-sim fuel eenv (erase-term val) (erase-term body) eav ev-ok erv eb-ok , vr-rv)
  erase-simulates (suc fuel) {env = env} (rt-app {fn} {arg} rtf rta) er eq
    with FV.eval-val false nothing fuel fn env in ef-core
  ... | CE.stop _ = ⊥-elim (done≠stop (sym eq))
  ... | CE.done vf with FV.eval-val false nothing fuel arg env in ea-core
  ... | CE.stop _ = ⊥-elim (done≠stop (sym eq))
  ... | CE.done va with erase-simulates fuel rtf er ef-core | erase-simulates fuel rta er ea-core
  ... | evf , ef-ok , vr-f | eva , ea-ok , vr-a
    rewrite ef-ok | ea-ok = apply-erase-simulates fuel vr-f vr-a eq
  erase-simulates (suc fuel) {env = env} (rt-ctor {c} {args} rtas) er eq
    with FV.spine-val false nothing fuel args env in esp-core
  ... | CE.stop _ = ⊥-elim (done≠stop (sym eq))
  ... | CE.done vs with FV.done-inj eq
  ...   | refl with spine-erase-simulates fuel rtas er esp-core
  ...     | evs , esp-ok , er-vs rewrite esp-ok = ev-ctor c evs , (refl , vr-ctor er-vs)
  erase-simulates (suc fuel) {env = env} (rt-case {s} {m} {brs} rts rtbs) er eq
    with FV.eval-val false nothing fuel s env in es-core
  ... | CE.stop _ = ⊥-elim (done≠stop (sym eq))
  ... | CE.done sv with erase-simulates fuel rts er es-core
  ...   | esv , es-ok , vr-s rewrite es-ok = case-erase-simulates fuel er rtbs vr-s eq

  apply-erase-simulates : ∀ fuel {vf evf va eva v}
    → ValRel vf evf
    → ValRel va eva
    → FV.apply-val false nothing fuel vf va ≡ CE.done v
    → ∃ λ ev → (apply-erased fuel evf eva ≡ edone ev) × ValRel v ev
  apply-erase-simulates zero _ _ eq = ⊥-elim (done≠stop (sym eq))
  apply-erase-simulates (suc fuel) (vr-lam cer rtb) vr-a eq =
    erase-simulates fuel rtb (er∷ vr-a cer) eq
  apply-erase-simulates (suc fuel) vr-atom _ eq = ⊥-elim (done≠stop (sym eq))
  apply-erase-simulates (suc fuel) (vr-ctor _) _ eq = ⊥-elim (done≠stop (sym eq))

  spine-erase-simulates : ∀ fuel {ts env eenv vs}
    → RuntimeTerms ts
    → EnvRel env eenv
    → FV.spine-val false nothing fuel ts env ≡ CE.done vs
    → ∃ λ evs → (spine-erased fuel eenv (erase-terms ts) ≡ edone evs) × EnvRel vs evs
  spine-erase-simulates zero _ _ eq = ⊥-elim (done≠stop (sym eq))
  spine-erase-simulates (suc fuel) rt[] er eq with FV.done-inj eq
  ... | refl = [] , (refl , er[])
  spine-erase-simulates (suc fuel) {env = env} (rt∷ {t} {ts} rtt rtts) er eq
    with FV.eval-val false nothing fuel t env in eh-core
  ... | CE.stop _ = ⊥-elim (done≠stop (sym eq))
  ... | CE.done hv with FV.spine-val false nothing fuel ts env in et-core
  ... | CE.stop _ = ⊥-elim (done≠stop (sym eq))
  ... | CE.done tv with FV.done-inj eq
  ...   | refl with erase-simulates fuel rtt er eh-core | spine-erase-simulates fuel rtts er et-core
  ...     | ehv , eh-ok , vr-h | etv , et-ok , er-t
    rewrite eh-ok | et-ok = (ehv ∷ etv) , (refl , er∷ vr-h er-t)

  case-erase-simulates : ∀ fuel {env eenv m brs sv esv v}
    → EnvRel env eenv
    → RuntimeBranches brs
    → ValRel sv esv
    → FV.case-val false nothing fuel env m brs sv ≡ CE.done v
    → ∃ λ ev → (case-erased fuel eenv (erase-branches brs) esv ≡ edone ev) × ValRel v ev
  case-erase-simulates zero _ _ _ eq = ⊥-elim (done≠stop (sym eq))
  case-erase-simulates (suc fuel) {brs = brs} er rtbs (vr-ctor {c} {vs} {evs} er-vs) eq
    with findBranch c brs in found
  ... | nothing = ⊥-elim (done≠stop (sym eq))
  ... | just (cn , ar , body) with c ≟ cn
  ... | no _ = ⊥-elim (done≠stop (sym eq))
  ... | yes refl with length vs Nat.≟ ar
  ... | no _ = ⊥-elim (done≠stop (sym eq))
  ... | yes ar-ok with find-branch-erase c rtbs found
  ...   | efound , rtb rewrite efound with c ≟ c
  ...   | no neq = ⊥-elim (neq refl)
  ...   | yes refl with length evs Nat.≟ ar
  ...   | no neq = ⊥-elim (neq (trans (sym (env-rel-length er-vs)) ar-ok))
  ...   | yes _ = erase-simulates fuel rtb (env-rel-++ (env-rel-reverse er-vs) er) eq
  case-erase-simulates (suc fuel) _ _ vr-atom eq = ⊥-elim (done≠stop (sym eq))
  case-erase-simulates (suc fuel) _ _ (vr-lam _ _) eq = ⊥-elim (done≠stop (sym eq))
