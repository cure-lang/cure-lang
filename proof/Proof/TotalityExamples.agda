------------------------------------------------------------------------
-- M11 Positive & Negative Controls: SCC Partition, Size-Change Totality
-- Certification, and Certified Delta-Unfolding Bridge
--
-- Positive controls:
--   1. Direct structural recursion (`add : Nat → Nat → Nat`):
--      verified SCC + verified TotalityCert → no cycle fixpoint.
--   2. Mutual recursion (`even` / `odd` on `Nat`):
--      2-node SCC with forward & reverse spanning trees (`Path even odd`
--      and `Path odd even`), saturated 4-edge closure → no cycle fixpoint.
--   3. Multi-component condensation DAG (`helper` rank 0, `main` rank 1):
--      `cross-component-acyclic` proves `¬ Path helper main`.
--   4. Certified `DeltaPolicy` bridge: `certified-policy` exposes
--      `add`'s body and `certified-unfold-sound` yields a native δ step.
--
-- Negative controls:
--   1. Non-decreasing self-loop (`loop(x) = loop(x)`): rejected.
--   2. Un-saturated closure (missing composed self-edge): rejected.
--   3. Forged base matrix (matrix disagrees with `base-keys`): rejected.
--   4. Cyclic derivation (`0` from `1`, `1` from `0`): rejected.
--   5. Non-decreasing SCC rank (cross-component rank inversion): rejected.
--   6. Disconnected spanning tree (omitted member): rejected.
--   7. Stale body hash: stays folded under `mode-certified`.
------------------------------------------------------------------------
module Proof.TotalityExamples where

open import Data.Bool using (true; false)
open import Data.Fin using (Fin; zero; suc)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no; ¬_)

open import Core.Syntax using (Name; Term; tm-global; tm-nat_lit)
open import Core.Reduction using (Signature; _⇝_)
open import Core.DeltaPolicy using (mode-certified; Agrees; policy-unfold)
open import Core.SizeChange using (Rel; smaller; equal; unknown; Matrix; compose; MatrixHolds)
open import Core.SCCCertificate
  using (DirectEdge; direct-edge; ComponentCert; component-cert;
         SCCCert; scc-cert; Path; AllRanked;
         verify-scc; verify-scc-ranks; verify-scc-components-∈;
         component-strongly-connected; cross-component-acyclic)
open import Core.TotalityCertificate
  using (CallEdge; call-edge; CallPath; cp-single; cp-compose;
         Derivation; deriv-base; deriv-compose;
         CertEdge; cert-edge; TotalityCert; totality-cert;
         verify-totality; totality-certificate-no-cycle-fixpoint;
         CertifiedBinding; certified-binding; certified-policy;
         certified-unfold-sound; stale-body-stays-folded)

------------------------------------------------------------------------
-- Matrix constructors for 1×1 and 2×2 examples
------------------------------------------------------------------------

mat1 : Rel → Matrix 1 1
mat1 r zero zero = r

mat2 : Rel → Rel → Rel → Rel → Matrix 2 2
mat2 a _ _ _ zero    zero    = a
mat2 _ b _ _ zero    (suc zero) = b
mat2 _ _ c _ (suc zero) zero    = c
mat2 _ _ _ d (suc zero) (suc zero) = d

------------------------------------------------------------------------
-- Positive 1: Direct structural recursion (`add : Nat → Nat → Nat`)
------------------------------------------------------------------------

arity-add : Name → ℕ
arity-add _ = 2

add-edge : CallEdge arity-add
add-edge = call-edge "add" "add" (mat2 smaller unknown unknown equal)

add-scc : SCCCert
add-scc =
  scc-cert
    ("add" ∷ [])
    (λ _ → just "add")
    (λ _ → just 0)
    (component-cert "add" "add" ("add" ∷ []) [] [] ∷ [])
    (direct-edge 0 "add" "add" ∷ [])
    []

add-scc-ok : verify-scc add-scc ≡ true
add-scc-ok = refl

add-tot : TotalityCert arity-add
add-tot =
  totality-cert
    ("add" ∷ [])
    (add-edge ∷ [])
    (cert-edge 0 add-edge (deriv-base add-edge) ∷ [])
    1 101 202

add-tot-ok : verify-totality add-tot ≡ true
add-tot-ok = refl

-- The verified certificate proves NO valuation `v` can fixpoint `add`!
add-no-fixpoint : ∀ v → ¬ MatrixHolds (mat2 smaller unknown unknown equal) v v
add-no-fixpoint =
  totality-certificate-no-cycle-fixpoint add-tot add-tot-ok (cp-single (here refl))

------------------------------------------------------------------------
-- Positive 2: Mutual recursion (`even` / `odd` on `Nat`)
------------------------------------------------------------------------

arity-eo : Name → ℕ
arity-eo _ = 1

eo-edges : Data.List.List DirectEdge
eo-edges = direct-edge 0 "even" "odd" ∷ direct-edge 1 "odd" "even" ∷ []

eo-comp : ComponentCert
eo-comp = component-cert "even" "even" ("even" ∷ "odd" ∷ []) (0 ∷ []) (1 ∷ [])

eo-scc : SCCCert
eo-scc =
  scc-cert
    ("even" ∷ "odd" ∷ [])
    (λ _ → just "even")
    (λ _ → just 0)
    (eo-comp ∷ [])
    eo-edges
    []

eo-scc-ok : verify-scc eo-scc ≡ true
eo-scc-ok = refl

-- Strong connectivity of `{even, odd}` derived from the two-tree certificate!
eo-mutually-reachable : Path eo-edges "even" "odd" × Path eo-edges "odd" "even"
eo-mutually-reachable =
  component-strongly-connected eo-edges eo-comp
    (verify-scc-components-∈ eo-scc eo-scc-ok (here refl))
    (here refl) (there (here refl))

e-even-odd : CallEdge arity-eo
e-even-odd = call-edge "even" "odd" (mat1 smaller)

e-odd-even : CallEdge arity-eo
e-odd-even = call-edge "odd" "even" (mat1 equal)

e-even-even : CallEdge arity-eo
e-even-even = call-edge "even" "even" (mat1 smaller)

e-odd-odd : CallEdge arity-eo
e-odd-odd = call-edge "odd" "odd" (mat1 smaller)

e-odd-even-smaller : CallEdge arity-eo
e-odd-even-smaller = call-edge "odd" "even" (mat1 smaller)

eo-tot : TotalityCert arity-eo
eo-tot =
  totality-cert
    ("even" ∷ "odd" ∷ [])
    (e-even-odd ∷ e-odd-even ∷ [])
    ( cert-edge 0 e-even-odd         (deriv-base e-even-odd)
    ∷ cert-edge 1 e-odd-even         (deriv-base e-odd-even)
    ∷ cert-edge 2 e-even-even        (deriv-compose 0 1)
    ∷ cert-edge 3 e-odd-odd          (deriv-compose 1 0)
    ∷ cert-edge 4 e-odd-even-smaller (deriv-compose 1 2)
    ∷ [] )
    1 303 404

eo-tot-ok : verify-totality eo-tot ≡ true
eo-tot-ok = refl

-- Mutual cycle `even → odd → even` has no fixpoint valuation!
eo-cycle-no-fixpoint : ∀ v → ¬ MatrixHolds (compose (mat1 equal) (mat1 smaller)) v v
eo-cycle-no-fixpoint =
  totality-certificate-no-cycle-fixpoint eo-tot eo-tot-ok
    (cp-compose (cp-single (here refl)) (cp-single (there (here refl))))

------------------------------------------------------------------------
-- Positive 3: Multi-component condensation DAG (`main` → `helper`)
------------------------------------------------------------------------

dag-comp-of : Name → Maybe Name
dag-comp-of n with n ≟ "main"
... | yes _ = just "main"
... | no  _ with n ≟ "helper"
... | yes _ = just "helper"
... | no  _ = nothing

dag-rank-of : Name → Maybe ℕ
dag-rank-of c with c ≟ "main"
... | yes _ = just 1
... | no  _ with c ≟ "helper"
... | yes _ = just 0
... | no  _ = nothing

dag-ranked : AllRanked dag-comp-of dag-rank-of
dag-ranked u c eq with u ≟ "main"
... | yes _ with eq
... | refl = 1 , refl
dag-ranked u c eq | no _ with u ≟ "helper"
... | yes _ with eq
... | refl = 0 , refl
dag-ranked u c () | no _ | no _

dag-edges : Data.List.List DirectEdge
dag-edges = direct-edge 0 "main" "helper" ∷ []

dag-scc : SCCCert
dag-scc =
  scc-cert
    ("helper" ∷ "main" ∷ [])
    dag-comp-of
    dag-rank-of
    ( component-cert "helper" "helper" ("helper" ∷ []) [] []
    ∷ component-cert "main"   "main"   ("main"   ∷ []) [] []
    ∷ [] )
    dag-edges
    []

dag-scc-ok : verify-scc dag-scc ≡ true
dag-scc-ok = refl

-- Cross-component acyclicity: since `main → helper` crosses components,
-- there can be NO path from `helper` back to `main`!
dag-no-back-path : ¬ Path dag-edges "helper" "main"
dag-no-back-path =
  cross-component-acyclic {u = "main"} {v = "helper"} {cu = "main"} {cv = "helper"}
    dag-ranked (verify-scc-ranks dag-scc dag-scc-ok)
    refl refl (λ ()) (Core.SCCCertificate.path-single (direct-edge 0 "main" "helper") (here refl))

------------------------------------------------------------------------
-- Positive 4: Bridge to `Core.DeltaPolicy`
------------------------------------------------------------------------

add-body : Term
add-body = tm-nat_lit 0

add-binding : CertifiedBinding
add-binding = certified-binding "add" add-body 101 202 1 add-scc arity-add add-tot

add-sig : Signature
add-sig = record { body = λ n → with-name n ; type-of = λ _ → nothing }
  where
    with-name : Name → Maybe Term
    with-name n with "add" ≟ n
    ... | yes _ = just add-body
    ... | no  _ = nothing

add-agrees : Agrees (certified-policy (add-binding ∷ [])) add-sig
add-agrees = record { body-agrees = agrees-proof }
  where
    agrees-proof : ∀ n t
      → Core.DeltaPolicy.visible-of (certified-policy (add-binding ∷ [])) n ≡ just t
      → Signature.body add-sig n ≡ just t
    agrees-proof n t eq with "add" ≟ n
    ... | yes _ = eq
    ... | no  _ with eq
    ... | ()

add-unfolds-sound : _⇝_ add-sig (tm-global "add") add-body
add-unfolds-sound =
  certified-unfold-sound {add-binding ∷ []} {nothing} {add-sig} {"add"} {add-body}
    add-agrees refl

------------------------------------------------------------------------
-- Negative controls (all must be rejected!)
------------------------------------------------------------------------

-- 1. Non-decreasing self-loop (`loop(x) = loop(x)`, matrix `[[equal]]`):
loop-edge : CallEdge arity-eo
loop-edge = call-edge "loop" "loop" (mat1 equal)

loop-tot : TotalityCert arity-eo
loop-tot =
  totality-cert ("loop" ∷ []) (loop-edge ∷ [])
    (cert-edge 0 loop-edge (deriv-base loop-edge) ∷ []) 1 1 1

loop-rejected : verify-totality loop-tot ≡ false
loop-rejected = refl

-- 2. Un-saturated closure (missing composed `even → even` and `odd → odd`):
eo-unsaturated : TotalityCert arity-eo
eo-unsaturated =
  totality-cert ("even" ∷ "odd" ∷ []) (e-even-odd ∷ e-odd-even ∷ [])
    ( cert-edge 0 e-even-odd (deriv-base e-even-odd)
    ∷ cert-edge 1 e-odd-even (deriv-base e-odd-even)
    ∷ [] )
    1 303 404

unsaturated-rejected : verify-totality eo-unsaturated ≡ false
unsaturated-rejected = refl

-- 3. Forged base matrix (claims `smaller` in cert-edges while base-keys has `equal`):
forged-tot : TotalityCert arity-eo
forged-tot =
  totality-cert ("loop" ∷ []) (loop-edge ∷ [])
    (cert-edge 0 (call-edge "loop" "loop" (mat1 smaller))
                 (deriv-base (call-edge "loop" "loop" (mat1 smaller))) ∷ [])
    1 1 1

forged-rejected : verify-totality forged-tot ≡ false
forged-rejected = refl

-- 4. Cyclic derivation (`cid 0` derived from `compose 1 1`, `cid 1` from `compose 0 0`):
cyclic-tot : TotalityCert arity-eo
cyclic-tot =
  totality-cert ("loop" ∷ []) []
    ( cert-edge 0 (call-edge "loop" "loop" (mat1 smaller)) (deriv-compose 1 1)
    ∷ cert-edge 1 (call-edge "loop" "loop" (mat1 smaller)) (deriv-compose 0 0)
    ∷ [] )
    1 1 1

cyclic-rejected : verify-totality cyclic-tot ≡ false
cyclic-rejected = refl

-- 5. Non-decreasing SCC rank (`main` rank 0, `helper` rank 1, edge `main → helper`):
bad-rank-of : Name → Maybe ℕ
bad-rank-of c with c ≟ "main"
... | yes _ = just 0
... | no  _ with c ≟ "helper"
... | yes _ = just 1
... | no  _ = nothing

bad-rank-scc : SCCCert
bad-rank-scc =
  scc-cert ("helper" ∷ "main" ∷ []) dag-comp-of bad-rank-of
    ( component-cert "helper" "helper" ("helper" ∷ []) [] []
    ∷ component-cert "main"   "main"   ("main"   ∷ []) [] []
    ∷ [] )
    dag-edges []

bad-rank-rejected : verify-scc bad-rank-scc ≡ false
bad-rank-rejected = refl

-- 6. Disconnected spanning tree (`odd` omitted from forward tree):
disconnected-scc : SCCCert
disconnected-scc =
  scc-cert ("even" ∷ "odd" ∷ []) (λ _ → just "even") (λ _ → just 0)
    (component-cert "even" "even" ("even" ∷ "odd" ∷ []) [] (1 ∷ []) ∷ [])
    eo-edges []

disconnected-rejected : verify-scc disconnected-scc ≡ false
disconnected-rejected = refl

-- 7. Stale body hash: stays folded under `mode-certified`!
stale-binding : CertifiedBinding
stale-binding = certified-binding "add" add-body 999 202 1 add-scc arity-add add-tot

stale-stays-folded :
  policy-unfold mode-certified nothing (certified-policy (stale-binding ∷ [])) "add" ≡ nothing
stale-stays-folded = stale-body-stays-folded stale-binding [] nothing (λ ())
