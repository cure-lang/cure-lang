------------------------------------------------------------------------
-- M11 (Totality — Certificate Replay, Saturation & DeltaPolicy Bridge):
--
-- Mirrors `lib/cure/core/totality_certificate.ex` and connects verified
-- totality + SCC certificates to `Core.DeltaPolicy`:
--
--   1. `CallEdge arity` and `CallPath arity base u v M` represent
--      size-change call edges and non-empty call paths, with semantic
--      measure soundness `call-path-holds`.
--   2. `verify-edge` / `verify-derivations` replay finite acyclic
--      `Base` / `Compose` derivations fail-closed; `verify-edge-sound`
--      proves every accepted edge corresponds to a genuine `CallPath`
--      over `base` (ruling out forged matrices and cyclic derivations).
--   3. `verify-saturation` checks closure under `compose-call-edge`;
--      `saturation-contains-all-paths` proves every `CallPath` over
--      `base` lands in the closure, and `saturation-contains-all-powers`
--      proves all positive powers of any self-edge land in the finite
--      self-matrix list.
--   4. `totality-certificate-no-cycle-fixpoint` composes saturation,
--      idempotent diagonal checking, and `Core.SizeChange`'s constructive
--      finite-closure pigeonhole theorem (`saturated-cycle-no-fixpoint`)
--      to prove that NO non-empty call cycle in a verified component can
--      preserve argument measures (`¬ MatrixHolds M v v`), with ZERO
--      postulated size-change principles.
--   5. `CertifiedBinding`, `certified-policy`, `certified-unfold-sound`,
--      and `stale-body-stays-folded` connect verified SCC + totality
--      certificates and cache-identity hashes directly to
--      `Core.DeltaPolicy.policy-sound`.
------------------------------------------------------------------------
module Core.TotalityCertificate where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin using (Fin)
open import Data.List using (List; []; _∷_; map; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Core.Syntax using (Name; Term; tm-global)
open import Core.Reduction using (Signature; _⇝_)
open import Core.DeltaPolicy
  using (DeltaMode; mode-certified; Allow; Policy; GlobalInfo; global-info;
         Agrees; policy-unfold; policy-sound)
open import Core.SizeChange
  using (Matrix; compose; _≟ₘ_; idempotent?; smaller-diag?;
         MatrixHolds; compose-holds; pow; saturated-cycle-no-fixpoint)
open import Core.SCCCertificate using (SCCCert; verify-scc)

------------------------------------------------------------------------
-- Boolean helpers
------------------------------------------------------------------------

private
  false≢true : false ≡ true → ⊥
  false≢true ()

  ∧-true : ∀ {a b : Bool} → (a ∧ b) ≡ true → a ≡ true × b ≡ true
  ∧-true {true}  {true}  refl = refl , refl
  ∧-true {true}  {false} ()
  ∧-true {false} {_}     ()

  eqℕ-bool : ℕ → ℕ → Bool
  eqℕ-bool a b with a ≟ℕ b
  ... | yes _ = true
  ... | no  _ = false

  eqℕ-bool-sound : ∀ {a b} → eqℕ-bool a b ≡ true → a ≡ b
  eqℕ-bool-sound {a} {b} eq with a ≟ℕ b
  ... | yes p = p
  ... | no  _ = ⊥-elim (false≢true eq)

------------------------------------------------------------------------
-- Call edges and decidable equality
------------------------------------------------------------------------

record CallEdge (arity : Name → ℕ) : Set where
  constructor call-edge
  field
    src : Name
    tgt : Name
    mat : Matrix (arity tgt) (arity src)

open CallEdge public

_≟ₑ_ : ∀ {arity} (e₁ e₂ : CallEdge arity) → Dec (e₁ ≡ e₂)
call-edge s₁ t₁ m₁ ≟ₑ call-edge s₂ t₂ m₂ with s₁ ≟ s₂ | t₁ ≟ t₂
... | no  ns | _      = no (λ { refl → ns refl })
... | yes _  | no  nt = no (λ { refl → nt refl })
... | yes refl | yes refl with m₁ ≟ₘ m₂
... | yes eq = yes (cong (call-edge s₁ t₁) eq)
... | no  nm = no (λ { refl → nm refl })

mem-edge : ∀ {arity} → CallEdge arity → List (CallEdge arity) → Bool
mem-edge _ [] = false
mem-edge e (x ∷ xs) with e ≟ₑ x
... | yes _ = true
... | no  _ = mem-edge e xs

mem-edge-sound : ∀ {arity} {e : CallEdge arity} {xs} → mem-edge e xs ≡ true → e ∈ xs
mem-edge-sound {xs = []} ()
mem-edge-sound {e = e} {x ∷ xs} eq with e ≟ₑ x
... | yes refl = here refl
... | no  _    = there (mem-edge-sound eq)

compose-call-edge : ∀ {arity} (e₁ e₂ : CallEdge arity) → tgt e₁ ≡ src e₂ → CallEdge arity
compose-call-edge (call-edge s₁ t₁ m₁) (call-edge .t₁ t₂ m₂) refl =
  call-edge s₁ t₂ (compose m₂ m₁)

------------------------------------------------------------------------
-- Non-empty call paths over base edges & measure soundness
------------------------------------------------------------------------

data CallPath (arity : Name → ℕ) (base : List (CallEdge arity))
     : (u v : Name) → Matrix (arity v) (arity u) → Set where
  cp-single : ∀ {e}
    → e ∈ base
    → CallPath arity base (src e) (tgt e) (mat e)
  cp-compose : ∀ {u v w M₁ M₂}
    → CallPath arity base u v M₁
    → CallPath arity base v w M₂
    → CallPath arity base u w (compose M₂ M₁)

-- If every base edge semantically respects a family of argument measures
-- `V`, then every derived `CallPath` respects `V` as well.
call-path-holds :
    ∀ {arity base u v M} (V : ∀ f → Fin (arity f) → ℕ)
  → (∀ {e} → e ∈ base → MatrixHolds (mat e) (V (src e)) (V (tgt e)))
  → CallPath arity base u v M
  → MatrixHolds M (V u) (V v)
call-path-holds _ base-holds (cp-single e∈) = base-holds e∈
call-path-holds V base-holds (cp-compose p₁ p₂) =
  compose-holds (call-path-holds V base-holds p₁) (call-path-holds V base-holds p₂)

------------------------------------------------------------------------
-- Finite Base / Compose derivation replay (mirrors `verify_derivations`)
------------------------------------------------------------------------

data Derivation (arity : Name → ℕ) : Set where
  deriv-base    : CallEdge arity → Derivation arity
  deriv-compose : ℕ → ℕ → Derivation arity

record CertEdge (arity : Name → ℕ) : Set where
  constructor cert-edge
  field
    cid   : ℕ
    edge  : CallEdge arity
    deriv : Derivation arity

open CertEdge public

lookup-cert : ∀ {arity} → List (CertEdge arity) → ℕ → Maybe (CertEdge arity)
lookup-cert [] _ = nothing
lookup-cert (ce ∷ rest) i with cid ce ≟ℕ i
... | yes _ = just ce
... | no  _ = lookup-cert rest i

-- Acyclic fuel-bounded derivation replayer. Running out of fuel (which
-- includes any cyclic derivation!) returns `false`.
verify-edge : ∀ {arity} → ℕ → List (CallEdge arity) → List (CertEdge arity) → ℕ → Bool
verify-edge zero _ _ _ = false
verify-edge (suc fuel) base ces i with lookup-cert ces i
... | nothing = false
... | just ce with deriv ce
... | deriv-base key with key ≟ₑ edge ce
... | no  _ = false
... | yes _ = mem-edge key base
verify-edge (suc fuel) base ces i | just ce | deriv-compose l r
  with verify-edge fuel base ces l | verify-edge fuel base ces r
... | false | _     = false
... | true  | false = false
... | true  | true with lookup-cert ces l | lookup-cert ces r
... | just cl | just cr with tgt (edge cl) ≟ src (edge cr)
... | no  _    = false
... | yes link with compose-call-edge (edge cl) (edge cr) link ≟ₑ edge ce
... | yes _ = true
... | no  _ = false
verify-edge (suc fuel) base ces i | just ce | deriv-compose l r
  | true | true | _ | _ = false

verify-all-derivations : ∀ {arity} → ℕ → List (CallEdge arity) → List (CertEdge arity)
                       → List (CertEdge arity) → Bool
verify-all-derivations _ _ _ [] = true
verify-all-derivations fuel base all-ces (ce ∷ rest) =
  verify-edge fuel base all-ces (cid ce) ∧ verify-all-derivations fuel base all-ces rest

-- Derivation replay soundness: every accepted `CertEdge` has a genuine
-- `CallPath` over `base` whose composed matrix equals `mat (edge ce)`!
verify-edge-sound :
    ∀ {arity} fuel (base : List (CallEdge arity)) ces i ce
  → verify-edge fuel base ces i ≡ true
  → lookup-cert ces i ≡ just ce
  → CallPath arity base (src (edge ce)) (tgt (edge ce)) (mat (edge ce))
verify-edge-sound zero _ _ _ _ () _
verify-edge-sound {arity} (suc fuel) base ces i ce ok lk
  rewrite lk with deriv ce
... | deriv-base key with key ≟ₑ edge ce
... | no  _    = ⊥-elim (false≢true ok)
... | yes refl = cp-single (mem-edge-sound ok)
verify-edge-sound {arity} (suc fuel) base ces i ce ok lk | deriv-compose l r
  with verify-edge fuel base ces l in vl | verify-edge fuel base ces r in vr
... | false | _     = ⊥-elim (false≢true ok)
... | true  | false = ⊥-elim (false≢true ok)
... | true  | true with lookup-cert ces l in ll | lookup-cert ces r in lr
... | nothing | _       = ⊥-elim (false≢true ok)
... | just _  | nothing = ⊥-elim (false≢true ok)
... | just cl | just cr with tgt (edge cl) ≟ src (edge cr)
... | no _ = ⊥-elim (false≢true ok)
... | yes link with compose-call-edge (edge cl) (edge cr) link ≟ₑ edge ce
... | no _ = ⊥-elim (false≢true ok)
... | yes eq =
  let pl = verify-edge-sound fuel base ces l cl vl ll
      pr = verify-edge-sound fuel base ces r cr vr lr
  in subst-path (edge cl) (edge cr) (edge ce) link eq pl pr
  where
    subst-path : ∀ (el er ec : CallEdge arity) (lnk : tgt el ≡ src er)
      → compose-call-edge el er lnk ≡ ec
      → CallPath arity base (src el) (tgt el) (mat el)
      → CallPath arity base (src er) (tgt er) (mat er)
      → CallPath arity base (src ec) (tgt ec) (mat ec)
    subst-path (call-edge s₁ t₁ m₁) (call-edge .t₁ t₂ m₂) .(call-edge s₁ t₂ (compose m₂ m₁))
      refl refl pl pr = cp-compose pl pr

------------------------------------------------------------------------
-- Saturation verification & completeness
------------------------------------------------------------------------

verify-base-in-closure : ∀ {arity} → List (CallEdge arity) → List (CallEdge arity) → Bool
verify-base-in-closure [] _ = true
verify-base-in-closure (b ∷ bs) closure =
  mem-edge b closure ∧ verify-base-in-closure bs closure

verify-base-in-closure-sound :
    ∀ {arity} {base closure : List (CallEdge arity)}
  → verify-base-in-closure base closure ≡ true
  → ∀ {e} → e ∈ base → e ∈ closure
verify-base-in-closure-sound {base = []} _ ()
verify-base-in-closure-sound {base = b ∷ bs} ok (here refl) with ∧-true ok
... | b-in , _ = mem-edge-sound b-in
verify-base-in-closure-sound {base = b ∷ bs} ok (there p) with ∧-true ok
... | _ , rest = verify-base-in-closure-sound rest p

verify-sat-pair : ∀ {arity} → List (CallEdge arity) → CallEdge arity → CallEdge arity → Bool
verify-sat-pair closure e₁ e₂ with tgt e₁ ≟ src e₂
... | no  _    = true
... | yes link = mem-edge (compose-call-edge e₁ e₂ link) closure

verify-sat-with : ∀ {arity} → List (CallEdge arity) → CallEdge arity → List (CallEdge arity) → Bool
verify-sat-with _ _ [] = true
verify-sat-with closure e₁ (e₂ ∷ rest) =
  verify-sat-pair closure e₁ e₂ ∧ verify-sat-with closure e₁ rest

verify-sat-all : ∀ {arity} → List (CallEdge arity) → List (CallEdge arity) → Bool
verify-sat-all _ [] = true
verify-sat-all closure (e₁ ∷ rest) =
  verify-sat-with closure e₁ closure ∧ verify-sat-all closure rest

verify-saturation : ∀ {arity} → List (CallEdge arity) → Bool
verify-saturation closure = verify-sat-all closure closure

verify-saturation-sound :
    ∀ {arity} {closure : List (CallEdge arity)}
  → verify-saturation closure ≡ true
  → ∀ {e₁ e₂} → e₁ ∈ closure → e₂ ∈ closure
  → (link : tgt e₁ ≡ src e₂)
  → compose-call-edge e₁ e₂ link ∈ closure
verify-saturation-sound {arity} {closure} ok {e₁} {e₂} e₁∈ e₂∈ link =
  pair-sound (with-sound closure e₂∈ (all-sound closure ok e₁∈))
  where
    all-sound : ∀ xs → verify-sat-all closure xs ≡ true
      → ∀ {x} → x ∈ xs → verify-sat-with closure x closure ≡ true
    all-sound [] _ ()
    all-sound (x ∷ xs) h (here refl) with ∧-true h
    ... | x-ok , _ = x-ok
    all-sound (x ∷ xs) h (there p) with ∧-true h
    ... | _ , rest = all-sound xs rest p

    with-sound : ∀ ys → e₂ ∈ ys → verify-sat-with closure e₁ ys ≡ true
      → verify-sat-pair closure e₁ e₂ ≡ true
    with-sound [] () _
    with-sound (y ∷ ys) (here refl) h with ∧-true h
    ... | y-ok , _ = y-ok
    with-sound (y ∷ ys) (there p) h with ∧-true h
    ... | _ , rest = with-sound ys p rest

    -- Hedberg's theorem: decidable equality implies UIP without K.
    dec-uip : ∀ {A : Set} (_≟A_ : (x y : A) → Dec (x ≡ y)) {x y : A} (p q : x ≡ y) → p ≡ q
    dec-uip _≟A_ {x} {y} p q =
      trans (sym (retract p)) (trans (cong (trans (sym (norm refl))) (const-norm p q)) (retract q))
      where
        norm : ∀ {a b} → a ≡ b → a ≡ b
        norm {a} {b} r with a ≟A b
        ... | yes eq  = eq
        ... | no  neq = ⊥-elim (neq r)

        const-norm : ∀ {a b} (r s : a ≡ b) → norm r ≡ norm s
        const-norm {a} {b} r s with a ≟A b
        ... | yes _   = refl
        ... | no  neq = ⊥-elim (neq r)

        retract : ∀ {a b} (r : a ≡ b) → trans (sym (norm refl)) (norm r) ≡ r
        retract refl = trans-symˡ (norm refl)
          where
            trans-symˡ : ∀ {X : Set} {u v : X} (e : u ≡ v) → trans (sym e) e ≡ refl
            trans-symˡ refl = refl

    pair-sound : verify-sat-pair closure e₁ e₂ ≡ true
      → compose-call-edge e₁ e₂ link ∈ closure
    pair-sound h with tgt e₁ ≟ src e₂
    ... | no  neq   = ⊥-elim (neq link)
    ... | yes link′ =
      subst (λ p → compose-call-edge e₁ e₂ p ∈ closure)
            (dec-uip _≟_ link′ link)
            (mem-edge-sound h)

-- Every non-empty `CallPath` over `base` lands in any verified saturated closure!
saturation-contains-all-paths :
    ∀ {arity} {base closure : List (CallEdge arity)} {u v M}
  → verify-base-in-closure base closure ≡ true
  → verify-saturation closure ≡ true
  → CallPath arity base u v M
  → call-edge u v M ∈ closure
saturation-contains-all-paths base-in _ (cp-single e∈) =
  verify-base-in-closure-sound base-in e∈
saturation-contains-all-paths base-in sat (cp-compose p₁ p₂) =
  verify-saturation-sound sat
    (saturation-contains-all-paths base-in sat p₁)
    (saturation-contains-all-paths base-in sat p₂)
    refl

-- Extract the finite list of self-edge matrices at function `f`.
self-matrices : ∀ {arity} (f : Name) → List (CallEdge arity) → List (Matrix (arity f) (arity f))
self-matrices _ [] = []
self-matrices f (call-edge s t m ∷ rest) with s ≟ f | t ≟ f
... | yes refl | yes refl = m ∷ self-matrices f rest
... | _        | _        = self-matrices f rest

self-matrices-complete :
    ∀ {arity : Name → ℕ} (f : Name) {M : Matrix (arity f) (arity f)} {closure : List (CallEdge arity)}
  → call-edge f f M ∈ closure
  → M ∈ self-matrices f closure
self-matrices-complete f {closure = []} ()
self-matrices-complete f {M = M} {call-edge s t m ∷ rest} (here eq)
  with s ≟ f | t ≟ f
... | no  ns | _      = ⊥-elim (ns (sym (cong src eq)))
... | yes _  | no  nt = ⊥-elim (nt (sym (cong tgt eq)))
... | yes refl | yes refl with eq
... | refl = here refl
self-matrices-complete f {closure = call-edge s t m ∷ rest} (there p)
  with s ≟ f | t ≟ f
... | yes refl | yes refl = there (self-matrices-complete f p)
... | yes refl | no  _    = self-matrices-complete f p
... | no  _    | _        = self-matrices-complete f p

self-matrices-sound :
    ∀ {arity : Name → ℕ} (f : Name) {M : Matrix (arity f) (arity f)} {closure : List (CallEdge arity)}
  → M ∈ self-matrices f closure
  → call-edge f f M ∈ closure
self-matrices-sound _ {closure = []} ()
self-matrices-sound f {closure = call-edge s t m ∷ rest} p
  with s ≟ f | t ≟ f
... | yes refl | yes refl with p
... | here refl = here refl
... | there q   = there (self-matrices-sound f q)
self-matrices-sound f {closure = call-edge s t m ∷ rest} p | yes refl | no _ =
  there (self-matrices-sound f p)
self-matrices-sound f {closure = call-edge s t m ∷ rest} p | no _ | _ =
  there (self-matrices-sound f p)

-- All positive powers of a self-edge in a saturated closure lie in `self-matrices f closure`.
saturation-contains-all-powers :
    ∀ {arity} {closure : List (CallEdge arity)} {f M}
  → verify-saturation closure ≡ true
  → call-edge f f M ∈ closure
  → ∀ k → pow M k ∈ self-matrices f closure
saturation-contains-all-powers {closure = closure} {f = f} {M = M} sat e∈ k =
  self-matrices-complete f (pow-in-closure k)
  where
    pow-in-closure : ∀ k → call-edge f f (pow M k) ∈ closure
    pow-in-closure zero    = e∈
    pow-in-closure (suc k) =
      verify-saturation-sound sat (pow-in-closure k) e∈ refl

------------------------------------------------------------------------
-- Idempotent diagonal check & Main Cycle-Fixpoint Impossibility Theorem
------------------------------------------------------------------------

edge-idempotent-ok : ∀ {arity} → CallEdge arity → Bool
edge-idempotent-ok (call-edge s t m) with s ≟ t
... | no  _    = true
... | yes refl with idempotent? m
... | false = true
... | true  = smaller-diag? m

verify-idempotents : ∀ {arity} → List (CallEdge arity) → Bool
verify-idempotents [] = true
verify-idempotents (e ∷ es) = edge-idempotent-ok e ∧ verify-idempotents es

edge-idempotent-ok-sound :
    ∀ {arity} (f : Name) (M : Matrix (arity f) (arity f))
  → edge-idempotent-ok {arity} (call-edge f f M) ≡ true
  → idempotent? M ≡ true
  → smaller-diag? M ≡ true
edge-idempotent-ok-sound f M ok idem with f ≟ f
... | no neq   = ⊥-elim (neq refl)
... | yes refl rewrite idem = ok

verify-idempotents-sound :
    ∀ {arity} {closure : List (CallEdge arity)} {f M}
  → verify-idempotents closure ≡ true
  → call-edge f f M ∈ closure
  → idempotent? M ≡ true
  → smaller-diag? M ≡ true
verify-idempotents-sound {closure = []} _ () _
verify-idempotents-sound {closure = call-edge s t m ∷ es} {f} {M} ok (here refl) idem
  with ∧-true ok
... | head-ok , _ = edge-idempotent-ok-sound f M head-ok idem
verify-idempotents-sound {closure = e ∷ es} ok (there p) idem with ∧-true ok
... | _ , rest = verify-idempotents-sound rest p idem

------------------------------------------------------------------------
-- Totality Certificate record & top-level verifier
------------------------------------------------------------------------

record TotalityCert (arity : Name → ℕ) : Set where
  constructor totality-cert
  field
    members         : List Name
    base-keys       : List (CallEdge arity)
    cert-edges      : List (CertEdge arity)
    checker-version : ℕ
    body-hash       : ℕ
    summary-hash    : ℕ

open TotalityCert public

closure-of : ∀ {arity} → TotalityCert arity → List (CallEdge arity)
closure-of cert = map edge (cert-edges cert)

verify-totality : ∀ {arity} → TotalityCert arity → Bool
verify-totality cert =
  let cl = closure-of cert
  in verify-base-in-closure (base-keys cert) cl ∧
     verify-all-derivations (suc (length (cert-edges cert))) (base-keys cert) (cert-edges cert) (cert-edges cert) ∧
     verify-saturation cl ∧
     verify-idempotents cl

-- MAIN THEOREM (zero postulates):
-- In ANY verified `TotalityCert`, NO non-empty call cycle `f → ... → f`
-- can preserve argument measures (`¬ MatrixHolds M v v`).
totality-certificate-no-cycle-fixpoint :
    ∀ {arity} (cert : TotalityCert arity)
  → verify-totality cert ≡ true
  → ∀ {f M} → CallPath arity (base-keys cert) f f M
  → ∀ (v : Fin (arity f) → ℕ) → ¬ MatrixHolds M v v
totality-certificate-no-cycle-fixpoint {arity} cert ok {f} {M} path v =
  let cl = closure-of cert
      base-in = proj₁ (∧-true {verify-base-in-closure (base-keys cert) cl} ok)
      rest1   = proj₂ (∧-true {verify-base-in-closure (base-keys cert) cl} ok)
      rest2   = proj₂ (∧-true {verify-all-derivations (suc (length (cert-edges cert)))
                                 (base-keys cert) (cert-edges cert) (cert-edges cert)} rest1)
      sat     = proj₁ (∧-true {verify-saturation cl} rest2)
      idems   = proj₂ (∧-true {verify-saturation cl} rest2)
      M∈cl : call-edge f f M ∈ cl
      M∈cl = saturation-contains-all-paths base-in sat path
      all-pows : ∀ k → pow M k ∈ self-matrices f cl
      all-pows = saturation-contains-all-powers sat M∈cl
      all-idem-sd : ∀ N → N ∈ self-matrices f cl → idempotent? N ≡ true → smaller-diag? N ≡ true
      all-idem-sd N N∈ =
        verify-idempotents-sound {arity} {cl} idems (self-matrices-sound {arity} f {N} {cl} N∈)
  in saturated-cycle-no-fixpoint M (self-matrices f cl) all-pows all-idem-sd v

------------------------------------------------------------------------
-- Identity Binding & Bridge to `Core.DeltaPolicy`
--
-- Mirrors `SCCCertificate` / `TotalityCertificate` cache identity
-- checks (body hash, summary hash, checker version) and connects
-- certified globals to `Core.DeltaPolicy.policy-sound`.
------------------------------------------------------------------------

record CertifiedBinding : Set where
  constructor certified-binding
  field
    global-name          : Name
    global-body          : Term
    expected-body-hash   : ℕ
    expected-summary-hash : ℕ
    expected-version     : ℕ
    scc-cert             : SCCCert
    arity-fn             : Name → ℕ
    tot-cert             : TotalityCert arity-fn

open CertifiedBinding public

binding-valid : CertifiedBinding → Bool
binding-valid b =
  eqℕ-bool (body-hash (tot-cert b)) (expected-body-hash b) ∧
  eqℕ-bool (summary-hash (tot-cert b)) (expected-summary-hash b) ∧
  eqℕ-bool (checker-version (tot-cert b)) (expected-version b) ∧
  verify-scc (scc-cert b) ∧
  verify-totality (tot-cert b)

binding-valid-scc : ∀ b → binding-valid b ≡ true → verify-scc (scc-cert b) ≡ true
binding-valid-scc b ok =
  let r1 = proj₂ (∧-true {eqℕ-bool (body-hash (tot-cert b)) (expected-body-hash b)} ok)
      r2 = proj₂ (∧-true {eqℕ-bool (summary-hash (tot-cert b)) (expected-summary-hash b)} r1)
      r3 = proj₂ (∧-true {eqℕ-bool (checker-version (tot-cert b)) (expected-version b)} r2)
  in proj₁ (∧-true {verify-scc (scc-cert b)} r3)

binding-valid-totality : ∀ b → binding-valid b ≡ true → verify-totality (tot-cert b) ≡ true
binding-valid-totality b ok =
  let r1 = proj₂ (∧-true {eqℕ-bool (body-hash (tot-cert b)) (expected-body-hash b)} ok)
      r2 = proj₂ (∧-true {eqℕ-bool (summary-hash (tot-cert b)) (expected-summary-hash b)} r1)
      r3 = proj₂ (∧-true {eqℕ-bool (checker-version (tot-cert b)) (expected-version b)} r2)
  in proj₂ (∧-true {verify-scc (scc-cert b)} r3)

-- Build a `DeltaPolicy.Policy` from a list of candidate bindings:
-- ONLY bindings whose identity hashes, SCC certificate, and Totality
-- certificate all pass expose their visible body for `mode-certified`
-- unfolding; stale or uncertified bindings stay folded (`nothing`).
certified-policy : List CertifiedBinding → Policy
certified-policy [] _ = nothing
certified-policy (b ∷ rest) n with global-name b ≟ n
... | no  _ = certified-policy rest n
... | yes _ with binding-valid b
... | false = nothing
... | true  = just (global-info (just (global-body b)) true)

-- Soundness bridge: every `mode-certified` unfold under `certified-policy`
-- is a genuine native δ reduction step in any agreeing `Signature`.
certified-unfold-sound :
    ∀ {bindings allow sig name body}
  → Agrees (certified-policy bindings) sig
  → policy-unfold mode-certified allow (certified-policy bindings) name ≡ just body
  → _⇝_ sig (tm-global name) body
certified-unfold-sound {bindings} {allow} {sig} {name} {body} =
  policy-sound mode-certified {allow} {certified-policy bindings} {sig} {name} {body}

-- Negative control theorem: a binding with a stale body hash stays folded
-- (cannot unfold under `mode-certified`).
stale-body-stays-folded :
    ∀ (b : CertifiedBinding) (rest : List CertifiedBinding) (allow : Allow)
  → body-hash (tot-cert b) ≢ expected-body-hash b
  → policy-unfold mode-certified allow (certified-policy (b ∷ rest)) (global-name b) ≡ nothing
stale-body-stays-folded b rest allow stale with allow
... | nothing = helper
  where
    helper : policy-unfold mode-certified nothing (certified-policy (b ∷ rest)) (global-name b) ≡ nothing
    helper with global-name b ≟ global-name b
    ... | no neq = ⊥-elim (neq refl)
    ... | yes _ with body-hash (tot-cert b) ≟ℕ expected-body-hash b
    ... | yes eq = ⊥-elim (stale eq)
    ... | no  _  = refl
... | just ns = helper2
  where
    helper2 : policy-unfold mode-certified (just ns) (certified-policy (b ∷ rest)) (global-name b) ≡ nothing
    helper2 with Core.DeltaPolicy.allowed (just ns) (global-name b)
    ... | false = refl
    ... | true with global-name b ≟ global-name b
    ... | no neq = ⊥-elim (neq refl)
    ... | yes _ with body-hash (tot-cert b) ≟ℕ expected-body-hash b
    ... | yes eq = ⊥-elim (stale eq)
    ... | no  _  = refl
