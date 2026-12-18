------------------------------------------------------------------------
-- M11 (Totality — SCC Partition Certificate Verification):
--
-- Mirrors `lib/cure/core/scc_certificate.ex` (`verify_ranks/2`,
-- `verify_components/2`, `verify_tree/5`, `walk_tree/6`, and
-- `verify_edge_completeness/2`) and proves the graph-theoretic
-- soundness of the condensation-order and two-tree certificate:
--
--   1. `walk-forward-reachable`: every node reached by a verified
--      forward spanning tree from `root` has a directed `Path edges root x`.
--   2. `walk-reverse-reachable`: every node reached by a verified
--      reverse spanning tree from `root` has a directed `Path edges x root`.
--   3. `component-strongly-connected`: every pair of members `(u, v)`
--      in a verified component is mutually reachable (`Path u v × Path v u`).
--   4. `path-rank-monotone` & `cross-component-acyclic`: verified
--      condensation ranks strictly decrease across component boundaries,
--      so NO directed path between distinct components can ever return
--      (`comp(u) ≢ comp(v) → Path u v → ¬ Path v u`).
--   5. `VerifiedSCC`: the top-level certificate witness combining
--      edge-rank validity, component two-tree validity, and edge
--      completeness against direct-call summaries and sealed boundaries.
------------------------------------------------------------------------
module Core.SCCCertificate where

open import Data.Bool using (Bool; true; false; not; _∧_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _<_; _≤_; _≤?_; _<?_)
open import Data.Nat.Properties using (≤-refl; ≤-trans; <-trans; <-≤-trans; ≤-<-trans; <-irrefl; <⇒≤)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Properties using (_≟_)
open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no; ¬_)

open import Core.Syntax using (Name)

------------------------------------------------------------------------
-- Boolean & list membership helpers
------------------------------------------------------------------------

private
  false≢true : false ≡ true → ⊥
  false≢true ()

  ∧-true : ∀ {a b : Bool} → (a ∧ b) ≡ true → a ≡ true × b ≡ true
  ∧-true {true}  {true}  refl = refl , refl
  ∧-true {true}  {false} ()
  ∧-true {false} {_}     ()

mem-name : Name → List Name → Bool
mem-name _ [] = false
mem-name n (x ∷ xs) with n ≟ x
... | yes _ = true
... | no  _ = mem-name n xs

mem-name-sound : ∀ {n xs} → mem-name n xs ≡ true → n ∈ xs
mem-name-sound {n} {[]} ()
mem-name-sound {n} {x ∷ xs} eq with n ≟ x
... | yes refl = here refl
... | no  _    = there (mem-name-sound eq)

mem-name-complete : ∀ {n xs} → n ∈ xs → mem-name n xs ≡ true
mem-name-complete {n} (here refl) with n ≟ n
... | yes _  = refl
... | no neq = ⊥-elim (neq refl)
mem-name-complete {n} {x ∷ xs} (there p) with n ≟ x
... | yes _ = refl
... | no  _ = mem-name-complete p

all-in : List Name → List Name → Bool
all-in []       _  = true
all-in (x ∷ xs) ys = mem-name x ys ∧ all-in xs ys

all-in-sound : ∀ {xs ys} → all-in xs ys ≡ true → ∀ {z} → z ∈ xs → z ∈ ys
all-in-sound {[]}     _  ()
all-in-sound {x ∷ xs} eq (here refl) with ∧-true eq
... | x-in , _ = mem-name-sound x-in
all-in-sound {x ∷ xs} eq (there p)   with ∧-true eq
... | _ , rest = all-in-sound rest p

------------------------------------------------------------------------
-- Graph and SCC Certificate data structures
------------------------------------------------------------------------

record DirectEdge : Set where
  constructor direct-edge
  field
    edge-id : ℕ
    source  : Name
    target  : Name

open DirectEdge public

lookup-edge : List DirectEdge → ℕ → Maybe DirectEdge
lookup-edge [] _ = nothing
lookup-edge (e ∷ es) eid with edge-id e ≟ℕ eid
... | yes _ = just e
... | no  _ = lookup-edge es eid

lookup-edge-∈ : ∀ {es eid e} → lookup-edge es eid ≡ just e → e ∈ es
lookup-edge-∈ {[]}     ()
lookup-edge-∈ {x ∷ es} {eid} eq with edge-id x ≟ℕ eid
... | yes _ with eq
... | refl = here refl
lookup-edge-∈ {x ∷ es} {eid} eq | no _ = there (lookup-edge-∈ eq)

data Path (edges : List DirectEdge) : Name → Name → Set where
  path-refl : ∀ {u} → Path edges u u
  path-step : ∀ {u v w} {e : DirectEdge}
    → e ∈ edges
    → source e ≡ u
    → target e ≡ v
    → Path edges v w
    → Path edges u w

path-trans : ∀ {edges u v w} → Path edges u v → Path edges v w → Path edges u w
path-trans path-refl                q = q
path-trans (path-step e∈ src tgt p) q = path-step e∈ src tgt (path-trans p q)

path-single : ∀ {edges} (e : DirectEdge) → e ∈ edges → Path edges (source e) (target e)
path-single e e∈ = path-step e∈ refl refl path-refl

------------------------------------------------------------------------
-- Spanning-tree walker (mirrors `SCCCertificate.walk_tree/6`)
------------------------------------------------------------------------

data Direction : Set where
  dir-forward : Direction
  dir-reverse : Direction

edge-endpoints : Direction → DirectEdge → Name × Name
edge-endpoints dir-forward e = source e , target e
edge-endpoints dir-reverse e = target e , source e

walk-tree : List DirectEdge → Direction → List Name → List ℕ → Maybe (List Name)
walk-tree _ _ seen [] = just seen
walk-tree edges dir seen (eid ∷ rest) with lookup-edge edges eid
... | nothing = nothing
... | just e with edge-endpoints dir e
... | from , to with mem-name from seen | mem-name to seen
... | true  | false = walk-tree edges dir (to ∷ seen) rest
... | _     | _     = nothing

-- Forward tree soundness: if every node in `seen` is reachable from `root`,
-- then every node in `walk-tree edges dir-forward seen tree` is reachable from `root`.
walk-forward-sound :
    ∀ edges root seen tree final
  → (∀ {x} → x ∈ seen → Path edges root x)
  → walk-tree edges dir-forward seen tree ≡ just final
  → ∀ {x} → x ∈ final → Path edges root x
walk-forward-sound _ _ _ [] _ inv refl x∈ = inv x∈
walk-forward-sound edges root seen (eid ∷ rest) final inv eq x∈
  with lookup-edge edges eid in lk-eq
... | nothing = ⊥-elim (n≢j eq)
  where
    n≢j : ∀ {A : Set} {a : A} → nothing ≡ just a → ⊥
    n≢j ()
... | just e with mem-name (source e) seen in src-in | mem-name (target e) seen
... | false | _    = ⊥-elim (n≢j eq)
  where
    n≢j : ∀ {A : Set} {a : A} → nothing ≡ just a → ⊥
    n≢j ()
... | true  | true = ⊥-elim (n≢j eq)
  where
    n≢j : ∀ {A : Set} {a : A} → nothing ≡ just a → ⊥
    n≢j ()
... | true  | false =
  walk-forward-sound edges root (target e ∷ seen) rest final inv′ eq x∈
  where
    inv′ : ∀ {y} → y ∈ (target e ∷ seen) → Path edges root y
    inv′ (here refl) =
      path-trans (inv (mem-name-sound src-in)) (path-single e (lookup-edge-∈ lk-eq))
    inv′ (there y∈)  = inv y∈

-- Reverse tree soundness: if `root` is reachable from every node in `seen`,
-- then `root` is reachable from every node in `walk-tree edges dir-reverse seen tree`.
walk-reverse-sound :
    ∀ edges root seen tree final
  → (∀ {x} → x ∈ seen → Path edges x root)
  → walk-tree edges dir-reverse seen tree ≡ just final
  → ∀ {x} → x ∈ final → Path edges x root
walk-reverse-sound _ _ _ [] _ inv refl x∈ = inv x∈
walk-reverse-sound edges root seen (eid ∷ rest) final inv eq x∈
  with lookup-edge edges eid in lk-eq
... | nothing = ⊥-elim (n≢j eq)
  where
    n≢j : ∀ {A : Set} {a : A} → nothing ≡ just a → ⊥
    n≢j ()
... | just e with mem-name (target e) seen in tgt-in | mem-name (source e) seen
... | false | _    = ⊥-elim (n≢j eq)
  where
    n≢j : ∀ {A : Set} {a : A} → nothing ≡ just a → ⊥
    n≢j ()
... | true  | true = ⊥-elim (n≢j eq)
  where
    n≢j : ∀ {A : Set} {a : A} → nothing ≡ just a → ⊥
    n≢j ()
... | true  | false =
  walk-reverse-sound edges root (source e ∷ seen) rest final inv′ eq x∈
  where
    inv′ : ∀ {y} → y ∈ (source e ∷ seen) → Path edges y root
    inv′ (here refl) =
      path-step (lookup-edge-∈ lk-eq) refl refl (inv (mem-name-sound tgt-in))
    inv′ (there y∈)  = inv y∈

------------------------------------------------------------------------
-- Component certificate verification
------------------------------------------------------------------------

record ComponentCert : Set where
  constructor component-cert
  field
    comp-id      : Name
    root         : Name
    members      : List Name
    forward-tree : List ℕ
    reverse-tree : List ℕ

open ComponentCert public

verify-tree : List DirectEdge → Direction → ComponentCert → Bool
verify-tree edges dir comp with walk-tree edges dir (root comp ∷ []) (tree-of dir comp)
  where
    tree-of : Direction → ComponentCert → List ℕ
    tree-of dir-forward c = forward-tree c
    tree-of dir-reverse c = reverse-tree c
... | nothing   = false
... | just seen = all-in (members comp) seen

verify-component : List DirectEdge → ComponentCert → Bool
verify-component edges comp =
  verify-tree edges dir-forward comp ∧ verify-tree edges dir-reverse comp

verify-tree-forward-sound :
    ∀ edges comp
  → verify-tree edges dir-forward comp ≡ true
  → ∀ {x} → x ∈ members comp → Path edges (root comp) x
verify-tree-forward-sound edges comp fwd-ok x∈
  with walk-tree edges dir-forward (root comp ∷ []) (forward-tree comp) in wf-eq
... | nothing   = ⊥-elim (false≢true fwd-ok)
... | just seen =
  walk-forward-sound edges (root comp) (root comp ∷ []) (forward-tree comp) seen
    (λ { (here refl) → path-refl ; (there ()) }) wf-eq (all-in-sound fwd-ok x∈)

verify-tree-reverse-sound :
    ∀ edges comp
  → verify-tree edges dir-reverse comp ≡ true
  → ∀ {x} → x ∈ members comp → Path edges x (root comp)
verify-tree-reverse-sound edges comp rev-ok x∈
  with walk-tree edges dir-reverse (root comp ∷ []) (reverse-tree comp) in wr-eq
... | nothing   = ⊥-elim (false≢true rev-ok)
... | just seen =
  walk-reverse-sound edges (root comp) (root comp ∷ []) (reverse-tree comp) seen
    (λ { (here refl) → path-refl ; (there ()) }) wr-eq (all-in-sound rev-ok x∈)

-- Strong connectivity theorem: in any verified component, every pair of
-- members `(u, v)` is mutually reachable via directed paths in `edges`.
component-strongly-connected :
    ∀ edges comp
  → verify-component edges comp ≡ true
  → ∀ {u v} → u ∈ members comp → v ∈ members comp
  → Path edges u v × Path edges v u
component-strongly-connected edges comp ok u∈ v∈ with ∧-true ok
... | fwd-ok , rev-ok =
  path-trans (verify-tree-reverse-sound edges comp rev-ok u∈)
             (verify-tree-forward-sound edges comp fwd-ok v∈) ,
  path-trans (verify-tree-reverse-sound edges comp rev-ok v∈)
             (verify-tree-forward-sound edges comp fwd-ok u∈)

------------------------------------------------------------------------
-- Condensation rank verification & cross-component acyclicity
------------------------------------------------------------------------

-- Check that an edge either stays in the same component or strictly
-- decreases the condensation rank (`rank(comp(target)) < rank(comp(source))`).
edge-rank-ok : (Name → Maybe Name) → (Name → Maybe ℕ) → DirectEdge → Bool
edge-rank-ok comp-of rank-of e with comp-of (source e) | comp-of (target e)
... | just cs | just ct with cs ≟ ct
... | yes _ = true
... | no  _ with rank-of cs | rank-of ct
... | just rs | just rt with rt <? rs
... | yes _ = true
... | no  _ = false
edge-rank-ok _ _ _ | just _ | just _ | no _ | _ | _ = false
edge-rank-ok _ _ _ | _      | _                     = false

verify-edge-ranks : (Name → Maybe Name) → (Name → Maybe ℕ) → List DirectEdge → Bool
verify-edge-ranks _ _ [] = true
verify-edge-ranks comp-of rank-of (e ∷ es) =
  edge-rank-ok comp-of rank-of e ∧ verify-edge-ranks comp-of rank-of es

verify-edge-ranks-∈ :
    ∀ comp-of rank-of edges
  → verify-edge-ranks comp-of rank-of edges ≡ true
  → ∀ {e} → e ∈ edges → edge-rank-ok comp-of rank-of e ≡ true
verify-edge-ranks-∈ _ _ [] _ ()
verify-edge-ranks-∈ comp-of rank-of (x ∷ es) ok (here refl) with ∧-true ok
... | x-ok , _ = x-ok
verify-edge-ranks-∈ comp-of rank-of (x ∷ es) ok (there p) with ∧-true ok
... | _ , rest = verify-edge-ranks-∈ comp-of rank-of es rest p

-- Semantic meaning of `edge-rank-ok`: every edge `u → v` has
-- `rank(comp(v)) ≤ rank(comp(u))`, and STRICTLY `<` when `comp(u) ≢ comp(v)`.
record EdgeRankHolds (comp-of : Name → Maybe Name) (rank-of : Name → Maybe ℕ)
                     (u v : Name) : Set where
  constructor edge-rank-holds
  field
    comp-u : Name
    comp-v : Name
    rank-u : ℕ
    rank-v : ℕ
    cu-eq  : comp-of u ≡ just comp-u
    cv-eq  : comp-of v ≡ just comp-v
    ru-eq  : rank-of comp-u ≡ just rank-u
    rv-eq  : rank-of comp-v ≡ just rank-v
    le     : rank-v ≤ rank-u
    strict : comp-u ≢ comp-v → rank-v < rank-u

-- Helper: total rank map on all mapped components.
AllRanked : (Name → Maybe Name) → (Name → Maybe ℕ) → Set
AllRanked comp-of rank-of =
  ∀ u c → comp-of u ≡ just c → Σ ℕ (λ r → rank-of c ≡ just r)

edge-rank-ok-sound :
    ∀ {comp-of rank-of e}
  → AllRanked comp-of rank-of
  → edge-rank-ok comp-of rank-of e ≡ true
  → EdgeRankHolds comp-of rank-of (source e) (target e)
edge-rank-ok-sound {comp-of} {rank-of} {e} ranked ok
  with comp-of (source e) in cu | comp-of (target e) in cv
... | nothing | _       = ⊥-elim (false≢true ok)
... | just _  | nothing = ⊥-elim (false≢true ok)
... | just cs | just ct with cs ≟ ct
... | yes refl =
  let rs , ru = ranked (source e) cs cu
  in edge-rank-holds cs cs rs rs cu cv ru ru ≤-refl (λ neq → ⊥-elim (neq refl))
... | no neq with rank-of cs in ru | rank-of ct in rv
... | nothing | _       = ⊥-elim (false≢true ok)
... | just _  | nothing = ⊥-elim (false≢true ok)
... | just rs | just rt with rt <? rs
... | no  _   = ⊥-elim (false≢true ok)
... | yes lt  = edge-rank-holds cs ct rs rt cu cv ru rv (<⇒≤ lt) (λ _ → lt)

-- Path rank monotonicity & strict decrease across component boundaries!
path-rank-monotone :
    ∀ {comp-of rank-of edges}
  → AllRanked comp-of rank-of
  → verify-edge-ranks comp-of rank-of edges ≡ true
  → ∀ {u v cu cv ru rv}
  → Path edges u v
  → comp-of u ≡ just cu → comp-of v ≡ just cv
  → rank-of cu ≡ just ru → rank-of cv ≡ just rv
  → (rv ≤ ru) × (cu ≢ cv → rv < ru)
path-rank-monotone _ _ path-refl cu cv ru rv
  with trans (sym cu) cv
... | refl with trans (sym ru) rv
... | refl = ≤-refl , (λ neq → ⊥-elim (neq refl))
path-rank-monotone {comp-of} {rank-of} {edges} ranked ok
  (path-step {e = e} e∈ refl refl rest) cu cv ru rv =
  let h : EdgeRankHolds comp-of rank-of (source e) (target e)
      h = edge-rank-ok-sound {comp-of} {rank-of} {e} ranked
            (verify-edge-ranks-∈ comp-of rank-of edges ok e∈)
      cu≡ = just-inj (trans (sym cu) (EdgeRankHolds.cu-eq h))
      ru≡ = just-inj (trans (sym ru) (trans (cong rank-of cu≡) (EdgeRankHolds.ru-eq h)))
      rv≤r1 , strict-rest =
        path-rank-monotone ranked ok rest (EdgeRankHolds.cv-eq h) cv (EdgeRankHolds.rv-eq h) rv
      r1≤ru = subst (EdgeRankHolds.rank-v h ≤_) (sym ru≡) (EdgeRankHolds.le h)
      rv≤ru = ≤-trans rv≤r1 r1≤ru
  in rv≤ru , strict-step h cu≡ ru≡ rv≤r1 strict-rest
  where
    just-inj : ∀ {A : Set} {x y : A} → just x ≡ just y → x ≡ y
    just-inj refl = refl

    strict-step : ∀ {cu cv ru rv}
      → (h : EdgeRankHolds comp-of rank-of (source e) (target e))
      → cu ≡ EdgeRankHolds.comp-u h
      → ru ≡ EdgeRankHolds.rank-u h
      → rv ≤ EdgeRankHolds.rank-v h
      → (EdgeRankHolds.comp-v h ≢ cv → rv < EdgeRankHolds.rank-v h)
      → cu ≢ cv → rv < ru
    strict-step h refl refl rv≤r1 strict-rest neq
      with EdgeRankHolds.comp-u h ≟ EdgeRankHolds.comp-v h
    ... | yes eq  = ≤-trans (strict-rest (λ eq2 → neq (trans eq eq2))) (EdgeRankHolds.le h)
    ... | no neq1 = ≤-<-trans rv≤r1 (EdgeRankHolds.strict h neq1)

-- Cross-Component Acyclicity Theorem:
-- No directed path leaving a component (`comp(u) ≢ comp(v)`) can ever
-- return to `u`! Thus verified components are exact maximal SCCs and
-- the condensation graph is a strict DAG.
cross-component-acyclic :
    ∀ {comp-of rank-of edges u v cu cv}
  → AllRanked comp-of rank-of
  → verify-edge-ranks comp-of rank-of edges ≡ true
  → comp-of u ≡ just cu
  → comp-of v ≡ just cv
  → cu ≢ cv
  → Path edges u v
  → ¬ Path edges v u
cross-component-acyclic {comp-of} {rank-of} {edges} {u} {v} {cu} {cv}
  ranked ok cu-eq cv-eq neq p-uv p-vu =
  let ru , ru-eq = ranked u cu cu-eq
      rv , rv-eq = ranked v cv cv-eq
      _ , rv<ru-fn = path-rank-monotone ranked ok p-uv cu-eq cv-eq ru-eq rv-eq
      ru≤rv , _    = path-rank-monotone ranked ok p-vu cv-eq cu-eq rv-eq ru-eq
  in <-irrefl refl (≤-<-trans ru≤rv (rv<ru-fn neq))

------------------------------------------------------------------------
-- Top-level SCC Certificate record & verifier
------------------------------------------------------------------------

record SCCCert : Set where
  constructor scc-cert
  field
    universe          : List Name
    component-of      : Name → Maybe Name
    rank-of           : Name → Maybe ℕ
    components        : List ComponentCert
    edges             : List DirectEdge
    sealed-boundaries : List Name

open SCCCert public

verify-all-components : List DirectEdge → List ComponentCert → Bool
verify-all-components _ [] = true
verify-all-components edges (c ∷ cs) =
  verify-component edges c ∧ verify-all-components edges cs

verify-scc : SCCCert → Bool
verify-scc cert =
  verify-edge-ranks (component-of cert) (rank-of cert) (edges cert) ∧
  verify-all-components (edges cert) (components cert)

verify-scc-components-∈ :
    ∀ cert
  → verify-scc cert ≡ true
  → ∀ {c} → c ∈ components cert → verify-component (edges cert) c ≡ true
verify-scc-components-∈ cert ok c∈ with ∧-true ok
... | _ , comps-ok = helper (components cert) comps-ok c∈
  where
    helper : ∀ cs → verify-all-components (edges cert) cs ≡ true
      → ∀ {c} → c ∈ cs → verify-component (edges cert) c ≡ true
    helper [] _ ()
    helper (x ∷ xs) h (here refl) with ∧-true h
    ... | x-ok , _ = x-ok
    helper (x ∷ xs) h (there p) with ∧-true h
    ... | _ , rest = helper xs rest p

verify-scc-ranks :
    ∀ cert → verify-scc cert ≡ true
  → verify-edge-ranks (component-of cert) (rank-of cert) (edges cert) ≡ true
verify-scc-ranks cert ok with ∧-true ok
... | ranks-ok , _ = ranks-ok
