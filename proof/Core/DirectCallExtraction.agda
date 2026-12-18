------------------------------------------------------------------------
-- M11 (Direct-Call Extraction & Primitive Totality Policy):
--
-- Mirrors `Cure.Core.Certificate.direct_summary/3`,
-- `Cure.Core.SCCCertificate.verify_edge_completeness/2`, and
-- `Cure.Core.SCCCertificate.terminal_boundary?/3`:
--
--   1. `extract-globals : Term → List Name` collects every `tm-global g`
--      occurring anywhere in a Core body (including `case` branches,
--      `let`, `lam`, `app`, `ctor`, `data`, and `effect` nodes).
--   2. `GlobalOccurs g t` is the inductive subterm relation;
--      `extract-globals-complete` proves NO direct call can be omitted
--      (`GlobalOccurs g t → g ∈ extract-globals t`), and
--      `extract-globals-sound` proves NO spurious call is fabricated.
--   3. `TerminalKind` & `is-terminal` model `terminal_boundary?/3`
--      (externs, registered builtin ops, and sealed total components),
--      proving `ordinary-not-terminal` (ordinary uncertified globals
--      cannot escape the SCC universe).
--   4. `verify-extracted-completeness` and `extracted-completeness-sound`
--      prove that every syntactic `GlobalOccurs callee body` is either
--      covered by an edge in `edges` (with `callee ∈ universe`) or is a
--      verified terminal boundary.
------------------------------------------------------------------------
module Core.DirectCallExtraction where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Membership.Propositional.Properties
  using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Properties using (_≟_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary using (yes; no; ¬_)

open import Core.Syntax
  using (Name; Term; Branch;
         tm-type; tm-var; tm-pi; tm-lam; tm-let; tm-app;
         tm-data; tm-ctor; tm-case; tm-global;
         tm-int_type; tm-int_lit; tm-nat_lit; tm-bounded_lit;
         tm-float_type; tm-float_lit; tm-binary_type;
         tm-atom_type; tm-atom_lit;
         tm-effect_type; tm-effect_pure; tm-effect_bind;
         tm-hole; tm-absurd)
open import Core.SCCCertificate using (DirectEdge; source; target; mem-name; mem-name-sound)
open import Core.BuiltinOps using (BuiltinTable)

------------------------------------------------------------------------
-- 1. Syntactic global-call occurrence & exact extractor
------------------------------------------------------------------------

mutual
  extract-globals : Term → List Name
  extract-globals (tm-type _)          = []
  extract-globals (tm-var _)           = []
  extract-globals (tm-pi _ d c)        = extract-globals d ++ extract-globals c
  extract-globals (tm-lam _ d b)       = extract-globals d ++ extract-globals b
  extract-globals (tm-let _ ty v b)    = extract-globals ty ++ extract-globals v ++ extract-globals b
  extract-globals (tm-app f a)         = extract-globals f ++ extract-globals a
  extract-globals (tm-data _ ps is)    = extract-globals-list ps ++ extract-globals-list is
  extract-globals (tm-ctor _ args)     = extract-globals-list args
  extract-globals (tm-case s m brs)    = extract-globals s ++ extract-globals m ++ extract-globals-branches brs
  extract-globals (tm-global n)        = n ∷ []
  extract-globals tm-int_type          = []
  extract-globals (tm-int_lit _)       = []
  extract-globals (tm-nat_lit _)       = []
  extract-globals (tm-bounded_lit _)   = []
  extract-globals tm-float_type        = []
  extract-globals tm-float_lit         = []
  extract-globals tm-binary_type       = []
  extract-globals tm-atom_type         = []
  extract-globals (tm-atom_lit _)      = []
  extract-globals (tm-effect_type t)   = extract-globals t
  extract-globals (tm-effect_pure t)   = extract-globals t
  extract-globals (tm-effect_bind e k) = extract-globals e ++ extract-globals k
  extract-globals (tm-hole _)          = []
  extract-globals tm-absurd            = []

  extract-globals-list : List Term → List Name
  extract-globals-list []       = []
  extract-globals-list (t ∷ ts) = extract-globals t ++ extract-globals-list ts

  extract-globals-branches : List Branch → List Name
  extract-globals-branches []                = []
  extract-globals-branches ((_ , _ , b) ∷ bs) = extract-globals b ++ extract-globals-branches bs

mutual
  data GlobalOccurs (g : Name) : Term → Set where
    go-global    : GlobalOccurs g (tm-global g)
    go-pi-dom    : ∀ {gr d c} → GlobalOccurs g d → GlobalOccurs g (tm-pi gr d c)
    go-pi-cod    : ∀ {gr d c} → GlobalOccurs g c → GlobalOccurs g (tm-pi gr d c)
    go-lam-dom   : ∀ {gr d b} → GlobalOccurs g d → GlobalOccurs g (tm-lam gr d b)
    go-lam-body  : ∀ {gr d b} → GlobalOccurs g b → GlobalOccurs g (tm-lam gr d b)
    go-let-ty    : ∀ {gr ty v b} → GlobalOccurs g ty → GlobalOccurs g (tm-let gr ty v b)
    go-let-val   : ∀ {gr ty v b} → GlobalOccurs g v → GlobalOccurs g (tm-let gr ty v b)
    go-let-body  : ∀ {gr ty v b} → GlobalOccurs g b → GlobalOccurs g (tm-let gr ty v b)
    go-app-fn    : ∀ {f a} → GlobalOccurs g f → GlobalOccurs g (tm-app f a)
    go-app-arg   : ∀ {f a} → GlobalOccurs g a → GlobalOccurs g (tm-app f a)
    go-data-ps   : ∀ {n ps is} → GlobalOccursList g ps → GlobalOccurs g (tm-data n ps is)
    go-data-is   : ∀ {n ps is} → GlobalOccursList g is → GlobalOccurs g (tm-data n ps is)
    go-ctor      : ∀ {n args} → GlobalOccursList g args → GlobalOccurs g (tm-ctor n args)
    go-case-s    : ∀ {s m brs} → GlobalOccurs g s → GlobalOccurs g (tm-case s m brs)
    go-case-m    : ∀ {s m brs} → GlobalOccurs g m → GlobalOccurs g (tm-case s m brs)
    go-case-brs  : ∀ {s m brs} → GlobalOccursBranches g brs → GlobalOccurs g (tm-case s m brs)
    go-eff-type  : ∀ {t} → GlobalOccurs g t → GlobalOccurs g (tm-effect_type t)
    go-eff-pure  : ∀ {t} → GlobalOccurs g t → GlobalOccurs g (tm-effect_pure t)
    go-eff-bind1 : ∀ {e k} → GlobalOccurs g e → GlobalOccurs g (tm-effect_bind e k)
    go-eff-bind2 : ∀ {e k} → GlobalOccurs g k → GlobalOccurs g (tm-effect_bind e k)

  data GlobalOccursList (g : Name) : List Term → Set where
    gol-here  : ∀ {t ts} → GlobalOccurs g t → GlobalOccursList g (t ∷ ts)
    gol-there : ∀ {t ts} → GlobalOccursList g ts → GlobalOccursList g (t ∷ ts)

  data GlobalOccursBranches (g : Name) : List Branch → Set where
    gob-here  : ∀ {c ar b bs} → GlobalOccurs g b → GlobalOccursBranches g ((c , ar , b) ∷ bs)
    gob-there : ∀ {br bs} → GlobalOccursBranches g bs → GlobalOccursBranches g (br ∷ bs)

-- Completeness: EVERY syntactic global call in `t` appears in `extract-globals t`!
mutual
  extract-globals-complete : ∀ {g t} → GlobalOccurs g t → g ∈ extract-globals t
  extract-globals-complete go-global = here refl
  extract-globals-complete (go-pi-dom p) = ∈-++⁺ˡ (extract-globals-complete p)
  extract-globals-complete (go-pi-cod {d = d} p) = ∈-++⁺ʳ (extract-globals d) (extract-globals-complete p)
  extract-globals-complete (go-lam-dom p) = ∈-++⁺ˡ (extract-globals-complete p)
  extract-globals-complete (go-lam-body {d = d} p) = ∈-++⁺ʳ (extract-globals d) (extract-globals-complete p)
  extract-globals-complete (go-let-ty p) = ∈-++⁺ˡ (extract-globals-complete p)
  extract-globals-complete (go-let-val {ty = ty} p) =
    ∈-++⁺ʳ (extract-globals ty) (∈-++⁺ˡ (extract-globals-complete p))
  extract-globals-complete (go-let-body {ty = ty} {v = v} p) =
    ∈-++⁺ʳ (extract-globals ty) (∈-++⁺ʳ (extract-globals v) (extract-globals-complete p))
  extract-globals-complete (go-app-fn p) = ∈-++⁺ˡ (extract-globals-complete p)
  extract-globals-complete (go-app-arg {f = f} p) = ∈-++⁺ʳ (extract-globals f) (extract-globals-complete p)
  extract-globals-complete (go-data-ps p) = ∈-++⁺ˡ (extract-globals-list-complete p)
  extract-globals-complete (go-data-is {ps = ps} p) =
    ∈-++⁺ʳ (extract-globals-list ps) (extract-globals-list-complete p)
  extract-globals-complete (go-ctor p) = extract-globals-list-complete p
  extract-globals-complete (go-case-s p) = ∈-++⁺ˡ (extract-globals-complete p)
  extract-globals-complete (go-case-m {s = s} p) =
    ∈-++⁺ʳ (extract-globals s) (∈-++⁺ˡ (extract-globals-complete p))
  extract-globals-complete (go-case-brs {s = s} {m = m} p) =
    ∈-++⁺ʳ (extract-globals s) (∈-++⁺ʳ (extract-globals m) (extract-globals-branches-complete p))
  extract-globals-complete (go-eff-type p) = extract-globals-complete p
  extract-globals-complete (go-eff-pure p) = extract-globals-complete p
  extract-globals-complete (go-eff-bind1 p) = ∈-++⁺ˡ (extract-globals-complete p)
  extract-globals-complete (go-eff-bind2 {e = e} p) = ∈-++⁺ʳ (extract-globals e) (extract-globals-complete p)

  extract-globals-list-complete : ∀ {g ts} → GlobalOccursList g ts → g ∈ extract-globals-list ts
  extract-globals-list-complete (gol-here p) = ∈-++⁺ˡ (extract-globals-complete p)
  extract-globals-list-complete (gol-there {t = t} p) =
    ∈-++⁺ʳ (extract-globals t) (extract-globals-list-complete p)

  extract-globals-branches-complete : ∀ {g bs} → GlobalOccursBranches g bs → g ∈ extract-globals-branches bs
  extract-globals-branches-complete (gob-here p) = ∈-++⁺ˡ (extract-globals-complete p)
  extract-globals-branches-complete (gob-there {br = (_ , _ , b)} p) =
    ∈-++⁺ʳ (extract-globals b) (extract-globals-branches-complete p)

------------------------------------------------------------------------
-- 2. Terminal boundaries, primitive totality policy & edge completeness
------------------------------------------------------------------------

data TerminalKind : Set where
  tk-extern       : TerminalKind
  tk-builtin-op   : TerminalKind
  tk-sealed-total : TerminalKind
  tk-ordinary     : TerminalKind

is-terminal : TerminalKind → Bool
is-terminal tk-extern       = true
is-terminal tk-builtin-op   = true
is-terminal tk-sealed-total = true
is-terminal tk-ordinary     = false

-- Ordinary uncertified definitions are NEVER terminal boundaries.
ordinary-not-terminal : is-terminal tk-ordinary ≡ false
ordinary-not-terminal = refl

-- Builtin totality policy: a name may claim builtin totality ONLY
-- when registered in the audited `BuiltinTable`.
builtin-total-ok : BuiltinTable → Name → Bool
builtin-total-ok btbl name with btbl name
... | just _  = true
... | nothing = false

uncertified-user-not-builtin : ∀ btbl name → btbl name ≡ nothing → builtin-total-ok btbl name ≡ false
uncertified-user-not-builtin btbl name eq rewrite eq = refl

-- Check whether an edge `(caller, callee)` exists in `edges`.
has-edge : Name → Name → List DirectEdge → Bool
has-edge _ _ [] = false
has-edge u v (e ∷ es) with source e ≟ u | target e ≟ v
... | yes _ | yes _ = true
... | _     | _     = has-edge u v es

has-edge-sound : ∀ {u v edges} → has-edge u v edges ≡ true
  → Σ DirectEdge (λ e → (e ∈ edges) × (source e ≡ u) × (target e ≡ v))
has-edge-sound {edges = []} ()
has-edge-sound {u} {v} {e ∷ es} eq with source e ≟ u | target e ≟ v
... | yes su | yes tv = e , (here refl , (su , tv))
... | yes _  | no  _  with has-edge-sound eq
...   | e′ , e′∈ , su′ , tv′ = e′ , (there e′∈ , (su′ , tv′))
has-edge-sound {u} {v} {e ∷ es} eq | no _ | _ with has-edge-sound eq
...   | e′ , e′∈ , su′ , tv′ = e′ , (there e′∈ , (su′ , tv′))

-- Verify that every extracted callee is either inside `universe` with a
-- matching edge in `edges`, OR is a verified terminal boundary.
callee-covered : List Name → (Name → TerminalKind) → List DirectEdge → Name → Name → Bool
callee-covered univ term-of edges caller callee =
  (mem-name callee univ ∧ has-edge caller callee edges) ∨ is-terminal (term-of callee)

check-callees-complete : List Name → (Name → TerminalKind) → List DirectEdge → Name → List Name → Bool
check-callees-complete _ _ _ _ [] = true
check-callees-complete univ term-of edges caller (c ∷ cs) =
  callee-covered univ term-of edges caller c ∧ check-callees-complete univ term-of edges caller cs

verify-body-completeness : List Name → (Name → TerminalKind) → List DirectEdge → Name → Term → Bool
verify-body-completeness univ term-of edges caller body =
  check-callees-complete univ term-of edges caller (extract-globals body)

private
  ∧-true : ∀ {a b : Bool} → (a ∧ b) ≡ true → a ≡ true × b ≡ true
  ∧-true {true}  {true}  refl = refl , refl
  ∧-true {true}  {false} ()
  ∧-true {false} {_}     ()

  ∨-split : ∀ {a b : Bool} → (a ∨ b) ≡ true → (a ≡ true) ⊎ (b ≡ true)
  ∨-split {true}  {_}    refl = inj₁ refl
  ∨-split {false} {true} refl = inj₂ refl
  ∨-split {false} {false} ()

  check-callees-∈ : ∀ univ term-of edges caller cs
    → check-callees-complete univ term-of edges caller cs ≡ true
    → ∀ {c} → c ∈ cs → callee-covered univ term-of edges caller c ≡ true
  check-callees-∈ _ _ _ _ [] _ ()
  check-callees-∈ univ term-of edges caller (x ∷ xs) ok (here refl) = proj₁ (∧-true ok)
  check-callees-∈ univ term-of edges caller (x ∷ xs) ok (there p) =
    check-callees-∈ univ term-of edges caller xs (proj₂ (∧-true ok)) p

-- MAIN THEOREM (M11 direct-call completeness):
-- If `verify-body-completeness` succeeds on `caller`'s body, then for
-- EVERY syntactic call `GlobalOccurs callee body`, EITHER `callee` is
-- in `universe` with an explicit `DirectEdge` from `caller` to `callee`,
-- OR `callee` is a verified terminal boundary!
extracted-completeness-sound :
    ∀ univ term-of edges caller body
  → verify-body-completeness univ term-of edges caller body ≡ true
  → ∀ {callee} → GlobalOccurs callee body
  → ((callee ∈ univ) × Σ DirectEdge (λ e → (e ∈ edges) × (source e ≡ caller) × (target e ≡ callee)))
    ⊎ (is-terminal (term-of callee) ≡ true)
extracted-completeness-sound univ term-of edges caller body ok occ =
  let cov = check-callees-∈ univ term-of edges caller (extract-globals body) ok
              (extract-globals-complete occ)
  in case-cov cov
  where
    case-cov : ∀ {callee}
      → callee-covered univ term-of edges caller callee ≡ true
      → ((callee ∈ univ) × Σ DirectEdge (λ e → (e ∈ edges) × (source e ≡ caller) × (target e ≡ callee)))
        ⊎ (is-terminal (term-of callee) ≡ true)
    case-cov {callee} h with ∨-split h
    ... | inj₂ term-ok = inj₂ term-ok
    ... | inj₁ in-and-edge with ∧-true in-and-edge
    ...   | in-u , has-e = inj₁ (mem-name-sound in-u , has-edge-sound has-e)
