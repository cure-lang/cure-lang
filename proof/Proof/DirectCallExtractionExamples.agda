------------------------------------------------------------------------
-- M11 Direct-Call Extraction & Primitive Totality: Positive & Negative
-- Controls
------------------------------------------------------------------------
module Proof.DirectCallExtractionExamples where

open import Data.Bool using (true; false)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_,_)
open import Data.String.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (yes; no)

open import Core.Syntax
  using (Name; Term; tm-var; tm-app; tm-case; tm-global; tm-int_type)
open import Core.SCCCertificate using (DirectEdge; direct-edge)
open import Core.BuiltinOps using (BuiltinTable; op-add)
open import Core.DirectCallExtraction
  using (extract-globals; GlobalOccurs; go-global; go-case-brs; gob-here; go-app-fn;
         TerminalKind; tk-builtin-op; tk-sealed-total; tk-ordinary;
         builtin-total-ok; uncertified-user-not-builtin;
         verify-body-completeness; extracted-completeness-sound)

------------------------------------------------------------------------
-- Fixtures
------------------------------------------------------------------------

-- Body of `M#f`: `case x of | C0 => int_add x | C1 => M#f x`
body-f : Term
body-f =
  tm-case (tm-var 0) tm-int_type
    ( ("C0" , 0 , tm-app (tm-global "int_add") (tm-var 0))
    ∷ ("C1" , 0 , tm-app (tm-global "M#f") (tm-var 0))
    ∷ [] )

term-of : Name → TerminalKind
term-of n with n ≟ "int_add"
... | yes _ = tk-builtin-op
... | no  _ = tk-ordinary

edges-f : Data.List.List DirectEdge
edges-f = direct-edge 0 "M#f" "M#f" ∷ []

------------------------------------------------------------------------
-- Positive controls
------------------------------------------------------------------------

-- 1. All calls (including inside `case` branches) are extracted:
extracts-both : extract-globals body-f ≡ "int_add" ∷ "M#f" ∷ []
extracts-both = refl

-- 2. Body completeness succeeds (`M#f` in universe with edge, `int_add` builtin terminal):
body-f-complete : verify-body-completeness ("M#f" ∷ []) term-of edges-f "M#f" body-f ≡ true
body-f-complete = refl

------------------------------------------------------------------------
-- Negative controls
------------------------------------------------------------------------

-- 1. Omitting the self-edge `M#f → M#f` fails completeness:
omitted-self-edge-rejected :
  verify-body-completeness ("M#f" ∷ []) term-of [] "M#f" body-f ≡ false
omitted-self-edge-rejected = refl

-- 2. Calling an ordinary uncertified global outside the universe fails:
body-with-escape : Term
body-with-escape = tm-app (tm-global "M#secret") (tm-var 0)

escaped-ordinary-rejected :
  verify-body-completeness ("M#f" ∷ []) term-of edges-f "M#f" body-with-escape ≡ false
escaped-ordinary-rejected = refl

-- 3. Arbitrary user global cannot claim primitive totality:
btbl : BuiltinTable
btbl n with n ≟ "int_add"
... | yes _ = just op-add
... | no  _ = nothing

user-not-builtin : builtin-total-ok btbl "M#f" ≡ false
user-not-builtin = uncertified-user-not-builtin btbl "M#f" refl
