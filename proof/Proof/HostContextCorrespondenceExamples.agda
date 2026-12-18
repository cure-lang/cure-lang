------------------------------------------------------------------------
-- M3 Host Context Correspondence: Positive & Negative Controls
------------------------------------------------------------------------
module Proof.HostContextCorrespondenceExamples where

open import Data.Fin using (zero; suc)
open import Data.List using ([]; _∷_)
open import Data.Maybe using (just; nothing)
open import Data.Nat using (z≤n; s≤s)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Core.Grade using (erased; linear; unrestricted)
import Core.ClosureEval as E
import Core.ClosureContext as CC
open import Core.HostContextCorrespondence
  using (HostContext; host-empty; host-extend; host-extend-def;
         host-lookup; host-grade; host-neutral-env; hc-env; hc-length;
         ContextRel; empty-corresponds; extend-corresponds; extend-def-corresponds;
         lookup-corresponds; grade-corresponds; lookup-oob-nothing;
         OpaqueBuilt; ob-empty; ob-extend; opaque-only-is-neutral-env;
         host-defined-survives-extend)

-- Positive 1: Opaque-only 2-variable context matches `neutral_env(2)` and `Store`.
hc-opaque-2 : HostContext ⊤
hc-opaque-2 =
  host-extend (host-extend (host-empty tt) E.v-atom-type linear) E.v-atom-type erased

sc-opaque-2 : CC.Store tt 2
sc-opaque-2 =
  CC.extend-opaque (CC.extend-opaque (CC.empty tt) E.v-atom-type linear) E.v-atom-type erased

rel-opaque-2 : ContextRel hc-opaque-2 sc-opaque-2
rel-opaque-2 = extend-corresponds E.v-atom-type erased
                 (extend-corresponds E.v-atom-type linear (empty-corresponds tt))

ob-opaque-2 : OpaqueBuilt tt hc-opaque-2
ob-opaque-2 = ob-extend (ob-extend ob-empty)

opaque-2-is-neutral : hc-env hc-opaque-2 ≡ host-neutral-env 2
opaque-2-is-neutral = opaque-only-is-neutral-env ob-opaque-2

opaque-2-grade-0 : host-grade hc-opaque-2 0 ≡ just erased
opaque-2-grade-0 = grade-corresponds rel-opaque-2 zero

opaque-2-grade-1 : host-grade hc-opaque-2 1 ≡ just linear
opaque-2-grade-1 = grade-corresponds rel-opaque-2 (suc zero)

-- Positive 2: Defined local survives subsequent opaque extension intact.
def-val : E.Value
def-val = E.v-atom "ok"

hc-mixed : HostContext ⊤
hc-mixed =
  host-extend (host-extend-def (host-empty tt) E.v-atom-type def-val) E.v-atom-type unrestricted

sc-mixed : CC.Store tt 2
sc-mixed =
  CC.extend-opaque (CC.defined (CC.empty tt) E.v-atom-type def-val) E.v-atom-type unrestricted

rel-mixed : ContextRel hc-mixed sc-mixed
rel-mixed = extend-corresponds E.v-atom-type unrestricted
              (extend-def-corresponds E.v-atom-type def-val (empty-corresponds tt))

mixed-survives :
  Core.HostContextCorrespondence.list-at (hc-env hc-mixed) 1 ≡ just def-val
mixed-survives = host-defined-survives-extend (host-empty tt) E.v-atom-type def-val E.v-atom-type unrestricted

-- Negative control: out-of-bounds lookup returns `nothing`.
oob-lookup-2 : host-lookup hc-opaque-2 2 ≡ nothing
oob-lookup-2 = lookup-oob-nothing rel-opaque-2 2 (s≤s (s≤s z≤n))
