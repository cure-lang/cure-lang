{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- Positive and negative controls for G2 (`Core.ProducerCorrespondence`
-- and `Core.G2Admission`).
------------------------------------------------------------------------
module Proof.G2CorrespondenceExamples where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥)
open import Data.List using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import Core.ProducerCorrespondence as PC
import Core.G2Admission as G2
import Core.HostTable as HT
import Fixtures.ExecutableCertificate as Produced
import Proof.CheckedAdmissionExamples as CA
import Proof.ReleaseAdmissionExamples as RAE

------------------------------------------------------------------------
-- 1. Valid host registry matching the verified `Loop#loop` fixture.
------------------------------------------------------------------------

valid-env : PC.ElixirEnv
valid-env = PC.elixir-env
  ( ("Loop#Nat" , PC.family-entry "Loop#Nat" ("Loop#Zero" ∷ "Loop#Succ" ∷ []) false) ∷ [] )
  ( ("Loop#Zero" , "Loop#Nat") ∷ ("Loop#Succ" , "Loop#Nat") ∷ [] )
  ( ("Loop#loop" , PC.global-entry "Loop#loop" true) ∷ [] )
  []
  []
  []
  ( "Loop#loop" ∷ [] )
  ( "Loop#loop" ∷ [] )

IsJust : ∀ {A : Set} → Maybe A → Set
IsJust (just _) = ⊤
IsJust nothing  = ⊥

extract : ∀ {A : Set} (m : Maybe A) → IsJust m → A
extract (just x) tt = x

-- Positive control: `capture-env` succeeds and preserves family & global lookup.
valid-captured : PC.CapturedSnapshot valid-env
valid-captured = extract (PC.capture-env valid-env) tt

valid-family-lookup : HT.host-lookup "Loop#Nat" (PC.family-table valid-captured)
  ≡ just (PC.family-entry "Loop#Nat" ("Loop#Zero" ∷ "Loop#Succ" ∷ []) false)
valid-family-lookup = refl

valid-global-lookup : HT.host-lookup "Loop#loop" (PC.global-table valid-captured)
  ≡ just (PC.global-entry "Loop#loop" true)
valid-global-lookup = refl

-- Positive control: G2 receipt binds host capture directly to the verified
-- `ReleaseReceipt` for `"Loop#loop"` at its original goal `tm-atom_type`.
g2-positive : G2.G2Receipt valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#loop"
g2-positive = record
  { captured = valid-captured
  ; in-host  = here refl
  ; receipt  = RAE.loop-receipt
  }

------------------------------------------------------------------------
-- 2. Fail-closed negative controls.
------------------------------------------------------------------------

-- Corrupted env with a non-empty builtins list is rejected.
env-with-builtin : PC.ElixirEnv
env-with-builtin = record valid-env { builtins = "Std#Int" ∷ [] }

rejects-builtin-env : PC.capture-env env-with-builtin ≡ nothing
rejects-builtin-env = PC.capture-rejects-builtins env-with-builtin refl

-- Corrupted env with an unknown constructor owner is rejected.
env-unknown-owner : PC.ElixirEnv
env-unknown-owner = record valid-env { ctor-to-family = ("Loop#Ghost" , "Loop#Missing") ∷ [] }

rejects-unknown-owner : PC.capture-env env-unknown-owner ≡ nothing
rejects-unknown-owner = refl

-- Corrupted env where certified global is absent from defs is rejected.
env-dropped-global : PC.ElixirEnv
env-dropped-global = record valid-env { defs = [] }

rejects-dropped-global : PC.capture-env env-dropped-global ≡ nothing
rejects-dropped-global = refl

-- Corrupted env where certified is not a subset of totality-certified is rejected.
env-inconsistent-cert : PC.ElixirEnv
env-inconsistent-cert = record valid-env { totality-certified = [] }

rejects-inconsistent-cert : PC.capture-env env-inconsistent-cert ≡ nothing
rejects-inconsistent-cert = refl

-- G2 driver rejects when requested name is missing from host `defs`.
g2-rejects-missing-name :
  G2.admit-g2 valid-env CA.recursive Produced.table CA.Recursive.characters "Loop#absent" ≡ nothing
g2-rejects-missing-name = refl
