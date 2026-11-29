{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- M3b: Native typing replay for closure-valued semantic contexts
-- (`Core.ClosureContext`). Mirrors `Core.FlatContextTyping`, checking
-- every environment image (including closures, constructors, canonical
-- data, and residual cases) at its substituted native type using
-- explicit per-slot `NativeRecipe` witnesses, and deriving a coherent
-- native substitution and transport theorem.
------------------------------------------------------------------------
module Core.ClosureContextTyping where

open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc)
import Data.Fin as Fin
import Data.Vec as V
open import Data.Vec using (Vec; []; _∷_)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Core.Syntax
open import Core.Grade using (Grade)
open import Core.Universe using (Level)
open import Core.Typing using (Ctx; ⟨⟩; extend; lookup)
open import Core.NativeRecipe using (Recipe; r-leaf)
import Core.ClosureEval as E
import Core.ClosureScope as S
import Core.ClosureContext as CC
import Core.FlatContextTyping as FlatTyping
import Core.CheckedAdmission as Admission
import Core.LocalFrame as Substitution
import Proof.DependentCoherence as Coherence
import Proof.DependentGeneralTransport as General
import Proof.ClosureEvaluation as M

module Replay {source table certificate-chars}
  (source-checked : Admission.Checked source table certificate-chars) where
  module C = Admission.Checked source-checked
  module N = C.W.N
  module D = C.W.G.D
  module Frames = Coherence.NativeFrames C.W.ind C.W.sig C.W.M.conversion
  module Transport = General.General C.W.ind C.W.sig C.W.M.conversion
  module T = Transport.Valid C.valid

  data Typed : ∀ {n} {ctx : CC.Store source n} {Γ : Ctx n} → CC.Built ctx Γ → Set where
    t-empty : Typed CC.b-empty
    t-opaque : ∀ {n} {ctx : CC.Store source n} {Γ ty term grade level}
      {built : CC.Built ctx Γ} {admitted : CC.Admitted n ty term}
      → Typed built → Scoped n term → N._⊢_⇒_ Γ term (tm-type level)
      → Typed (CC.b-opaque built admitted grade)
    t-defined : ∀ {n} {ctx : CC.Store source n} {Γ ty term value quoted level}
      {built : CC.Built ctx Γ} {admitted : CC.Admitted n ty term}
      {val-admitted : CC.Admitted n value quoted}
      → Typed built → Scoped n term → N._⊢_⇒_ Γ term (tm-type level)
      → N._⊢_⇒_ Γ quoted term
      → Typed (CC.b-defined built admitted val-admitted)

  typed-wf : ∀ {n} {ctx : CC.Store source n} {Γ : Ctx n} {built : CC.Built ctx Γ}
    → Typed built → N.WellFormed Γ
  typed-wf t-empty = N.wf[]
  typed-wf (t-opaque before scoped-ty kind) = N.wf∷ (typed-wf before) scoped-ty kind
  typed-wf (t-defined before scoped-ty kind value) = N.wf∷ (typed-wf before) scoped-ty kind

  record Frame : Set where
    field
      size : ℕ
      store : CC.Store source size
      context : Ctx size
      built : CC.Built store context
      typing : Typed built
    well-formed : N.WellFormed context
    well-formed = typed-wf typing
    environment : Vec Term size
    environment = CC.environment-terms built
    substitution : Sub
    substitution = Substitution.prefix (V.toList environment) Substitution.identity
    env-scoped : S.EnvironmentScoped size (V.toList (CC.environment store))
    env-scoped = CC.environment-scoped built
    env-denotes : M.Environments size (V.toList (CC.environment store)) (V.toList environment)
    env-denotes = CC.environment-denotes built

  start : Frame
  start = record
    { size = 0
    ; store = CC.empty source
    ; context = ⟨⟩
    ; built = CC.b-empty
    ; typing = t-empty
    }

  step-opaque : (frame : Frame) → ∀ {ty term}
    → CC.Admitted (Frame.size frame) ty term
    → Scoped (Frame.size frame) term
    → (grade : Grade) → Recipe → Maybe Frame
  step-opaque frame {ty} {term} ty-admitted scoped-ty grade recipe
    with D.kind (Frame.context frame) term recipe
  ... | nothing = nothing
  ... | just (level , kind) = just record
    { size = suc (Frame.size frame)
    ; store = CC.extend-opaque (Frame.store frame) ty grade
    ; context = extend (Frame.context frame) term
    ; built = CC.b-opaque (Frame.built frame) ty-admitted grade
    ; typing = t-opaque (Frame.typing frame) scoped-ty kind
    }

  step-defined : (frame : Frame) → ∀ {ty term value quoted}
    → CC.Admitted (Frame.size frame) ty term
    → Scoped (Frame.size frame) term
    → CC.Admitted (Frame.size frame) value quoted
    → Recipe → Recipe → Maybe Frame
  step-defined frame {ty} {term} {value} {quoted} ty-admitted scoped-ty val-admitted kind-recipe val-recipe
    with D.kind (Frame.context frame) term kind-recipe
  ... | nothing = nothing
  ... | just (level , kind) with D.at (Frame.context frame) quoted term val-recipe
  ... | nothing = nothing
  ... | just typed = just record
    { size = suc (Frame.size frame)
    ; store = CC.defined (Frame.store frame) ty value
    ; context = extend (Frame.context frame) term
    ; built = CC.b-defined (Frame.built frame) ty-admitted val-admitted
    ; typing = t-defined (Frame.typing frame) scoped-ty kind typed
    }

  -- Check every environment image at its substituted native type using
  -- per-slot recipes (supporting lambda, constructor, data, and case images).
  images : (frame : Frame) → Vec Recipe (Frame.size frame)
    → Maybe (Frames.Coherent (Frame.context frame) (Frame.context frame) (Frame.substitution frame))
  images frame recipes = FlatTyping.collect
    (λ i → N._⊢_⇒_ (Frame.context frame) (Frame.substitution frame (Fin.toℕ i))
      (substS (Frame.substitution frame) (lookup (Frame.context frame) i)))
    (λ i → D.at (Frame.context frame) (Frame.substitution frame (Fin.toℕ i))
      (substS (Frame.substitution frame) (lookup (Frame.context frame) i))
      (V.lookup recipes i))

  record Checked (frame : Frame) (recipes : Vec Recipe (Frame.size frame)) : Set where
    field
      coherent : Frames.Coherent (Frame.context frame) (Frame.context frame) (Frame.substitution frame)
      images-checked : images frame recipes ≡ just coherent
    transport : ∀ {t ty} → N._⊢_⇒_ (Frame.context frame) t ty
      → N._⊢_⇒_ (Frame.context frame) (substS (Frame.substitution frame) t)
          (substS (Frame.substitution frame) ty)
    transport = T.subst⇒ coherent (Frame.well-formed frame)

  package : (frame : Frame) (recipes : Vec Recipe (Frame.size frame))
    → (result : Maybe (Frames.Coherent (Frame.context frame) (Frame.context frame) (Frame.substitution frame)))
    → images frame recipes ≡ result → Maybe (Checked frame recipes)
  package frame recipes nothing checked = nothing
  package frame recipes (just coherent) checked = just record
    { coherent = coherent ; images-checked = checked }

  verify : (frame : Frame) (recipes : Vec Recipe (Frame.size frame)) → Maybe (Checked frame recipes)
  verify frame recipes = package frame recipes (images frame recipes) refl
