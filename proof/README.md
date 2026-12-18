# Mechanised Soundness Proof for the Cure Core Kernel

This directory holds the [Agda](https://wiki.portal.chalmers.se/agda/)
formalisation of soundness for the Cure Core kernel, paired with the written
argument in [`../docs/SOUNDNESS.md`](../docs/SOUNDNESS.md).

> For the full chronological development log and milestone ledger, see
> [`HISTORY.md`](HISTORY.md).

## Current Status & Trust Root

- **Postulate surface:** Pinned by `proof/scripts/check-postulates.sh` to
  exactly **two** named postulates:
  1. `Core/Syntax.agda:funext` (function extensionality)
  2. `Proof/Soundness.agda:tree-decides` (LPO on the coinductive outcome path)
- **Hygiene:** Pinned by `proof/scripts/check-hygiene.py` to **zero**
  termination/positivity/universe/coverage bypass pragmas, zero holes (`?`),
  zero `primitive` declarations, and `OPTIONS` restricted to
  `{--safe, --without-K, --guardedness}`.
- **Universe hierarchy:** `Core/Universe.agda` models unbounded predicative
  universes (`finite : ℕ → Level` and `omega : ℕ → Level`), matching
  `Cure.Core.Sort`. First-class level terms (`{:level_type}`,
  `{:level_value, _}`) and canonical max-plus level expressions
  (`Cure.Core.UniverseLevel`) are modelled conservatively in
  `Core/LevelTerms.agda` (with predicativity `no-type-in-type` and
  compile-time-only erasure `level-term-erases`).
- **Scope & Proved Claims (286 modules):**
  - *Core specification:* Progress, `Final`-preservation, Preservation (including
    ι and δ), fuel-indexed `soundness-fuel`, coinductive `soundness-tree`,
    classical normal-form dichotomy `soundness-nf` (`Reached ⊎ DivergesNF`), and
    native dependent soundness (`Proof.DependentSoundness` +
    `Proof.DependentSoundnessModel`).
  - *G1 / G2 (Bounded Release & Producer Admission):* Normalization-guided
    dependent argument checking (M1), host-table & adapter representation laws
    (M2), closure-valued semantic contexts (`Core.ClosureContext`,
    `Core.ClosureContextTyping`, M3), value-only evaluator soundness & failure
    impossibility (`Core.FailureImpossibility`, `Core.FuelValueEval`, M4),
    δ-policy soundness (`Core.DeltaPolicy`, M5a), typed η with renaming and
    substitution stability (`Core.TypedEta`, `Proof.TypedEtaStability`, M5b),
    bounded release admission (`Core.ReleaseAdmission`, M6), and host-registry
    producer correspondence (`Core.ProducerCorrespondence`, `Core.G2Admission`,
    G2).
  - *G3 (Erasure & Erlang Lowering Refinement):* Grade-filtered typed erasure
    simulation (`Core.TypedErasure`, M8/M9), Erlang abstract-form lowering
    refinement (`Core.BeamLowering`, M10), and end-to-end Core-to-Erlang
    refinement (`Core.G3Refinement`).
  - *M11 (Semantic Positivity & Constructive Totality Certification):* Strict
    positivity checker soundness, conservative opaque rejection, and covariant
    functoriality (`Core.StrictPositivity`); size-change semiring, measure
    soundness, and constructive finite-closure pigeonhole idempotence
    (`Core.SizeChange`); two-tree SCC strong connectivity and condensation-DAG
    acyclicity (`Core.SCCCertificate`); finite `Base`/`Compose` totality
    certificate replay, saturation completeness, cycle-fixpoint impossibility,
    and identity-bound `DeltaPolicy` bridge (`Core.TotalityCertificate`).
  - *M12 (Unified Composition):* `Core.SoundnessComposition` and
    `Proof.SoundnessCompositionExamples` compose G1, G2, G3, and M11 into a
    single fail-closed `ComposedSoundnessReceipt` / `admit-composed` driver.
  - *M7 (Kernel Coverage Slices — M7a/M7b/M7c):* `Core.BuiltinOps` (indexed
    `Bounded`/`Char`, saturated builtin op folds, zero-divisor & ADT `stuck`
    guards), `Core.LevelTerms` (first-class universe level terms & canonical
    max-plus algebra), `Core.FloatPayloads` (payload-preserving finite floats,
    explicit IEEE-754 exclusions, zero-divisor & NaN guards),
    `Core.SubtypingAndOpaque` (opaque ex-falso firewall, directed asymmetric
    subtyping `_≤ₜ_`, effect continuation grade/non-dependence guards),
    `Proof.MotiveCorrespondence` (fresh-value vs curried motive boundary),
    `Core.IndexUnification` (three-valued index unification, impossibility
    soundness modulo `LiteralExpansion.expand`, and GADT indexed branch
    coverage), and `Proof.DependentIndexedCase` (integration with
    `Core.DependentTyping` and `Core.Reduction.findBranch`).
  - *Closing Slices (M3/M5a/M5b/M11):* `Core.HostContextCorrespondence` (M3
    host `Context` correspondence), `Core.NormalizationPolicy` &
    `Proof.DeltaPolicyCompleteness` (M5a fuel arithmetic, nested budgets, lazy
    folding, unified builtin/δ dispatch, and completeness),
    `Proof.JointEtaConversionModel` & `Proof.NbeEtaCorrespondence` (M5b
    postulate-free joint η-enabled `Conversion` inhabitant `eta-conversion` and
    executable NbE `eta_eq?` correspondence), and `Core.DirectCallExtraction`
    (M11 direct-call extraction completeness and builtin totality policy).
- **Explicit TCB:** OTP `:compile.forms/2`, `.beam` loading, BEAM VM execution,
  and Elixir-side syntactic transcription remain external to the Agda proof.
- **Refuted legacy interfaces:** Four historical inconsistent interfaces
  (`Covers`, `ClosedSig`, `RawPiReflection`, `LiteralArity`) are frozen as
  negative regressions in `Proof.InterfaceAudit`.

## Running the Checks

Requires Agda `2.8.0` and `agda-stdlib` `v2.3` registered in
`~/.config/agda/libraries`.

```bash
# Type-check all modules (warnings are errors)
./proof/check.sh

# Verify exact 2-postulate surface
./proof/scripts/check-postulates.sh

# Verify zero holes / bypass pragmas
python3 proof/scripts/test_hygiene.py
python3 proof/scripts/check-hygiene.py
```

## Directory Layout

- `Core/` -- Core syntax, universes, typing, reduction, and dependent typing
- `Proof/` -- Progress, preservation, confluence, soundness, wire-certificate
  replay examples, and negative interface audits
- `scripts/` -- Postulate guard, hygiene checker, and wire-certificate generator
- `HISTORY.md` -- Full chronological proof development log
- `NEXT-STEPS.md`, `PLAN.md`, `M4B-PLAN.md` -- Active and archived proof plans
