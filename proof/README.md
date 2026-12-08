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
  `Cure.Core.Sort`. Note: first-class level terms (`{:level_type}` and
  `{:level_value, _}` in `lib/cure/core/term.ex`) are not yet modelled in
  `Core/Syntax.agda`.
- **Scope:** Progress, `Final`-preservation, Preservation (including ι and δ),
  fuel-indexed `soundness-fuel`, coinductive `soundness-tree`, classical
  normal-form dichotomy `soundness-nf` (`Reached ⊎ DivergesNF`), and native
  dependent soundness (`Proof.DependentSoundness` + `Proof.DependentSoundnessModel`)
  are machine-checked. These remain specification results rather than full
  executable NbE/η refinement.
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
