# Cure v0.37.0+ Roadmap & Implementation Plan

> Derived from the v0.36.0 codebase, Lean 4 parity, and metatheory audit (2026-11-27).
> Tracks Priority 1 (v0.37.0 engineering, performance, DX, and hygiene), Priority 2
> (v0.38–v0.39 proof-engineering depth), and Priority 3 (strategic differentiators
> unique to Cure on the BEAM).

---

## Executive Summary of Audit Findings

Cure `v0.36.0` ships a single kernel-checked dependent pipeline (181,215 LOC in `lib/`,
82 acyclic self-hosted stdlib modules, 1,644 test files, 238 Agda metatheory modules,
zero Credo/format warnings, 54/54 Lean 4 parity tests, 363/363 doc snippets).

All six phases (`C1`–`C10`) of [`docs/LEAN4_PARITY.md`](LEAN4_PARITY.md) are complete
within their documented contracts. The remaining high-leverage gaps fall into three
priorities:

1. **Priority 1 (v0.37.0 — Engineering, Performance, DX & Hygiene)**:
   doc drift after Phase 5 universe polymorphism, dead legacy modules, root clutter,
   editor goal-view asymmetry (`neovim-cure`), elaboration performance (`Std.Regex.Proof`
   takes 62–105s cold; warm checks 5–36s), mega-monoliths (`elaborator.ex` 19.2K LOC,
   `parser.ex` 16K LOC), and interface-only macro grammar publication.
2. **Priority 2 (v0.38–v0.39 — Practical Lean 4 Proof Parity)**:
   full Presburger `omega` (Farkas checker-to-goal theorem + `Int`/`Nat` + `<`/`=`),
   `by ring`, `by conv`, well-founded recursion (`termination_by` / `decreasing_by`),
   ergonomic tactics (`rcases`/`obtain`, `ext`, `induction ... generalizing`),
   dependent-return elaboration (`g5-decide-dependent-return`), and Agda soundness
   milestones M3/M4b/M6 ([`proof/PLAN.md`](../proof/PLAN.md)).
3. **Priority 3 (Strategic Differentiators — Beyond Lean 4)**:
   verified distributed/concurrent OTP systems (Core-checked `Std.CRDT` laws,
   linear/session-typed `actor`/`fsm`/`Cure.Protocol`/`Cure.Temporal` stacks),
   proof-carrying OTP releases (`cure release` + Agda-replayed `ProofWire` receipts),
   and LLM-native verified proof synthesis over `Cure.MCP` + `cure/proofState` + `Std.Tactic`.

---

## Priority 1 — v0.37.0: Engineering, Performance, DX & Hygiene

### P1.1 Housekeeping, Doc Sync & Dead-Code Cleanup
- [x] **Sync kernel/soundness docs with Phase 5 universe polymorphism**:
  - Updated [`docs/SOUNDNESS.md`](SOUNDNESS.md) (§1.1, §5.1) to replace the retired fixed
    `Type 0 : Type 1 : Type 2` (`ceiling 2`) description with unbounded canonical
    maximum-plus universe levels (`Cure.Core.UniverseLevel`) and current TCB layout.
  - Updated [`docs/KERNEL.md`](KERNEL.md) to reflect the current TCB layout and
    unbounded Agda-style universe hierarchy (`Type(l)`, `TypeN`, `TypeLimit`).
  - Clarified in [`README.md`](../README.md) that `Cure.SMT.Process` (Z3) is used
    strictly for guard linting (`Cure.Elab.GuardLint`), not type checking or proof
    admission.
- [x] **Remove dead legacy `Cure.Types` modules**:
  - Deleted `lib/cure/types/holes.ex`, `lib/cure/types/synth.ex`, and
    `test/cure/types/synth_test.exs` (no production callers remained after the v0.34
    single-pipeline convergence; typed holes live in `Cure.Elab.ProofState` /
    `Cure.Elab.SourceContext`).
- [x] **Clean up workspace clutter**:
  - Deleted stale `erl_crash.dump` (already gitignored).
  - Kept `AUDIT-*.md` / `ROADMAP-0.34.md` references intact where `mix.exs` or
    `Cure.Doc.Snippets` depends on them.

### P1.2 Editor Proof-State Parity (`neovim-cure`)
- [x] **Add `cure/proofState` goal view to `neovim-cure`**:
  - Created `neovim-cure/lua/cure/goals.lua` querying the active `cure-lsp` client
    via `cure/proofState` at the cursor position (respecting LSP offset encoding,
    document URI/version, and request cancellation/staleness).
  - Renders remaining goals, targets, and local hypotheses in a dedicated side
    split / scratch buffer updated on `CursorHold`/`CursorHoldI`/`BufEnter`/`BufWritePost`.
  - Exposed `:CureGoals` (`toggle`, `open`, `close`, `refresh`) and `<leader>cg` in
    `neovim-cure/lua/cure/init.lua`, documented in `neovim-cure/README.md`, and
    verified in headless Neovim.

### P1.3 Elaboration Performance & Pipeline Parallelism
- [x] **Warm-path & interface-loading optimizations**:
  - Parallelized `.cureinterface` file reading/decoding/validation in
    `Cure.Compiler.ModulePipeline.Interface.load_roots/1` via ordered `Task.async_stream`.
  - Eliminated redundant 82× `seeded + universe` merges in `Interface.verify_all/2`
    and parallelized per-interface kernel verification across BEAM schedulers.
  - Eliminated O(N²) `published_hashes` map rebuilds and redundant interface
    re-validation in `ModulePipeline.check_modules/8` (`Interface.to_env_validated/1`).
  - Skipped wiping/rewriting unchanged interface caches in `Cache.store/3` and
    parallelized cache writes when interfaces do change.
- [x] **Parallelize independent DAG checking waves in `ModulePipeline`**:
  - Partitioned topologically ordered SCC components into dependency waves
    (`component_waves/2`) and executed multi-component stale waves concurrently
    via ordered `Task.async_stream`, preserving `MacroExpand.execution_policy()`,
    `BodyElaborationTrace` events (`record_events/1`), and deterministic
    diagnostics/timings.
- [x] **Profile `Std.Regex.Proof` cold elaboration & warm cache-load hotspots**:
  - Measured 82-module cold/warm baseline (`178.7 s` cold; `Std.Regex.Proof`
    `97.2 s`, led by `certified_alternate_acceptance_captures` at `30.8 s`;
    warm `14.5 s` with `10.9 s` in `module_check`) and recorded it in
    [`docs/COMPILER_PERFORMANCE_BASELINES.md`](COMPILER_PERFORMANCE_BASELINES.md).
  - Eliminated 82× redundant `merge_canonical_environments` + SHA256
    re-validations inside `Interface.load_roots/1` via `environment_validated/1`
    and `verify_all_in_universe/2`.

### P1.4 Decompose `elaborator.ex` & `parser.ex` Monoliths
- [x] **Extract cohesive submodules from `lib/cure/elab/elaborator.ex`**:
  - Extracted record construction/update desugaring, field validation, and
    record field/delimiter diagnostic context helpers into
    `lib/cure/elab/record.ex` (`Cure.Elab.Record`, -166 LOC).
  - Extracted surface binary-operator and unary-negation lowering into
    `lib/cure/elab/binop.ex` (`Cure.Elab.Binop`, -160 LOC).
- [x] **Extract cohesive submodules from `lib/cure/compiler/parser.ex`**:
  - Extracted fixity & `precedencegroup` declaration parsing into
    `lib/cure/compiler/parser/fixity.ex` (`Cure.Compiler.Parser.Fixity`, -248 LOC).
  - Extracted literal, regex-literal macro, and token source-info builders into
    `lib/cure/compiler/parser/literals.ex` (`Cure.Compiler.Parser.Literals`, -115 LOC).
- [x] **Gate**: Every extraction step passed `mix format --check-formatted`,
  `mix credo --strict`, targeted ExUnit suites, and `cure.check.docs` with zero regressions.

### P1.5 Interface-Only Macro Grammar Publication
- [x] **Serialize macro syntax/tactic grammar metadata into compiled module interfaces**:
  - Retained harvested `macro_rules` from `ModulePipeline.Expansion.run/2` and
    persisted non-empty rules in `ModuleInterface.extension_payloads[:macro_rules]`
    (authenticated by `interface_hash`, preserving schema version 9 and existing
    hashes for non-macro modules).
  - Seeded `Expansion.parse_units/2` with `:external_macro_rules` loaded from
    external `.cureinterface` files so consumers can import `syntax` and `tactic`
    macros without provider `.cure` sources on disk.
  - Added end-to-end round-trip & source-deleted consumer test in
    `test/cure/compiler/interface_macro_grammar_test.exs`.

---

## Priority 2 — v0.38–v0.39: Practical Lean 4 Proof Parity

### P2.1 Full Arithmetic & Algebraic Automation (`omega`, `ring`, `conv`)
- [x] **`by ring` (commutative semiring automation for `Std.Nat`)**:
  - Added kernel-checked structural induction lemmas to `Std.Proof`
    (`plus_assoc`, `plus_left_comm`, `plus_cong`) and `Std.Proof.Math`
    (`multiply_zero_right`, `multiply_succ_right`, `multiply_one_right`,
    `multiply_comm`, `multiply_plus_right`, `multiply_plus_left`,
    `multiply_assoc`, `multiply_left_comm`, `multiply_cong`).
  - Implemented `Cure.Elab.Ring` (`lib/cure/elab/ring.ex`) normalizing both sides
    to canonical sorted sum-of-products polynomials and reconstructing ordinary
    `Std.Equivalent` Core proof terms checked by `Cure.Core.Kernel` (zero TCB change).
  - Wired `by ring` across `Parser`, `Tactic.Step`, `Tactic.Computed`, `Std.Tactic.ring/1`,
    and `Solver`, verified by `test/cure/elab/ring_solver_test.exs` (including
    `(x + y)² = x² + 2xy + y²`, computed tactic invocation, and fail-closed negative controls).
- [ ] **Full `by omega`**:
  - [x] Extended `by omega` to `Std.Proof.Math` `Nat` order goals
    (`IsLessThanOrEqual` and strict `IsLessThan`) via `Cure.Elab.Omega.NatProof`
    (`lib/cure/elab/omega/nat_proof.ex`), covering zero, reflexivity, concrete
    `Nat` comparisons, successor peeling, transitivity, and addition monotonicity,
    with fail-closed negative controls (`test/cure/elab/omega_nat_test.exs`).
  - [x] Proved the general Farkas unsatisfiability & classical refutation-to-proof
    soundness theorems in `Std.Proof.LinearArithmetic.Semantics`
    (`farkas_contradiction_is_empty`, `farkas_fold_unsat`, `not_le_int_implies_gt`,
    `not_lt_int_implies_ge`, `farkas_refute_to_le`, `farkas_refute_to_lt`,
    `is_less_than_to_le_pred`, `le_int_antisymmetric`, `farkas_refute_to_eq`),
    all `@total true` and kernel-checked (`test/cure/elab/farkas_soundness_test.exs`),
    leaving only the untrusted `Omega.Proof` reconstruction bridge to lift
    `IntOrder` `by omega` beyond the pinned `corpus.exs` controls.
- [x] **`conv lhs` / `conv rhs` targeted subterm rewriting**:
  - Added contextual `conv lhs => rewrite [backwards] using e [all]` and
    `conv rhs => rewrite [backwards] using e [all]` in `Cure.Compiler.Parser`,
    `Cure.Elab.Rewrite` (`conv_directed_plan` filtering occurrences by
    `[2, 0 | _]` / `[2, 1 | _]` equality-index paths), `Cure.Elab.ProofGoal`,
    and `Cure.Elab.Tactic.Step`, with fail-closed rejection on non-equality goals
    (`test/cure/elab/conv_and_obtain_test.exs`).

### P2.2 Well-Founded Recursion (`Acc`, `wf_rec`, `termination_by`)
- [x] **Kernel-checked `Acc` accessibility & well-founded recursion library (`Std.Proof.WellFounded`)**:
  - Implemented `lib/std/proof_well_founded.cure` (`Std.Proof.WellFounded`) with
    strictly-positive `Acc(a, rel, x)`, `@reducible nat_lt` & `measure_lt`,
    `@total true nat_lt_wf` & `measure_wf`, generic `@total true wf_rec`,
    `@total true nat_wf_rec`, and `@total true measure_wf_rec` — all certified total
    by Cure's existing size-change + guarded-lambda checker with zero TCB changes.
  - Added end-to-end compile-time totality + runtime BEAM execution tests for
    non-structural halving recursion (`log2_steps`) and custom-ADT measure recursion
    (`sum_via_measure`) in `test/cure/elab/well_founded_test.exs`.
- [x] **Surface sugar (`termination_by` / `decreasing_by`)**:
  - Added contextual post-body `termination_by <measure>` and optional
    `decreasing_by <proof>` (defaulting to `by omega`) parsing in
    `lib/cure/compiler/parser.ex` and pure surface-AST desugaring to
    `Std.Proof.WellFounded.nat_wf_rec` / `measure_wf_rec` in
    `lib/cure/elab/well_founded.ex` (`Cure.Elab.WellFounded`), wired into
    `Cure.Elab.Declarations.elaborate_function_body/3` with zero TCB changes.
  - Verified end-to-end compile-time `@total true` certification, runtime BEAM
    execution (direct `Nat` measure, default `by omega` decrease, custom-ADT
    `measure_fn(p)`), and fail-closed kernel rejection of bogus decreases in
    `test/cure/elab/well_founded_test.exs`.

### P2.3 Proof Ergonomics & Reach Closures
- [x] **`induction x generalizing [y, z]` (and single-variable `induction x generalizing y`)**:
  - Parsed contextual `generalizing` clauses in `lib/cure/compiler/parser.ex`
    and lowered them cleanly via private universally-quantified helper
    declarations in `lib/cure/elab/induction.ex` (`lift_generalizing_induction`),
    with zero TCB changes and full `@total true` compatibility
    (`test/cure/elab/induction_generalizing_test.exs`, proving tail-recursive
    `add_acc(n, acc) == plus(n, acc)`).
- [x] **`obtain <pattern> = <expr>` proof-block destructuring**:
  - Parsed contextual `obtain <pattern> = <expr>` in `Cure.Compiler.Parser` and
    handled pattern-destructuring bindings in `Cure.Elab.ProofGoal` via
    `Elaborator.elaborate_let_block` (ordinary exhaustiveness-checked Core
    `case` elimination with zero TCB changes; `test/cure/elab/conv_and_obtain_test.exs`).
- [x] **`@ext` decorator & `by ext` extensionality / constructor congruence tactic**:
  - Implemented `Cure.Elab.Ext` (`lib/cure/elab/ext.ex`) handling reflexivity,
    nested structural constructor congruence (`Ctor(a1..an) == Ctor(b1..bn)`),
    and `@ext`-registered extensionality lemmas (cross-module via `Env.lemmas`,
    preserving ModuleInterface schema v9) with zero TCB changes.
  - Wired `by ext` across `Parser`, `Solver`, `Tactic.Step`, `Tactic.Computed`,
    `Declarations`, and `Std.Tactic.ext/1`, verified with positive & fail-closed
    negative controls in `test/cure/elab/ext_solver_test.exs`.
- [x] **Tabled interface/typeclass resolution (`outParam` & diamond coherence)**:
  - Added tabled, cycle-safe dictionary resolution (`Cure.Elab.Resolve.resolve_dict_tabled/6`)
    memoizing subgoal dictionaries by canonical `(iface, reified_type)` key so
    diamond constraint graphs share identical Core dictionary terms in O(1) and
    cyclic dependencies fail closed with `{:cyclic_instance, iface, head}`.
  - Added diamond coherence detection (`Cure.Elab.Coherence.diamond_conflicts/2`,
    `merge_checked/2`) distinguishing coherent diamond imports from conflicting
    orphan instances, plus functional-dependency `out_param_lookup/3`, verified
    in `test/cure/elab/tabled_resolution_test.exs`.
  - Kept `g5-decide-dependent-return` deliberately pinned in
    [`test/lean4_parity/corpus.exs`](../test/lean4_parity/corpus.exs).

### P2.4 Agda Soundness G1 → G2 ([`proof/PLAN.md`](../proof/PLAN.md))
- [x] **M3 (closure-valued semantic store, defined-local preservation & native typing replay)**:
  - Added `proof/Core/ClosureContext.agda` generalizing `Core.FlatContext` to
    full `Core.ClosureEval.Value` (closures, constructors, canonical data, and
    residual cases) via `Admitted` (`ValueScoped × Denotes`), `weaken`, `Store`,
    `Built`, `type-view`, `environment-view`, `lookup-view`, `opaque-identity`,
    and `defined-survives-opaque`.
  - Added `proof/Core/ClosureContextTyping.agda` implementing native typing replay
    (`Typed`, `typed-wf`, `Frame`, `step-opaque`, `step-defined`, per-slot recipe
    `images`, `Checked`, `transport`, `verify`).
  - Added positive and negative controls in `proof/Proof/ClosureContextExamples.agda`,
    registered all modules in `proof/check.sh`.
- [x] **M4b (fuel-indexed value-only evaluator & `unbound` impossibility)**:
  - Added `proof/Core/FuelValueEval.agda` separating the value-only worker
    (`eval-val` / `apply-val` / `spine-val` / `case-val` with zero `in found`
    obstructions) from its soundness theorem (`eval-val-sound` → `ClosureEval.Evaluates`),
    discharging `eval-val-var-done`, `eval-val-var-not-unbound`, and `eval-val-var-safe`
    for all `k < length env` alongside the out-of-bounds negative control.
  - Verified with Agda 2.8.0 + `check-postulates.sh` + `check-hygiene.py`
    (242 modules, exact postulate inventory preserved, zero holes/warnings).
- [x] **M5b (typed η renaming & substitution stability)**:
  - Added `proof/Proof/TypedEtaStability.agda` proving `has-pi-head-rename`,
    `has-pi-head-subst`, `≈η-rename`, `≈η-subst`, `eta-step-rename`, and
    `eta-step-subst` for `Core.TypedEta._≈η_` via `Core.Syntax.ext-wk-rename`
    and `Proof.Substitution.subst-extSub-wk`, preserving `Proof.ReductionConversion`'s
    common-reduct refutation cleanly.
- [x] **M6 (G1 bounded release-admission theorem, fail-closed driver & examples)**:
  - Added `proof/Core/ReleaseAdmission.agda` composing `CheckedAdmission`,
    `ClosureContextTyping`, `FuelValueEval`, and `FailureImpossibility` into a
    fail-closed `admit-release` driver returning a `ReleaseReceipt` preserving
    `original-goal` with `native-admitted`, `native-eligible`, `trace-safe`,
    `budgets-agree`, `eval-sound`, and `in-bounds-var-safe`.
  - Added `proof/Proof/ReleaseAdmissionExamples.agda` exercising positive
    receipt construction and fail-closed rejection of ill-typed and absent bodies
    (245 Agda modules, exact postulate surface preserved).
- [x] **G2/G3 horizon: universal Elixir-producer correspondence (M2 obligation 2) & BEAM runtime lowering refinement (G3)**:
  - Added `proof/Core/ProducerCorrespondence.agda`, `proof/Core/G2Admission.agda`,
    and `proof/Proof/G2CorrespondenceExamples.agda` formalising the pure
    functional semantics of `Cure.Core.ProofSnapshot.capture/1` over arbitrary
    finite `ElixirEnv` registries, proving universal family/global lookup
    agreement, constructor-order preservation, `AdapterChecks.Validated`
    discharge, fail-closed negative controls, and composing with
    `Core.ReleaseAdmission` into `G2Receipt` (with the syntactic Elixir-source
    transcription cross-checked by `test/cure/core/g2_producer_correspondence_test.exs`).
  - Added `proof/Core/TypedErasure.agda` (M8/M9), `proof/Core/BeamLowering.agda`
    (M10), `proof/Core/G3Refinement.agda`, and `proof/Proof/G3RefinementExamples.agda`
    proving grade-filtered survivor preservation (`Grade.present?`), erased
    runtime Core forward simulation (`erase-simulates` with `let x = v in x`
    collapse and hole exclusion), and universal Erlang Abstract-Form lowering
    refinement (`lower-refines`, `core-to-erl-refines` — nullary constructors
    to bare atoms, n-ary constructors to tagged tuples, closures, and `case`
    dispatch), with OTP `:compile.forms/2` + BEAM VM explicitly scoped as the
    external compiler/runtime TCB and cross-checked live on the BEAM by
    `test/cure/elab/g3_beam_lowering_refinement_test.exs`.
  - Registered all 7 modules in `proof/check.sh` and verified with Agda 2.8.0 +
    `check-postulates.sh` + `check-hygiene.py` (252 Agda modules, exact
    postulate surface preserved, zero holes/warnings).

---

## Priority 3 — Strategic Vision: Where Cure Surpasses Lean 4

### P3.1 Verified Distributed & Concurrent OTP Systems
- [x] **Core-Checked `Std.CRDT` Semilattice Laws (`Std.CRDT.Proof`)**:
  - Added `lib/std/crdt_proof.cure` (`Std.CRDT.Proof`) discharging idempotence,
    commutativity, and associativity of `nat_max` and `gcounter2_merge` directly
    in Core (`@total true` `Std.Equivalent` proofs), referenced from `Std.CRDT`
    and verified in `test/cure/elab/crdt_proof_test.exs`.
- [x] **Unified Verified Concurrency Stack**:
  - Added `examples/verified_tx_coordinator.cure` combining a compile-time-verified
    2-phase commit `fsm TxCoordinator`, a QTT `:linear CommitLease` resource handle,
    and `@total true` Core-checked `Std.CRDT.Proof` replica convergence theorems
    in a single BEAM-executable module, verified with positive runtime and negative
    QTT leak/duplication controls in `test/cure/elab/verified_tx_coordinator_test.exs`.

### P3.2 Proof-Carrying BEAM Releases
- [x] **Release-Bound `.cureproof` Receipts & Fail-Closed Offline Verification**:
  - Added `Cure.Project.Proof.build_release_receipt/3` binding a release's name,
    version, and every emitted `.beam` artifact under `lib/*/ebin/*.beam` to
    SHA-256 digests and a canonical `receipt_sha256`.
  - Wired `--with-proof` in `mix cure.release` (`emit_proof_receipt: true` in
    `Cure.Release.build/2`) to emit `releases/<vsn>/<name>.cureproof` alongside
    `start.boot`, `sys.config`, and `vm.args`.
  - Hardened `Cure.Project.Proof.Verifier.verify_one/2` and `mix cure.verify --strict`
    to re-hash every `.beam` on disk (failing closed on tampering, missing beams,
    or injected beams) and refuse permissive legacy SMT/totality stubs under
    `strict: true` (`test/cure/project/release_proof_receipt_test.exs`).

### P3.3 LLM-Native Verified Proof Synthesis (`Cure.MCP` + `Std.Tactic`)
- [x] **Expose `get_proof_state` in `Cure.MCP.Server`**:
  - Added `get_proof_state` MCP tool backed by `Cure.Elab.SourceContext` +
    `Cure.Elab.ProofState` returning structured open goals, targets, and local
    hypotheses (whole-buffer or cursor-scoped) even on refused proof attempts,
    verified by `test/cure/mcp/proof_state_tool_test.exs`.
- [x] **Expose `try_tactic` & `simp?` rule traces in `Cure.MCP.Server`**:
  - Added `try_tactic` MCP tool substituting candidate tactics at named holes
    (or first `?hole`), kernel-checking through `SourceContext.analyze`, and
    returning closure status, remaining goals, diagnostics, and captured
    `:simp_trace` rule/lemma events.

---

## Verification Gates (Every Milestone)

1. `mix format --check-formatted`
2. `mix credo --strict`
3. `mix test` (includes `--warnings-as-errors` and `cure.check.docs`)
4. `mix check` (stdlib + examples regression suite)
5. `mix test test/lean4_parity_test.exs` (parity corpus pins)
