# Cure v0.39.0 — Complete Audit & Remediation Plan

**Audit Date:** 2026-12-07
**Baseline Commit:** `7f54055b5` (Cure `0.39.0`)
**Baseline Verification:**
- `mix test`: `8,212 tests, 0 failures, 8 excluded` (`398.1s`; Antigen `328/328` cells across 31 assays)
- `./cure audit trust --check`: `T1`–`T4` all `ok` across 6 `Trusted.*` modules
- Codebase footprint: 531 Elixir files in `lib/`, 1,684 test files, 75 `lib/std/*.cure` modules (~14.8k LOC), Agda formalization in `proof/`, 56 docs, 5 editor packages, and `site/`

---

## Summary of Strengths (Preserve These!)

- **Principled TCB & Re-Checking Kernel:** `Cure.Core.Kernel` (~2.4k LOC) is a bidirectional Martin-Löf checker with NbE conversion, unbounded predicative universe polymorphism + limit sorts, QTT 4-point grades, indexed inductive families, and strict nested positivity. Single mandatory dependent pipeline with no unchecked fallback.
- **Externalized Totality & SMT Out of TCB:** Expensive SCC/size-change search lives outside the TCB while `Cure.Core.TotalityCertificate` independently replays finite certificates. Z3 is strictly advisory/untrusted (`GuardLint`, `Solver`), and all synthesized proof terms are re-checked by `Kernel.check/3`.
- **Fail-Closed Release Ratchet:** `Cure.Core.Validator` and `Cure.Elab.Emit` reject holes (including inside erased proof/index slots), retired core nodes, and effects in type positions before BEAM emission.
- **Machine-Checked Stdlib & Agda Hygiene:** Zero `sorry`/`assume`/`@trusted` shortcuts across `lib/std/` and `lib/std_deps/regex/`. Agda `proof/` is pinned to exactly 2 postulates (`funext`, `tree-decides`) and zero bypass pragmas/holes.
- **Disciplined `Trusted.*` FFI Boundary:** All `@extern`s are `local`, wrapped in total APIs, and pinned by SHA256 `.trust` snapshots.
- **Unified Diagnostics, Readline REPL, Rich LSP & Proof MCP:** Strong Elm-style multi-target diagnostics, raw `/dev/tty` REPL with `makeup_cure` highlighting, full LSP + `cure/proofState`, and interactive theorem-proving MCP tools.

---

## Remediation Checklist (Ordered Most Critical -> Least Critical)

### Phase 1 — P0 Packaging, Build Bloat & CI Honesty
- [x] **1.1 Prune `.cure_generations` & tighten Hex packaging**
  - Added `Cure.Compiler.Artifacts.Writer.prune_generations/2` (auto-retains current + bounded window of 3 on publish; `keep: 1` in `Mix.Tasks.Cure.BundleStdlibBeams`) and cleaned dangling staged BEAM symlinks in `Mix.Tasks.Cure.Escript`. Reclaimed ~6.97 GB (`priv/ebin`: 1.6 GB -> 7.3 MB; `_build/cure/ebin`: 5.4 GB -> 24 MB).
- [x] **1.2 Fix `.credo.exs` so `mix credo --strict` actually runs checks**
  - Replaced `checks: %{enabled: [...]}` with `checks: %{disabled: [...]}` (45 active checks vs 1 previously); fixed surfaced `IoInspect` and `RaiseInsideRescue` warnings.
- [x] **1.3 Fix CI workflow blind spots & duplication**
  - `.github/workflows/ci.yml`: removed duplicate `cure.check.stdlib` + `cure.check.examples` steps (covered by `mix cure.check`).
  - `lib/mix/tasks/cure.check.projects.ex`: added flagship `examples/cure_pool/cure` and `examples/cure_pool/elixir` (both verified green).
  - `.github/workflows/proof.yml`: added `lib/cure/core/**` to push/PR path triggers.

### Phase 2 — P0 Security, Soundness & Verification Fixes
- [x] **2.1 Harden `binary_to_term` & move `/tmp` caches out of shared `/tmp`**
  - `lib/cure/elab/program.ex`: moved interface & macro-home disk caches to user-private `$XDG_CACHE_HOME/cure` / `~/.cache/cure` with `0o700` permissions and added SHA-256 framing to `macro_home_cache`.
  - `lib/cure/observe/journal.ex`: passed `[:safe]` to `:erlang.binary_to_term/2`.
- [x] **2.2 Fix `Cure.Core.Normalise.reduce_unfolded/3` constructor matching**
  - `lib/cure/core/normalise.ex`: replaced raw `c == cname` with `Eval.constructor_name_matches?(c, cname)`.
- [x] **2.3 Fix `Cure.Temporal.Checker` soundness bugs**
  - `lib/cure/temporal/checker.ex`: `do_always` returns `{:error, :bound_exceeded}` on bound; `eventually` and `until` now check universal `AF`/`AU` over all paths with cycle & dead-end detection.
- [x] **2.4 Fix `Cure.Project.Proof.Verifier` permissive no-op clauses**
  - `lib/cure/project/proof/verifier.ex`: rejects equality `lhs != rhs` mismatches, rejects malformed `:smt` certificates, rejects unknown `:totality` shapes and unchecked singleton lists.
- [x] **2.5 Fix `Cure.Protocol.Verifier` missing deadlock check**
  - `lib/cure/protocol/verifier.ex`: implemented `check_deadlocks/2` in `verify/1` to flag non-`END` states with no outgoing transitions.
- [x] **2.6 Fix `MacroValidate.check_expansion_proofs/2` crash outside `:test`**
  - `lib/cure/compiler/macro_validate.ex`: routed `check_expansion_proofs/2` through the `Code.ensure_loaded?(StreamData)`-guarded `check_expansion_proof/2`.

### Phase 3 — P1 Runtime, SMT, Observability & Doctor Bugs
- [x] **3.1 Fix `Cure.SMT.Process` port protocol & timeout bugs**
  - `lib/cure/smt/process.ex`: `GenServer.call(..., :infinity)` with monotonic total deadline, closes & lazily respawns port on timeout/`:exit_status`, properly reassembles `:noeol` chunks, and handles leading warnings in output classification.
- [x] **3.2 Fix `Cure.Observe.Journal`, `Trace`, `MemoryExporter` & `Replay`**
  - `lib/cure/application.ex`: owns `:cure_journal`, `:cure_trace_registry`, and `:cure_otel_spans` under the OTP application.
  - `lib/cure/observe/journal.ex`: keys `:ordered_set` by `{ts, unique_integer}` and uses `[:safe]` deserialization.
  - `lib/cure/observe/replay.ex`: wraps replay in `try ... after stop_fsm(pid)`, supports `step: :auto | :step | boolean`, and removes `:timer.sleep(10)`.
- [x] **3.3 Fix `Cure.Doctor` false positives & output noise**
  - `lib/cure/doctor.ex`: strips comments and quoted literals before `E014` hole scanning, renders `[info]` for info findings with fixes, and summarizes >10 `E008` findings.

### Phase 4 — P1 LSP & MCP Correctness and Escript Parity
- [x] **4.1 Fix `Cure.LSP.Server` & `cure-lsp`**
  - Preloaded stdlib in `cure lsp` (`lib/cure/cli.ex`), removed stray `ast_cache` wipe on `didClose`, advertised `codeLensProvider`, and replaced hardcoded personal path in `cure-lsp`.
- [x] **4.2 Fix `Cure.MCP.Server`**
  - Preloaded stdlib on `start/0`, returned JSON-RPC 2.0 `-32601` errors + `ping` support, resolved stdlib docs dynamically via `Cure.Stdlib.Paths`, added `"records"` topic, replaced removed refinement syntax in `"types"`, and removed phantom `get_examples`.

### Phase 5 — Developer & User Experience Polish (CLI, Diagnostics, REPL)
- [x] **5.1 Fix CLI ergonomics & help drift (`lib/cure/cli.ex`)**
  - Added `--version`/`-V`, per-command help (`cure <cmd> --help` / `cure help <cmd>`), multi-file/project `cure check`, `cure test <file>...`, deduplicated `target: :string` & `--check`, documented missing active flags, and warned on unparseable files in `cure doc`.
- [x] **5.2 Fix Diagnostic terminal width & color**
  - Defaulted `Sink.width` to `nil` for `:io.columns/1` auto-detection and switched `Cure.CLI.Output.diagnostic/1` to `format: :terminal`.
- [x] **5.3 Fix REPL history & Tab completion**
  - Fixed consecutive-duplicate check (`List.last`), added newline escaping for multiline history, added 10 missing meta-commands, and added module completion for `:browse`/`:printdef`/`:total`.

### Phase 6 — Documentation, Editor Extensions & Repo Hygiene
- [x] **6.1 Fix user-facing documentation**
  - Updated `README.md`, `docs/TUTORIAL.md`, `docs/GETTING_STARTED.md`, `docs/STDLIB_DEPENDENT_CLAIMS_AUDIT.md`, and added `docs/MCP.md`.
- [x] **6.2 Sync editor extensions & `site/`**
  - Bumped `vscode-cure/package.json` and `zed-cure/extension.toml` to `0.39.0`, added `cure.cli.path` in VS Code, added `highlightjs-cure/LICENSE`, and replaced Phoenix boilerplate in `site/README.md`.

### Phase 7 — Code Quality & Architectural Hardening
- [x] **7.1 Replace mutable `:persistent_term` cache in `MacroFuzz` with `:ets`**
  - Moved `Cure.Compiler.MacroFuzz` proof cache to `:cure_macro_fuzz_cache` ETS table owned by `Cure.Application`.
- [x] **7.2 Add `@spec`s & owner guards to `Cure.Otp.Builtins`**
  - Guarded `subject_receive/2` and `selector_select_map/3` with `owner == self()`.
- [x] **7.3 Final verification & status update**
  - `MIX_ENV=test mix compile --warnings-as-errors`: pass
  - `mix format --check-formatted`: pass
  - `MIX_ENV=test mix credo --strict`: 45 checks across 1,625 files, 0 issues
  - Targeted ExUnit suite (`temporal`, `protocol`, `doctor`, `mcp`, `lsp`, `cli`, `repl`, `diagnostic`, `otel`, `replay`): `451 tests, 0 failures, 1 excluded`
  - `mix cure.check.docs`: `459` doc snippets passed, `92/92` modules clean
  - `examples/cure_pool/cure` (`5 passed`) & `examples/cure_pool/elixir` (`10 passed`): pass
  - `./cure audit trust --check`: `T1`–`T4` all `ok`
  - Run `mix compile --warnings-as-errors`, `mix format --check-formatted`, `mix credo --strict`, targeted & regression tests, `./cure audit trust --check`, and `./cure doctor`.

### Phase 8 — Context Struct Consolidation, Atom Safety & Repo Cleanup
- [x] **8.1 Trim/archive root clutter, binary PDFs & `proof/README.md`**
  - Archived `AUDIT-20261009.md`, `AUDIT-20261013.md`, `AUDIT-LOOP.md`, `ROADMAP-0.34.md`, and `next.step.txt` into `docs/archive/` (updated `mix.exs`, `docs/README.md`, `docs/LAUNCH-CHECKLIST-0.34.md`).
  - Removed untracked `erl_crash.dump` and 20 tracked binary PDFs (~15 MB) under `docs/research/`; added `docs/research/README.md` policy.
  - Moved the 242 KB historical log in `proof/README.md` to `proof/HISTORY.md` and replaced `proof/README.md` with a concise current-status overview.
- [x] **8.2 Consolidate `Process.put`/`Process.get` compiler state into `%Cure.Compiler.Context{}`**
  - Added typed `Cure.Compiler.Context` (`lib/cure/compiler/context.ex`) with `with_context/2`, `with_field/3`, `snapshot/0` (for explicit parallel `Task` handoff), and clean `Process.get/0` restoration.
  - Migrated 18 compiler/core/elab modules (`BodyElaborationTrace`, `ModulePipeline.Interface`, `Artifacts`, `Artifacts.Lock`, `SourceResolver`, `BufferParse`, `Printer`, `Compiler`, `Project`, `Kernel`, `Inductive`, `GuardLint`, `ProofAdmission`, `Induction.Frame`, `SourceMetadata`, `AttemptCache`, `CallAttemptProfile`, `MacroExpand`, `Emit`, `Program` user-source/index lookups, `Elaborator` desugar gensym) off ad-hoc process-dictionary keys.
- [x] **8.3 Guard atom interning & eliminate closed-set `String.to_atom/1` in lexer/parser**
  - Added `Cure.Compiler.AtomSafety` (`lib/cure/compiler/atom_safety.ex`) with `to_existing_or_string/1`, `to_existing/2`, `check_watermark/1` (85% BEAM atom-table guard), and `intern/1` (255-byte + watermark protection).
  - Migrated closed-set/display/identifier `String.to_atom/1` sites in `Lexer`, `Parser.Fixity`, and `Parser` onto `AtomSafety` / `String.to_existing_atom/1`.
  - Added unit tests in `test/cure/compiler/context_test.exs`.

- [x] **8.4 Split `Cure.Core.Env` (minimal TCB signature) from `Cure.Elab.Env`**
  - Extracted `Cure.Core.Env` into `lib/cure/core/env.ex` with only the 11 minimal TCB signature fields (`families`, `ctors`, `ctor_to_family`, `defs`, `direct_call_summaries`, `totality_components`, `totality_component_of`, `certified`, `totality_certified`, `builtins`, `primitives`) and zero `Cure.Elab.*` dependencies.
  - Added `Cure.Elab.Env` (`lib/cure/elab/env.ex`) owning all 14 elaborator-only fields (`interfaces`, `interface_methods`, `coherence`, `constrained`, `import_modules`, `bare_modules`, `bare_bindings`, `qualified_modules`, `qualified_aliases`, `lemmas`, `equations`, `totality_required`, `module_owner`, `current_def`) with O(1) TCB boundary projections (`to_core/1`, `from_core/1`, `merge_core/2`).
  - Migrated `lib/cure/core/`, `lib/cure/elab/`, `lib/cure/compiler/`, `lib/cure/audit/`, `lib/cure/project/`, `lib/cure/repl.ex`, `lib/antigen/`, and test suites; added TCB boundary tests in `test/cure/elab/env_split_test.exs`.

### Remaining Deferred / Larger Refactors (Track Separately)
- Decompose the 4 God Modules (`elaborator.ex` 18.9k LOC, `parser.ex` 15.9k LOC, `program.ex` 6.6k LOC, `declarations.ex` 5.2k LOC).
- Split `lib/antigen/` out of the shipped `:cure` package into `test/support/` or a separate app.
- Migrate remaining `String.to_atom/1` calls in `elab/` (`declarations.ex`, `program.ex`, `elaborator.ex`) to string-keyed Core identifiers or `AtomSafety.intern/1`.
