# Changelog

All notable changes to Cure are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [0.41.3] -- Elixir Livebook Integration & Browser Notebook Improvements -- 2026-12-25

### Added

- **Elixir Livebook integration (`Cure.Livebook`, `Cure.Livebook.Session`, `Cure.Livebook.Result`, `Cure.Livebook.SmartCell`)**:
  - Added the `~CURE` sigil and evaluation APIs with stateful sessions, session reset and definition inspection, and raw BEAM value interoperability.
  - Added optional Kino integration for rich result rendering and a Cure Smart Cell with cell tags, session selection, and optional Elixir variable binding.
- **Livebook notebook interchange (`Cure.Notebook.Livebook`, `Cure.CLI`)**:
  - Added bidirectional `.cure.md` / `.livemd` conversion, CLI notebook import/export, and `.livemd` execution support.
  - Added `examples/tour.livemd`, expanded `docs/NOTEBOOK.md`, and added Livebook integration, conversion, and browser notebook regression tests.

### Changed

- **Browser notebooks (`CureSiteWeb.Notebook`, `CureSiteWeb.NotebookLive`)**: added mixed Markdown/Cure cells, staleness badges, single-cell execution and session reset, PubSub synchronization, and `.livemd` import/export.
- **REPL value tracking (`Cure.REPL`)**: track `last_value` so Livebook sessions can return raw BEAM expression results to Elixir.

## [0.41.2] -- Executable Notebooks, TypeScript/Rust Type Export & Experimental Typed Hot Code Upgrades -- 2026-12-22

### Added

- **Executable Cure notebooks (`Cure.Notebook`, `Cure.Notebook.Graph`, `Cure.Notebook.Cache`, `CureSiteWeb.NotebookLive`)**:
  - Added headless `.cure.md` notebook execution (`cure notebook run`) evaluating `cure` fenced blocks sequentially in a stateful `Cure.REPL` session, with `skip`, `silent`, and `E###` expected-error cell tags.
  - Added cell dependency-graph analysis (`Cure.Notebook.Graph`) for selective re-evaluation (`--edited N`) and incremental `--watch` mode.
  - Added `.cnb` binary notebook caching (`Cure.Notebook.Cache`, `cure notebook build`, `--no-cache`) with per-cell content/tag hashing and transitive invalidation.
  - Added the `/notebook/:id` browser notebook LiveView on the Cure site (`CureSiteWeb.Notebook`, `CureSiteWeb.NotebookLive`) with supervised per-notebook sessions, idle TTL, heap limits, and global evaluation locking.
  - Added `examples/tour.cure.md`, `docs/NOTEBOOK.md` (wired into `docs/README.md` and ExDoc), and `*.cure.md` verification in `mix cure.check.docs`.
- **TypeScript and Rust type export targets (`Cure.ExportTypes.TypeScript`, `Cure.ExportTypes.Rust`)**:
  - Added `--target typescript` (interfaces, string unions, tagged discriminated unions, and type aliases) and `--target rust` (`pub struct`, `pub enum`, snake_case conversion, and standard derives) to `cure export-types` and `mix cure.export_types`.
- **Experimental typed hot code upgrades (`Cure.Release.*`, `docs/HOT_UPGRADE.md`)**:
  - Added release snapshot introspection (`Cure.Release.Snapshot`), semantic release diffing (`Cure.Release.Diff`), and SMT-backed state migration verification (`Cure.Release.MigrationVerifier`) using Z3 to check refinement-predicate preservation with concrete counterexamples.
  - Added dependency-ordered `.appup` generation (`Cure.Release.Appup`), `:systools` `relup` and `.tar.gz` packaging (`Cure.Release.Relup`), and live in-VM upgrade application (`Cure.Release.Upgrade.apply_appup_live/3`).
  - Extended `cure release` and `mix cure.release` with `--upgrade-from`, `--dry-run`, `--strict-smt`, `--tar`, and `--with-proof`, preserving prior release versions in place.
  - Registered diagnostics `E124` (`:unmigrated_state`), `E125` (`:migration_violates_invariant`), and `E126` (`:upgrade_relup_failed`), and documented the workflow in `docs/HOT_UPGRADE.md` and `docs/APP.md`.

### Changed

- **REPL diagnostics & status tracking (`Cure.REPL`)**: recorded structural `last_status` and `last_error_code` across all evaluation and compilation failure paths so notebooks and tooling can inspect cell outcomes reliably.
- **Site sandbox evaluation (`CureSiteWeb.Eval`)**: added configurable `:timeout_ms` and `:max_heap_words` options and replaced hardcoded stdlib module count assertions with structural invariants in `CureSite.StdlibTest`.

### Fixed

- **Shared `Cure.ExportTypes` AST extractor (Protobuf, TypeScript, Rust)**: fixed record field extraction (`:named_implicit_pat`), named type resolution (`:variable`), type application mapping (`:function_call`), and type alias RHS extraction (`:type_annotation` children), which previously caused Protobuf exports to emit empty messages or fallback types.
- **Formatter diff output (`cure fmt --diff`)**: fixed the unified diff hunk builder to include inserted lines and accurate per-line numbering.
- **Notebook cache paths & pruning (`Cure.Notebook.Cache`, `Cure.CLI`)**: handled two-segment `.cure.md` paths (`tour.cure.md` -> `tour.cnb`), fixed cache tag-hashing and cell pruning, intersected `--edited` with stale cells, and validated `--edited` bounds.
- **Release `sys.config` target path (`Cure.Release`)**: fixed `write_sys_config` to write into `release.vsn`.

## [0.41.1] -- Interface Polymorphism, Property-Based Testing & Tooling Fixes -- 2026-12-21

### Added

- **Interface polymorphism**:
  - Added associated types, multi-parameter interfaces, and qualified interface method calls with call-site ambiguity diagnostics.
  - Added `dyn Interface` existential values with automatic packing and BEAM dictionary dispatch.
  - Added grade-0 `@law` proof fields, checked during elaboration and erased at runtime.
  - Documented the new interface syntax and behavior in the language, type-system, and standard-library guides.
- **Property-based testing (`Std.Gen`, `Std.Test`)**:
  - Added polymorphic generator combinators for mapping, sequencing, options, tuples, lists, weighted choices, and bounded filtering.
  - Added custom-shrinker and size-aware property runners, interface-driven shrinking, and assertion-style property checks with minimized counterexamples.
  - Added regression coverage for generator composition, shrinking, and user-defined record shrinkers.

### Changed

- **Type-directed shrinking (`Std.Gen.Shrink`)**: use the `Shrink(t)` interface to select shrinkers, including implementations for integers, booleans, options, and lists, instead of silently accepting unsupported types.

### Fixed

- **Elaboration and substitution**: prevent synthetic binder collisions in nested patterns, respect shadowing during let/lambda substitution, and report `E093` when a non-inferable let substitution would be captured by a lambda.
- **Interface tooling**: corrected interface-polymorphism regressions across elaboration, audit, printing, and diagnostics.
- **Recursive source discovery**: traverse nested directories consistently across audit and project tooling while excluding ignored `_build` and `deps` paths even when reached through symlinks.
- **LSP launcher**: resolve symlinked `cure-lsp` paths correctly.

## [0.41.0] -- Complete 286-Module Agda Soundness & Kernel-Correspondence Development, Cross-Root `proofs/` Resolution & `setup-cure` Action Updates -- 2026-12-18

### Added

#### Complete 286-Module Agda Soundness & Kernel-Correspondence Development (`proof/`, `docs/SOUNDNESS.md`)

- **M11 semantic positivity, totality, SCC certification & direct-call extraction**:
  - Added `Core.StrictPositivity` and `Proof.StrictPositivityExamples` mirroring `Cure.Core.Inductive` (`StrictlyPositive`, `NotOccursDeep`, beta-redex normalization, self-arg guard, nested instantiation, conservative opaque/constructorless rejection, `check-sp-sound`, and covariant functoriality `sp-map`).
  - Added `Core.SizeChange` mirroring `Cure.Core.SizeChange` with semiring laws, measure soundness (`compose-holds`), diagonal refutation, and a constructive finite-closure pigeonhole idempotent power theorem (`finite-power-idempotent`, `saturated-cycle-no-fixpoint`) with zero postulated size-change or Ramsey principles.
  - Added `Core.SCCCertificate`, `Core.TotalityCertificate`, and `Proof.TotalityExamples` with two-tree strong connectivity (`component-strongly-connected`), condensation rank acyclicity (`cross-component-acyclic`), finite `Base`/`Compose` replay (`verify-edge-sound`), cycle-fixpoint impossibility (`totality-certificate-no-cycle-fixpoint`), and an identity-bound `Core.DeltaPolicy` bridge (`certified-policy`, `certified-unfold-sound`, `stale-body-stays-folded`).
  - Added `Core.DirectCallExtraction`, `Proof.DirectCallExtractionExamples`, and ExUnit cross-check `test/cure/core/m11_direct_call_extraction_test.exs` proving direct-call extraction completeness (`extract-globals-complete`), terminal-boundary separation (`ordinary-not-terminal`, `uncertified-user-not-builtin`), and body edge completeness soundness (`extracted-completeness-sound`).
- **M12 unified G1/G2/G3 + M11 soundness composition**:
  - Added `Core.SoundnessComposition` and `Proof.SoundnessCompositionExamples` composing `Core.G2Admission` (G1/G2), `Core.G3Refinement` (G3), `Core.StrictPositivity`, `Core.SCCCertificate`, and `Core.TotalityCertificate` (M11) into a single fail-closed `ComposedSoundnessReceipt` and `admit-composed` driver with a nonempty end-to-end instance and 4 fail-closed negative controls.
- **M3 host `Context` correspondence**:
  - Added `Core.HostContextCorrespondence`, `Proof.HostContextCorrespondenceExamples`, and ExUnit cross-check `test/cure/core/m3_host_context_correspondence_test.exs` transcribing `Cure.Core.Context` (`empty`, `extend`, `extend_def`, `lookup`, `grade`, `env`, `neutral_env`) and proving universal `ContextRel` preservation with `Core.ClosureContext.Store`.
- **M5a operational normalization policy & delta-policy completeness**:
  - Added `Core.NormalizationPolicy`, `Proof.NormalizationPolicyExamples`, `Proof.DeltaPolicyCompleteness`, `Proof.DeltaPolicyCompletenessExamples`, and ExUnit cross-check `test/cure/core/m5a_normalization_policy_test.exs` covering dynamic fuel counter arithmetic, nested budget save/restore, lazy stuck-case folding, unified builtin-op + delta dispatch, and converse delta-policy completeness (`policy-certified-complete`, `policy-reducible-complete`, `delta-iff-certified`, `step-head-delta-complete`).
- **M5b joint eta-enabled conversion model & executable NbE eta correspondence**:
  - Added `Proof.JointEtaConversionModel` and `Proof.JointEtaConversionExamples` inhabiting the full `Core.Typing.Conversion` record (`eta-conversion`) via confluent parallel eta-reduction (`_⇉η_`, 1-step diamond, Church-Rosser confluence `⇉η*-cr`) over `Core.LiteralExpansion.expand` with zero new postulates.
  - Added `Proof.NbeEtaCorrespondence`, `Proof.NbeEtaCorrespondenceExamples`, and ExUnit cross-check `test/cure/core/m5b_nbe_eta_correspondence_test.exs` transcribing `Cure.Core.Conv.eta_eq?/4` and grade-checked lambda comparison over `Core.ClosureEval.Value` (`nbe-eta-neutral-complete`, `nbe-eta-matches-joint-model`, and grade/atom/type mismatch rejections).
- **M7a/M7b/M7c kernel coverage slices**:
  - **M7a**: Added `Core.BuiltinOps`, `Core.LevelTerms`, `Core.FloatPayloads`, their example modules, and ExUnit cross-checks (`test/cure/core/m7a_level_terms_test.exs`, `test/cure/core/m7a_float_payloads_test.exs`) covering indexed `Bounded(hi)`, nominal `CharValid`, saturated builtin op folds, first-class universe level terms and canonical max-plus level algebra (`no-type-in-type`, `level-term-erases`), and payload-preserving finite floats with explicit IEEE-754 non-finite exclusions.
  - **M7b**: Added `Core.SubtypingAndOpaque`, `Proof.MotiveCorrespondence`, and example modules covering the opaque ex-falso firewall, asymmetric directed subtyping, effect continuation grade/non-dependence constraints, and fresh-value vs. curried motive correspondence.
  - **M7c**: Added `Core.IndexUnification`, `Proof.DependentIndexedCase`, and example modules covering three-valued index unification (`uv-solved`/`uv-undecided`/`uv-impossible`), compact `Nat`/`Bounded` bridges, and GADT indexed case coverage integrated with `Core.DependentTyping.Typing.Branches` and `Core.Reduction.findBranch`.
- **Soundness documentation & registry**:
  - Registered all new modules in `proof/check.sh` and updated `proof/PLAN.md`, `proof/README.md`, and `docs/SOUNDNESS.md` (286 modules, 0 open items, exact 2-postulate surface).

### Changed

- **CLI & REPL compile-root import resolution (`Cure.CLI`, `Cure.REPL`)**:
  - Switched `project_source_roots/1` in `Cure.CLI` and project root discovery in `Cure.REPL` from `Cure.Project.source_roots/1` to `Cure.Project.compile_roots/1`, allowing files outside `lib/` (e.g. `test/`, `bench/`, and REPL sessions) to import project proof modules from `proofs/` as well as `lib/`.
- **`setup-cure` GitHub Action (`.github/actions/setup-cure/action.yml`)**:
  - Exported `CURE_HOME` to `GITHUB_ENV`, copied bundled `priv/ebin` (or `_build/cure/ebin`) and `std`, `std_deps`, and `trusted` directories into the cached `cure-bin` directory, and bumped the escript cache key to `v3`.

### Fixed

- **Cross-root proof imports & `mix cure.verify` diagnostics (`Cure.Project.Proof`, `Mix.Tasks.Cure.Verify`)**:
  - Passed `source_roots` to `Cure.Compiler.parse_source/2` in `Cure.Project.Proof.collect/1` so proof modules under `proofs/` resolve imports from `lib/` and custom `source_paths` during parsing (`test/cure/project/kernel_proof_export_test.exs`).
  - Updated `mix cure.verify` proof-collection error reporting (`collection_reason/1`) to report the failing file path and specific failure kind (missing imported module, parse/lex/edition/type error) instead of a generic rejected-witness error (`test/mix/tasks/cure.verify_test.exs`).

## [0.40.1] -- Compiler Tips `H020`–`H021`, `Std.String.split_all`/`split_lines`, Editor Highlighters, Mix Guide & Printer Fix -- 2026-12-10

### Added

- **Compiler Tips `H020` and `H021` (`Cure.Compiler.Tips`, `Cure.Diagnostic.Registry`)**:
  - Added `H020` (`:multiline_doc_to_fenced`) to suggest fenced `### ... ###` doc blocks for 3+ line attached or standalone `##` doc comments (skipping blocks containing `###` lines such as Markdown level-3 headings), pointing the diagnostic span at the opening `##` line.
  - Added `H021` (`:unit_let_to_bare_stmt`) to suggest bare `expr` statements for non-final `let _: Unit = expr` (and `Std.Unit.Unit`) bindings inside blocks, while guarding against false positives on final statements, `do` blocks, inline `let ... in`, unannotated `let _ =`, `have`/`do_bind`/graded bindings, and checking-only/compound RHS forms.
  - Both codes are registered in `Cure.Diagnostic.Registry` (`cure explain H020` / `cure explain H021`, suppressible via `@allow(...)` or `--no-tips`) and covered by regression tests in `test/cure/compiler/tips_test.exs`.
- **Empty-preserving string splitting (`lib/std/string.cure`, `lib/trusted/file.cure`)**:
  - Added `Std.String.split_all/2` and `Std.String.split_lines/1` preserving leading, trailing, and adjacent empty segments / blank lines (complementing `Std.String.split_on/2` and `Std.String.lines/1`), cross-referenced in `Std.String` and `Trusted.File.read_lines/1` doc comments and covered in `test/cure/stdlib/char_string_behavior_test.exs`.
- **Mix integration guide & mascot site page (`docs/MIX_INTEGRATION.md`, `site/priv/pages/mascot.md`)**:
  - Added a Mix integration guide wired into `docs/README.md` and `mix.exs` ExDoc extras, and added the Cure mascot page and assets to the website.

### Changed

- **Editor plugins, syntax highlighters & LSP (`tree-sitter-cure`, `highlightjs-cure`, `neovim-cure`, `vscode-cure`, `zed-cure`, `Cure.LSP.Server`)**:
  - Updated grammar rules, highlight queries, snippets, WASM bundle, Zed grammar rev, and LSP server support for Cure v0.40.0 syntax and keywords.
- **CI Dialyzer PLT caching & stdlib doc groups (`.github/workflows/ci.yml`, `lib/cure/doc/stdlib_groups.ex`)**:
  - Keyed Mix and Dialyzer PLT caches on resolved `steps.beam.outputs.{elixir,otp}-version`, scoped the Dialyzer cache to `.dialyzer/*.plt*` with an automatic rebuild fallback, and added `Std.Arithmetic.Int` to `Cure.Doc.StdlibGroups`.

### Fixed

- **Lossless printer round-tripping for fenced `###` doc comments (`Cure.Compiler.Printer`)**:
  - Emitted multi-line `:doc_comment` trivia as fenced `### ... ###` blocks instead of splitting into separate `## ` lines, preserving lossless round-tripping and idempotency (`test/cure/compiler/lossless_roundtrip_test.exs`).

## [0.40.0] -- Type-Level Infix Operators, Expanded `^x` Pin Patterns, First-Class `proofs/`, Ergonomics Sugar, 19 Distinct Compiler Tips (`H001`–`H019`), TCB Env Split & Audit Hardening -- 2026-12-09

### Added

#### Type-Level Custom & Built-In Infix Operators (#89)

- **Fixity-driven type-argument parsing (`Cure.Compiler.Parser`)**:
  `parse_type_or_proposition/2` now consults the module's active `FixityTable`
  (`infix_token?/2` and `prefix_token?/2`, excluding `.` and `=`) instead of
  checking only the hardcoded comparison/arithmetic token list, and admits `[`
  list-literal openers in type-argument positions. Declared custom infix
  operators (such as `++` or operators in custom `precedencegroup`s),
  built-in `<>` and `|>`, parenthesized chains `(xs ++ ys) ++ zs`, and list
  literals (`[] ++ xs`, `[1, 2] ++ [3]`) now parse directly inside
  `Equivalent(...)`, indexed ADT constructor results, and `typealias`
  definitions without falling back to prefix calls like `Std.List.append/2`
  (closes #89).
- **Index expression lowering (`Cure.Elab.Declarations`)**: routes
  `:overloaded` binary operators, `<>`, and `{:list, ...}` literals in
  `idx_to_core/5` through `lower_index_expression/4` when a typing context is
  present, with a fallback to `lower_applied_type/6` for `:overloaded`
  operators in context-free positions such as `typealias` RHS.

#### Expanded `^x` Pin Patterns

- **Uniform pin pattern lowering (`Cure.Elab.Elaborator`)**: lowers all
  `{:pin, _, [inner]}` patterns — both top-level and nested inside tuples,
  lists, records, and ADT constructors — to a fresh binder plus an equality
  guard conjoined ahead of any user `when` guard, supporting primitives,
  `String`, and all `Equatable` types uniformly.
- **Guard threading & substitution**: threads `:guard` through as-pattern,
  tuple-arg, tuple-column, and `try_tuple_match` lowering, supports
  interleaving top-level pin/guarded variable arms with literal and
  constructor arms in any order, and updates `pattern_binders/1` and
  `subst_surface_var`/`subst_surface_meta` so pinned references participate in
  outer `let`/destructuring substitution without binding or capturing inner
  names.

#### Compiler Tips (`H001`–`H019`) & LSP / CLI Integration

- **Read-only Compiler Tips pass (`Cure.Compiler.Tips`)**: non-fatal `:hint`
  diagnostics (LSP severity 4) suggesting idiomatic Cure sugar and
  `Std.*`/`Trusted.*` helpers, with distinct registered and `cure explain`-able
  codes **`H001` through `H019`** in `Cure.Diagnostic.Registry`:
  - `H001` (`nested_match_to_bind_pipe`), `H002` (`nested_calls_to_pipe`),
    `H003` (`bool_match_to_pickup`), `H004` (`bool_pickup_to_logical_op`),
    `H005` (`nested_pickup_to_flat`), `H006` (`pickup_to_match`),
    `H007` (`tuple_unpack_to_projection`), `H008` (`option_match_to_helper`),
    `H009` (`match_arm_pickup_to_guard`), `H010` (`body_match_to_multi_clause`),
    `H011` (`single_ctor_type_to_record`), `H012` (`zero_minus_to_negation`),
    `H013` (`nested_cons_to_multi_head`), `H014` (`raw_file_extern_to_trusted`),
    `H015` (`stdlib_idiom`), `H016` (`list_pipeline_to_comprehension`),
    `H017` (`nested_lambda_to_multi_param`), `H018` (`eta_wrapper_to_bare_fn`),
    and `H019` (`consecutive_uses_to_group`).
- **Suppression & CLI/LSP UX**: supports `@allow(:tips)`, `@allow(:rule_name)`,
  and `@allow(:H0xx)` decorators, `--hints` / `--tips` on `cure compile` and
  `cure run`, `--no-tips` / `--no-hints` on `cure check`, and dark-blue/aqua
  single-pointer terminal rendering.
- **Battle-tested rule hardening**: hardened `H004` (`bool_pickup_to_logical_op`)
  never to drop nested `pickup` branches or emit invalid `and`/`or` over
  multi-statement `let` blocks; hardened `H006` (`pickup_to_match`) to require
  3+ clauses for general subject dispatch and mark non-literal /
  negative-literal equalities as requiring `when` guards; hardened `H009`
  (`match_arm_pickup_to_guard`) to skip literal arms (which cannot carry
  `when` guards under `E093`); and hardened `H002` (`nested_calls_to_pipe`) to
  require contiguous single-use `let` chains pointing at the first `let`.

#### Cure Ergonomics Sugar & Container-First Standard Library

- **Ergonomics sugar**: added operator placeholder lambdas (`_ != ""`,
  `_ + 1`, `_ * _`), ADT parameter & tuple literal patterns, pipe-into-`match`,
  pipe into bare qualified names, bare `Unit` statements in blocks,
  `const`/`local const`, inline `proof name : lhs == rhs`, `matches(x, Pat)`
  (guarded with `Env.resolve_key` so `Std.Regex.matches/2` takes precedence),
  and grouped `use Std.{Io, String, List, Map}` expansion in `DepGraph`.
- **Container-first collections & `Trusted.*` helpers**: standardized
  `Std.Map`, `Std.Set`, and `Std.NonEmpty` on container-first argument order,
  added `Std.*` and `Trusted.*` helpers (now 93 canonical modules: 86 `Std.*`
  + 7 `Trusted.*`), and proved `Std.List.replicate/2` total via structural
  recursion on `Nat`.

#### First-Class `proofs/` Source-Root Tier

- **Project-level `proofs/` directory (`Cure.Project`, `Cure.Project.Proof`)**:
  introduced `[project] proof_paths` (default `["proofs"]`) independent of
  `source_paths`, with `proof_roots/1`, `compile_roots/1`, `source_files/1`,
  `source_files_at/1`, `legacy_proof_files/1`, `migrate_proofs/2`, and
  `cure migrate --proofs` (plus `--dry-run`).
- **End-to-end consumer wiring**: updated `Publisher`, `Audit.Source`,
  `LSP.Server`, `CLI`, `Fix`, `ExportTypes`, `Doctor`, and `Story.Outline` to
  discover `proofs/` alongside `lib/` and fixed `Cure.Project.Proof.collect/1`
  to respect custom `source_paths`.

### Changed

#### Minimal `Cure.Core.Env` TCB Split & 100% Quote/Eval Replay Coverage

- **TCB environment split (`Cure.Core.Env` vs `Cure.Elab.Env`)**: split the
  monolithic environment struct into a minimal 11-field TCB signature
  (`Cure.Core.Env`, zero `Cure.Elab.*` dependencies) and a 14-field elaborator
  environment (`Cure.Elab.Env`) with O(1) `to_core/1`, `from_core/1`, and
  `merge_core/2` conversions.
- **100% Antigen `KernelProbe` replay coverage**: extended banked
  `KernelProbe` checks in `lib/antigen/assays/kernel_probe.ex` to cover
  `Cure.Core.Quote` (41/41, 100%) and `Cure.Core.Eval` (118/118, 100%).

#### CLI, Formatter & Round-Trip Hardening

- **Project-wide `cure compile` & CLI UX**: `cure compile` with no arguments
  now compiles the entire `Cure.toml` project; added `--version`/`-V`,
  per-command help, multi-file `cure check`, path-validated `cure test`, and
  auto-detected terminal width & color in diagnostics.
- **Formatter round-trip safety (`Printer`, `AlgebraFormatter`, `Formatter`)**:
  fixed multi-statement lambda block indentation after `->`, preserved fenced
  `### ... ###` doc comments without fusing into `##` docstrings, grouped
  consecutive `use` imports tightly, and hardened `verify_algebra/2` with
  doc-comment token-stream equivalence (`:doc_comment_mismatch`).

### Fixed

#### v0.39.0 Security, Soundness, Runtime & Tooling Audit Remediation

- **Security & soundness**: moved disk interface/macro caches out of shared
  `/tmp` into user-private XDG/home cache with SHA-256 framing; passed
  `[:safe]` to `Journal` `binary_to_term`; fixed `Normalise.reduce_unfolded`
  constructor matching; fixed `Temporal.Checker` universal `AF`/`AU` and
  `bound_exceeded` semantics; tightened `Project.Proof.Verifier`; implemented
  `Protocol.Verifier` deadlock checking; and guarded
  `MacroValidate.check_expansion_proofs/2` outside `:test`.
- **Runtime, SMT, LSP, MCP & REPL**: hardened `SMT.Process` (deadlines, port
  restart, `noeol` reassembly); supervised ETS table ownership in
  `Cure.Application`; fixed `Journal` key collisions and `Replay` FSM leaks;
  eliminated `Doctor` E014 false positives; preloaded stdlib in `cure lsp`/
  `cure mcp`; fixed LSP `didClose` cache wipe and `codeLens` capability;
  brought the MCP server into JSON-RPC 2.0 compliance (documented in
  `docs/MCP.md`); and fixed REPL history dedup/multiline escaping and
  completer sync.
- **Packaging, CI & Dialyzer**: pruned stale `.cure_generations` and dangling
  staged symlinks before `escript.build`; restored 45 Credo checks via
  disabled-list config; fixed Dialyzer warnings in `SourceRegistry.register/4`;
  added `examples/cure_pool` to `cure.check.projects`; updated
  `examples/traffic_light.cure`; and synced editor extensions (`vscode-cure`,
  `zed-cure`) and website stdlib docs (93 modules).

## [0.39.0] -- Kernel-Replayable Proofs, Arithmetic Propositions, 92/92 Formatter Round-Trip, `setup-cure` & Upstream ExDoc -- 2026-12-07

### Added

#### Kernel-Replayable `.cureproof` Export & Offline Verification

- **Checked `.cureproof` export (`Cure.Project.Proof`)**: replaced the stubbed
  `proof_collect` loop in `Cure.Project.Proof.collect/1` with checked parsing
  and elaboration via `Cure.Compiler.parse_source/2` and
  `Cure.Compiler.check_source/2`, propagating compile errors instead of silently
  suppressing them and exporting `:kernel_proof` certificates for every `proof`
  container.
- **Offline kernel replay (`Cure.Project.Proof.Verifier.verify_one/2`)**:
  validates module ownership, statement equality, absence of holes/externs, and
  totality certification, then replays every exported theorem directly through
  `Cure.Core.Kernel.check_def_type/2` and `Cure.Core.Kernel.check_def/2`.
- **Safe Core deserialization (`Cure.Project.Proof.deserialize/1`)**: decodes
  user-authored Core atom keys safely after magic/version/gzip and structural
  validation.
- **End-to-end tamper & replay test suite (`Cure.Project.KernelProofExportTest`)**:
  covers multi-module export, serialization/deserialization, strict kernel
  replay, fail-closed tamper rejection (mutated body, mutated statement,
  injected hole, forged totality, missing definition), and compile-error
  propagation.

#### Arithmetic Propositions & `Std.Arithmetic.Int`

- **`Std.Arithmetic.Int` (`lib/std/arithmetic_int.cure`)**: new `@prelude`
  module (`@group(:core)`) providing `@reducible` named prefix integer
  arithmetic (`add/2`, `sub/2`, `mul/2`) usable in proposition arguments and
  ordinary expressions without an explicit import (deliberately omitting an
  ambient `rem` so it does not capture inferred remainder indices in
  `Std.Data.Suffix`).
- **Arithmetic & term-application proposition syntax (`Cure.Compiler.Parser`)**:
  extended `parse_type_or_proposition/2` to admit binary arithmetic and bitwise
  operators (`+`, `-`, `*`, `/`, `%`, bitwise ops), leading unary operators
  (`-`, `not`, `~`), and term-level applications (`f(x)`) inside type-position
  arguments — enabling propositions such as `Equivalent(Int, h, h + 1)` and
  `Equivalent(Nat, plus(n), n)` (closes #98).
- **Index arithmetic lowering (`Cure.Elab.Declarations`)**: lowers arithmetic
  and unary expressions in type-index positions via `lower_index_expression/4`
  and `index_arith_global/2` without reflecting them into `IsTrue(·)`,
  preserving Int/Float dispatch and open neutral spines. Includes regression
  coverage for left-associative multiplication chains (PR #99).

#### CI Distribution & Project-Local Trust Auditing

- **`setup-cure` GitHub Action (`.github/actions/setup-cure/`)**: composite
  action supporting `latest`, release tags (with bare semver normalization),
  branches, and commit SHAs; downloads and SHA-256-verifies prebuilt release
  escripts with automatic source-build fallback for branches, SHAs, or OTP
  mismatches; supports optional `install-z3` and exposes `cure-ref`,
  `cure-version`, and `install-method` outputs.
- **Platform-agnostic release escript (`.github/workflows/release.yml`,
  `RELEASE.md`)**: publishes `cure-vX.Y.Z.escript` (+ `.sha256`) alongside the
  legacy `linux-x86_64` asset.
- **Project-local `cure audit trust` & `--path <dir>` (`Cure.Audit.Source`,
  `Cure.CLI`)**: `cure audit trust <Module>` now locates project-local modules
  (neither `Std.*` nor `Trusted.*`) via `:project_source_dir`, `--path <dir>`,
  or conventional `lib/`, `src/`, and `.` directories.

### Changed

#### Lazy Head-Guided Normalization & Proof-Preserving Equations

- **Head-guided elaboration & conversion (`Cure.Elab.Elaborator`,
  `Cure.Elab.Unify`, `Cure.Core.Kernel`)**: exposes expected type heads before
  implicit solving and union/refinement probes while retaining checked
  full-normalization fallbacks for computed indices, and prefers
  complete-application conversion before incompatible partial spines without
  changing the trusted conversion rules.
- **Branch-local defining equations (`Cure.Elab.Equation`,
  `Cure.Elab.Declarations`)**: generates defining equations by reducing the
  owner's constructor branch rather than eagerly evaluating nested field
  computations (retaining the original normalization fallback for rejected
  convoy candidates), reifies constructor diagnostics at the correct binder
  depth, and preserves numeric-index handling for unsolved metavariables.

#### Upstream `ExDoc` Adoption

- **Retired the vendored `vendor/ex_doc/` fork**: switched `mix.exs` to
  upstream `ex_doc` registered via `config/config.exs`
  (`config :ex_doc, languages: [cure: Cure.Doc.ExDoc.Language]`), removing the
  entire vendored copy from the repository.
- **Native `ExDoc.Language.info/0` integration (`Cure.Doc.ExDoc.Language`,
  `Cure.Doc.ExDoc.Theme`)**: migrated from `highlight_info/0` to upstream
  `info/0`, declaring Cure's language metadata, `Makeup.Lexers.CureLexer`, and
  warm orange light/dark theme directly.

#### Formatter Strictness & Tooling Performance

- **Fail-closed `cure fmt` (`Cure.CLI`, `Cure.Compiler.Formatter`)**: `cure fmt`
  and `cure fmt --diff` now refuse to overwrite files and exit non-zero on any
  parse or round-trip verification failure instead of silently falling back to
  the unformatted source.
- **Faster stdlib & audit I/O**: parallelized
  `Cure.Doc.Coverage.stdlib_modules/1` with `Task.async_stream/3`, cached
  declared-module header harvests in ETS (`Cure.Audit.Source`), used `:raw`
  file probes in `Cure.Compiler.SourceResolver` and
  `:file.read_file_info/2` (`[:raw, {:time, :posix}]`) in
  `Cure.Compiler.Parser.FixityResolver`, and added a `backend:` option plus
  `-S` Python startup and 2s port-exit grace in `Cure.Compiler.Artifacts.Lock`.
- **Site & stdlib docs**: published the `v0.38.0` announcement post and ExDoc
  pages for `Std.CodeGen` and `Trusted.*` on the website.

### Fixed

- **92/92 stdlib algebra formatter round-trip (`Cure.Compiler.AlgebraFormatter`,
  `Cure.Compiler.Printer`, `Cure.Compiler.Formatter`)**:
  - Preserved module decorators (`@group`) and module doc comments inside module
    bodies in `AlgebraFormatter`.
  - Fixed `Printer` round-trip gaps for function types `(A) -> B`, curried
    callees `f(x)(y)`, graded params (`@erased`/`@linear`) and graded implicit
    binders, `public use`, `interface ... requires ...`, doc comments inside
    `interface`/`implementation` blocks, function `! Effects`, `type Unit = ()`,
    typed `rec`/`type`/`opaque type` parameters, exact integer literals
    (`0x85`), `computed_literal` macro rules, and `induction` case indentation.
  - Prevented `Printer.render_with_doc/3` from duplicating doc comments already
    attached as leading trivia (`has_doc_trivia?/1`).
  - Cleaned generated algebra layout whitespace without modifying literal
    contents, and normalized keyword-list metadata ordering and source-position
    spans/tokens in `Formatter.verify_algebra/2` to eliminate false
    `:ast_mismatch` failures.
  - Fixed misplaced `end` in `lib/std/otp.cure` after `MonitorKind` and
    `monitor_kind_atom/1`.
- **Safer comment parsing (`Cure.Compiler.Parser`)**:
  - Added `skip_variant_trivia/1` so `#` line comments and `##`/`###` doc
    comments trailing or separating ADT sum-type variants no longer truncate
    variant lists with spurious `Unexpected token "|"` errors.
  - Fixed comment-preserving parsing of consecutive doc-comment blocks
    separated by `#` line comments (`parse_documented/3`,
    `parse_block_documented/4`, `parse_definition_block_with_lead_doc/1`).
- **Multi-certificate ETS accumulation (`Cure.Project.Proof.deposit/1`)**:
  split `ensure_ets/0` from `reset_ets/0` so multiple deposited certificates
  accumulate instead of wiping the table on each insert.
- **`cure verify --strict` on projects without proof artifacts
  (`Mix.Tasks.Cure.Verify`, `Cure.Project.Publisher`, `Cure.Release`)**:
  exits `0` when no `.cureproof` artifacts exist (failing only on actual
  verification or artifact errors), forwards `strict:` across all verify paths,
  and propagates `Proof.collect/1` errors cleanly.
- **CI, linter, Dialyzer, and test stability**: hardened
  `Antigen.Generators.Term` and refreshed coverage baselines, stabilized
  `Trusted.Env` CI tests, split `canonical_module_pipeline_stdlib_test.exs`,
  and resolved Dialyzer and Credo warnings.

## [0.38.0] -- The Trusted Layer (`Cure.Trusted`), Mechanical Trust Contracts & Hardening -- 2026-12-04

### Added

#### The Trusted Layer (`Cure.Trusted`)

- **`Trusted.*` namespace (`lib/trusted/`, `docs/TRUSTED.md`)**: a second-level
  standard library for operations that cannot be proved total — file I/O,
  environment variables, OS entropy, and monotonic clocks. `Std.*` stays
  kernel-checked and proof-carrying; `Trusted.*` is trusted, annotated, audited,
  and total at its public surface, and the namespace says which.
- **Trust contract (T1–T4)**: every `Trusted.*` module must (T1) keep its public
  surface total — fallible operations return `Result(T, E)` or `Option(T)`,
  never a bare `Tuple` or `Binary` (save the narrow single-call pass-through
  exception for pure `Binary` carriers such as OS entropy); (T2) document every
  reachable `@extern` with an attached `## Trust:` block naming the exact MFA
  and OTP contract relied on; (T3) make no proof claims; (T4) maintain a
  deterministic, reviewed `.trust` axiom snapshot.
- **Namespace plumbing & `:trusted` preload group**: `lib/trusted/` is on the
  `use` resolution path (`Cure.Stdlib.Paths.trusted_source_dirs/0`,
  `all_source_dirs/0`), swept in the foundation stage
  (`Cure.Stdlib.Packages.trusted_sources/0`), bundled to `priv/trusted/` with
  `.trust` baselines (`mix cure.bundle_stdlib`), and claimed by the stdlib
  artifact manifest alongside `Cure.Std.*.beam`. `:trusted` is a real preload
  group: `:all` includes it, while selecting any `Std` group does not drag it
  in.
- **`Trusted.Error`**: shared `FileError` ADT plus `classify/1` and
  `describe/1`, with `IoError(Atom)` as an honest open tail for platform- and
  release-specific POSIX reasons.
- **`Trusted.File`**: total, UTF-8-strict file I/O and filesystem inspection:
  - Read path: `read/1` (strict UTF-8 returning `Error(InvalidUtf8())` rather
    than replacement characters) and `read_binary/1`.
  - Write path: `write/2` and `write_binary/2` (atomic visibility via
    exclusively opened, uniquely named sibling staging files with bounded
    collision retries, owned-descriptor writes, close-before-rename, and
    strictly owned failure cleanup that preserves pre-existing staging files,
    symlinks, and hard links), `append/2` (deliberately non-atomic single
    `:append` write), `remove/1` (`Error(NotFound())` on missing paths), and
    `mkdir_p/1` (idempotent only when the existing target is verified to be a
    directory).
  - Inspection path: `exists?/1`, `directory?/1`, `size/1`, and `list/1`
    (sorted entries without `.`/`..`), discriminating `:file` replies before
    projecting nested `#file_info{}` fields.
- **`Trusted.Env`**: `get/1` (`Option(String)`), `get_checked/1`
  (`Result(Option(String), FileError)`), `has?/1`, and `names/0`. Reads each
  variable once through a narrow typed host boundary so concurrent updates
  cannot corrupt a read, keeps unset (`None()`) distinct from deliberately empty
  (`Some("")`), rejects empty names and names containing `=` or NUL with typed
  failures, and documents OTP-decoded text semantics honestly.
- **`Trusted.Random`**: `bytes/1` (`Binary` via `:crypto.strong_rand_bytes/1`,
  returning empty binary on negative lengths) and `int_in/2` (uniform via
  rejection sampling rather than modulo bias).
- **`Trusted.Time`**: `monotonic_us/0`, `monotonic_ms/0`, `elapsed_us/1`,
  `elapsed_ms/1`, `sleep_ms/1`, and `sleep_us/1` (rounding sub-millisecond
  requests up to `1ms` rather than truncating to a no-op).
- **`Trusted.Probe`**: namespace wiring probe used by the Phase 0 gate.
- **`Trusted.Process` deliberately omitted**: rejected by the compiler
  (`E093: UNINDEXED PROCESS TYPE WAS RETIRED`); `Std.Otp.Raw` remains the sole,
  indexed concurrency trust boundary.

#### Mechanical Trust Contract Enforcement & Reviewed Snapshots

- **`Cure.Audit.Trusted` & `cure audit trust --check`**: enforces T1–T4
  mechanically and fail-closed over `lib/trusted/` (and runs in CI after
  `mix cure.check.stdlib`):
  - Inspects normalized Core result types to catch raw `Tuple`/`Binary` carriers
    and `Equivalent(...)` proofs hidden behind inferred, chained, parameterized,
    or imported type aliases, macro-generated definitions, nested/higher-order
    proof results, and same-arity overloads.
  - Binds non-empty lexical `## Trust:` doc blocks directly to actual extern
    targets, rejecting string literals, fenced examples, empty markers, wrong
    targets, missing contracts, and undocumented transitive non-`Std`
    boundaries (reconstructing reachable opaque imported bodies from checked
    defining sources in an audit-only view).
  - Ships six deterministic `.trust` baselines (`lib/trusted/*.trust`) recording
    normalized signature digests, attached `## Trust:` annotations, and
    host-helper contract/source digests. `--check` is strictly read-only and
    fails on missing or drifted baselines, unreadable/empty trees, nested
    layouts, failed elaboration, or exhausted normalization budgets.
  - Includes annotations and helper identities in `Trusted.*` text and JSON
    audit reports while preserving existing `Std.*` report defaults.

### Changed

- **`mix cure.check.stdlib`** sweeps `lib/trusted/` in the same run as
  `lib/std/`, reporting standard and trusted counts separately as `85+6` (`91`
  progress total).
- **`mix cure.check.docs`** puts `lib/trusted` on the snippet source path
  alongside `lib/std`, and **`Cure.Doc.Coverage.stdlib_modules/1`** includes
  `lib/trusted/*.cure` (91/91 modules clean, 458 doc snippets passing).
- **`Cure.Doc.StdlibGroups`** gains a `Trusted (unproved)` group, labelled so a
  reader is never misled about what has been proved.
- **`mix cure.bundle_stdlib`** copies and prunes `.trust` baselines alongside
  `.cure` sources using content-based freshness; CI rebuilds the packaged
  escript before running the T1–T4 gate.
- **`Cure.Stdlib.Paths`** honours `:trusted_source_dir` overrides and derives
  `../trusted` and `../../lib/trusted` from `CURE_LIB`, keeping `Std` lookups
  out of trusted trees.
- **CLI & Mix task `@spec` hygiene**: added `@spec usage_error(String.t()) :: no_return()`
  across `Cure.CLI` and eight `Mix.Tasks.Cure.*` tasks, retiring the stale
  `:no_return` Dialyzer suppression for `lib/mix/tasks/cure.verify.ex`.

### Fixed

- **`Trusted.*` could resolve to a `Std.*` module with the same stem**
  (`Cure.Compiler.SourceResolver`, `Cure.Elab.Program.import_source_path/1`):
  both namespaces previously searched `Paths.all_source_dirs/0`, where `lib/std`
  comes first, causing `use Trusted.Time` to silently resolve to
  `lib/std/time.cure`. Each namespace now searches only its own tree while
  preserving embedded package directories (`lib/std_deps/regex`) for `Std.*`.
- **`BufferParse` treated `Trusted.*` as a user module**
  (`Cure.Compiler.BufferParse.user_module?/1`): excluded `Trusted.*` alongside
  `Std.*` so single-file parsing and `mix cure.check.docs` snippets resolve
  trusted imports cleanly.
- **Defining-equation dependency extraction**: stopped treating
  `vector_width.Empty()` and nested defining-equation calls as module
  dependencies while retaining genuine uppercase qualified module references.
- **Installed-source cache relocation**: validated cached interfaces now
  relocate cleanly to requested installed-source paths without changing semantic
  hashes, relaxing duplicate checks, or allocating when the location already
  matches.
- **Fixture-only artifact sweeps (`BundleStdlibBeams`)**: isolated fixture-only
  sweeps from implicit trusted sources while retaining normal standard/trusted
  packaging.
- **Audit source resolution**: resolves audit targets by declared module
  identity through the active namespace's configured, bundled, and installation
  paths, rejecting ambiguous declarations within the winning source tree.

## [0.37.3] -- Experimental `Std.CodeGen` & CLI Argument Audit -- 2026-12-03

### Added

- **Experimental `Std.CodeGen` (`lib/std/codegen.cure`, `lib/cure/stdlib/cure_std_codegen.ex`, `docs/CODEGEN.md`)**:
  - Added AST-backed Cure-to-Cure code generation built on `Std.Syntax` and
    `Cure.Compiler.Printer`, with `:cure_std_codegen` runtime bridge, stacked
    decorator and doc-comment printer support, fluent pipe-friendly builders,
    `ToSyntax` interface, hygiene helpers, `render_all`, and end-to-end
    fixpoint tests.
- **CLI output routing & argument audit (`Cure.CLI.Output`, `docs/CLI-ARGUMENT-AUDIT.md`)**:
  - Exercised every `cure` escript subcommand and flag, adding regression
    coverage in `test/cure/cli/argument_audit_test.exs`.

### Fixed

- **Escript `Mix.shell/0` crashes (`cure verify`, `cure export-types`)**: routed
  CLI output through `Cure.CLI.Output` instead of `:mix`, and fixed
  `Cure.ExportTypes.parse_enum/2` crashing on enum variants with type-application
  payloads.
- **Fail-closed CLI flag validation**: rejected invalid `--format`, `--target`,
  `--filter`, and `--template` values with `E099` instead of silently falling
  back or minting atoms from user input.
- **`cure new --app` scaffolding**: added missing `mod` declarations and valid
  `app`/`sup` macro syntax (`children []`, dotted `app <Name>.App`, `root`) so
  newly scaffolded OTP applications compile and release cleanly.

## [0.37.2] -- EEP-48 Docs, ExDoc Stdlib, `Cure.toml` Entry Points & Direct REPL -- 2026-12-02

### Added

#### EEP-48 Docs Chunks, ExDoc Integration & 100% Stdlib Documentation

- **EEP-48 `Docs` chunks in compiled BEAMs (`Cure.Doc.Chunk`, `Cure.Compiler.BeamWriter`, `Cure.Compiler.ModulePipeline.Emission`)**:
  - Every compiled `.beam` (including all 84 `Cure.Std.*.beam` modules) now embeds a spec-compliant EEP-48 `Docs` chunk (`:docs_v1`, `:cure`, `"text/markdown"`, localized `%{"en" => ...}` maps, `:erl_anno` line annotations, rendered signatures, and `:extern` / `:clauses` metadata), readable via `Code.fetch_docs/1`, `:beam_lib.chunks/2`, and `Cure.Doc.Chunk.from_beam/1`.
- **ExDoc language adapter & standalone stdlib ExDoc site (`Cure.Doc.ExDoc.Language`, `Cure.Doc.ExDoc.Theme`, `Cure.Doc.StdlibGroups`, `vendor/ex_doc`, `mix docs`, `mix docs.stdlib`)**:
  - Implemented `@behaviour ExDoc.Language` for Cure with `Makeup.Lexers.CureLexer` syntax highlighting, Cure cross-reference autolinking against `ExDoc.Refs`, and Makeup-highlighted `.specs` blocks (including ADT constructors).
  - Vendored `ex_doc` 0.40.4 (`vendor/ex_doc`) with the single `get(:cure, _)` clause in `ExDoc.Language` and added `mix cure.docs.stage_stdlib` so `mix docs` includes all 84 `Cure.Std.*` modules alongside curated `groups_for_extras`.
  - Added `mix docs.stdlib` (`mix cure.docs.stdlib`) to generate a standalone ExDoc site for the 84 `Cure.Std.*` modules only, styled with Cure's warm orange palette (light and dark modes), Cure keyword highlighting in signatures, and 12 curated sidebar groups (`Cure.Doc.StdlibGroups`).
- **Cross-reference linking & docstring coverage gate (`Cure.Doc.Refs`, `Cure.Doc.Coverage`, `mix cure.check.docs`)**:
  - Added `Cure.Doc.Refs` to resolve inline-code references (e.g. `` `Std.Core` ``, `` `map_ok/2` ``) into Markdown links across both ExDoc and `cure doc` (`Cure.Doc.HTMLGenerator`).
  - Added `Cure.Doc.Coverage` and the shrinking `.cure-doc-allowlist` ratchet to `mix cure.check.docs` (plus `--report`), enforcing module docs, `## Examples`, and per-function docstrings for every public function in `lib/std/` and `lib/std_deps/regex/`.
  - Completed 100% documentation coverage across all 73 `lib/std/*.cure` modules and all 11 `lib/std_deps/regex/*.cure` modules, clearing `.cure-doc-allowlist` to 0 remaining entries.
- **Website ExDoc stdlib & versioned docs routes (`site/`)**:
  - Served the built ExDoc-powered standard library documentation directly at `/stdlib` (`https://cure-lang.org/stdlib`), with clean redirects from `/stdlib/:module` bookmarks to their ExDoc module pages.
  - Added `/docs/latest` and `/docs/:version` redirects to HexDocs and advertised the API reference in `llms.txt` (`CureSiteWeb.LlmsController`).

#### Project Tooling & REPL

- **`[entry]` table in `Cure.toml`**: declare the project entry point with `file = "lib/main.cure"` or `module = "Main"`, and run it with a bare `cure run`. An explicit `cure run <file>` still takes precedence; declaring both `file` and `module`, targeting a stdlib module, or failing to load `Cure.toml` reports clear errors.
- **REPL direct evaluation & project loading (`Cure.REPL.DirectEval`, `Cure.REPL`, `Cure.REPL.Session`, `Cure.REPL.Completer`, `Cure.REPL.Docs`)**:
  - Added `Cure.REPL.DirectEval` fast-path evaluator for primitive literals, literal lists/tuples, and direct calls to loaded Cure BEAM modules, active `Repl.Session` exports, and imported modules without synthesizing and compiling a temporary `Repl.M<N>` wrapper module.
  - Added automatic project module loading on REPL startup when launched in a `Cure.toml` project, `source_roots` propagation across `:load`, `:reload`, `Session.compile/2`, and `:doc`, and expanded tab completion (`Cure.REPL.Completer`) to include loaded `Cure.*` stdlib and project modules (excluding internal `Repl.*`).

### Changed

- **Website stdlib metadata (`site/lib/cure_site/stdlib.ex`)**: migrated `CureSite.Stdlib` from compile-time `.cure` lexing/parsing to reading EEP-48 `Docs` chunks from `priv/ebin/` via `Cure.Doc.Chunk.from_beam/1`, and unified stdlib Markdown rendering on `Cure.Doc.Markdown` (`:md`).
- **Dialyzer configuration (`mix.exs`)**: added `:ex_doc` to `plt_add_apps`, ignored `:cure` in the PLT, and excluded Cure-compiled BEAMs (`/Cure\..*\.beam`) lacking Core Erlang `debug_info`.

### Fixed

- **Doc extractor & printer completeness (`Cure.Doc.Extractor`, `Cure.Compiler.Printer`)**: fixed `Cure.Doc.Extractor` to capture `:indexed_type` (ADTs), `:interface`, and `:container`/`:struct` declarations with source lines, signatures, type parameters, indices, and constructor signatures; added top-level `Cure.Compiler.Printer.to_string/3` clauses for `:named_dom` and `:implicit_dom` binders.
- **Prelude interface hash preservation (`Cure.Elab.Program`)**: preserved dependency interface hashes when reusing `:persistent_term`-cached default prelude slices (`record_prelude_interface_hashes/1`).
- **Test suite stability**: allowed optional comment/doc-comment lines before function headers in `test/cure/stdlib/dependent_regex_evidence_test.exs` and stabilized macOS parser scaling and printer totality tests.

## [0.37.0] -- Proof Automation, Well-Founded Recursion, Proof-Carrying Releases & Agda G2/G3 -- 2026-11-29

### Added

#### Proof Automation, Tactics & Well-Founded Recursion

- **Kernel-checked `by ring` tactic (`Cure.Elab.Ring`, `Std.Tactic.ring/1`)**:
  - Normalizes `Equivalent(Nat, lhs, rhs)` goals to canonical sorted sum-of-products polynomials and reconstructs ordinary `Std.Equivalent` Core proof terms re-checked by `Cure.Core.Kernel` (zero TCB changes).
  - Added `@total true` structural induction semiring lemmas to `Std.Proof` (`plus_assoc`, `plus_left_comm`, `plus_cong`) and `Std.Proof.Math` (`multiply_zero_right`, `multiply_succ_right`, `multiply_one_right`, `multiply_comm`, `multiply_plus_right`, `multiply_plus_left`, `multiply_assoc`, `multiply_left_comm`, `multiply_cong`).
- **`by omega` Nat order support & kernel-checked Farkas soundness (`Cure.Elab.Omega.NatProof`, `Std.Proof.LinearArithmetic.Semantics`)**:
  - Extended `by omega` to `Std.Proof.Math` natural-number inequalities (`IsLessThanOrEqual`, `IsLessThan`), handling zero, reflexivity, concrete `Nat` comparisons, successor peeling, transitivity, and addition monotonicity.
  - Proved general Farkas unsatisfiability and classical refutation-to-proof soundness theorems (`farkas_contradiction_is_empty`, `farkas_fold_unsat`, `not_le_int_implies_gt`, `not_lt_int_implies_ge`, `farkas_refute_to_le`, `farkas_refute_to_lt`, `is_less_than_to_le_pred`, `le_int_antisymmetric`, `farkas_refute_to_eq`), all `@total true` and kernel-checked.
- **Targeted subterm rewriting (`conv lhs` / `conv rhs`)**:
  - Added contextual `conv lhs => rewrite [backwards] using e [all]` and `conv rhs => rewrite [backwards] using e [all]` in `Cure.Compiler.Parser`, `Cure.Elab.Rewrite` (`conv_directed_plan`), `Cure.Elab.ProofGoal`, and `Cure.Elab.Tactic.Step`, failing closed on non-equality goals.
- **Well-founded recursion & `termination_by` / `decreasing_by` (`Std.Proof.WellFounded`, `Cure.Elab.WellFounded`)**:
  - Added `lib/std/proof_well_founded.cure` (`Std.Proof.WellFounded`) with strictly-positive `Acc(a, rel, x)`, `@reducible nat_lt` and `measure_lt`, and `@total true` `nat_lt_wf`, `measure_wf`, `wf_rec`, `nat_wf_rec`, and `measure_wf_rec` — certified total by Cure's existing size-change and guarded-lambda checker with zero TCB changes.
  - Added contextual post-body `termination_by <measure>` and optional `decreasing_by <proof>` (defaulting to `by omega`) surface sugar desugaring directly to `nat_wf_rec` / `measure_wf_rec`.
- **Proof ergonomics (`induction ... generalizing`, `obtain`, `@ext` / `by ext`)**:
  - Added `induction x generalizing [y, z]` (and single-variable `induction x generalizing y`) lowered via private universally-quantified helper declarations (`Cure.Elab.Induction`).
  - Added `obtain <pattern> = <expr>` proof-block destructuring via exhaustiveness-checked Core `case` elimination (`Cure.Elab.ProofGoal`).
  - Added `@ext` decorator and `by ext` extensionality / nested constructor-congruence tactic (`Cure.Elab.Ext`, `Std.Tactic.ext/1`) supporting cross-module `@ext` lemmas without changing `ModuleInterface` schema v9.
- **Tabled interface/typeclass resolution (`Cure.Elab.Resolve`, `Cure.Elab.Coherence`)**:
  - Added cycle-safe tabled dictionary resolution (`resolve_dict_tabled/6`) sharing diamond subgoal dictionaries in O(1) and failing closed on cyclic dependencies (`{:cyclic_instance, iface, head}`).
  - Added diamond coherence detection (`diamond_conflicts/2`, `merge_checked/2`) and functional-dependency `outParam` lookup (`out_param_lookup/3`).

#### Verified Concurrency, Proof-Carrying BEAM Releases & MCP Proof Synthesis

- **Core-checked CRDT semilattice laws (`Std.CRDT.Proof`)**:
  - Added `lib/std/crdt_proof.cure` (84th canonical stdlib module) proving `@total true` idempotence, commutativity, and associativity of `nat_max`, `gcounter2_merge`, and `bool_or` directly in Core.
- **Unified verified concurrency showcase (`examples/verified_tx_coordinator.cure`)**:
  - Combines a compile-time-verified 2-phase commit `fsm TxCoordinator`, a QTT `:linear CommitLease` resource handle, and `@total true` Core-checked `Std.CRDT.Proof` replica convergence theorems in a single BEAM-executable module, with positive runtime and negative QTT leak/duplication tests.
- **Proof-carrying BEAM release receipts (`Cure.Project.Proof`, `Cure.Project.Proof.Verifier`, `mix cure.release --with-proof`, `mix cure.verify --strict`)**:
  - Added `Cure.Project.Proof.build_release_receipt/3` binding a release's name, version, and every emitted `.beam` under `lib/*/ebin/*.beam` to SHA-256 digests and a canonical `receipt_sha256`.
  - Wired `--with-proof` in `mix cure.release` (`emit_proof_receipt: true` in `Cure.Release.build/2`) to emit `releases/<vsn>/<name>.cureproof` alongside `start.boot`, `sys.config`, and `vm.args`.
  - Hardened `mix cure.verify --strict` to re-hash every `.beam` on disk (failing closed on tampering, missing beams, or injected beams) and refuse permissive legacy SMT/totality stubs.
- **LLM-native verified proof synthesis over MCP (`Cure.MCP.Server`)**:
  - Added `get_proof_state` MCP tool backed by `Cure.Elab.SourceContext` + `Cure.Elab.ProofState` returning structured open goals, targets, and local hypotheses (whole-buffer or cursor-scoped), even on refused proof attempts.
  - Added `try_tactic` MCP tool substituting candidate tactics at named holes (or first `?hole`), kernel-checking in an isolated process subscribed to `:simp_trace`, and returning closure status, remaining goals, diagnostics, and captured `simp?` rule traces.

#### Mechanised Agda Metatheory (238 → 252 Modules, Zero New Postulates)

- **M3 closure-valued semantic store & native typing replay** (`proof/Core/ClosureContext.agda`, `proof/Core/ClosureContextTyping.agda`, `proof/Proof/ClosureContextExamples.agda`): generalized `Core.FlatContext` to full `Core.ClosureEval.Value` with defined-local preservation and per-slot native typing replay.
- **M4b fuel-indexed value-only evaluator** (`proof/Core/FuelValueEval.agda`): separated value-only evaluation from its soundness proof (`eval-val-sound`) and discharged `eval-val-var-not-unbound` / `eval-val-var-safe` for all in-bounds variables.
- **M5b typed `η` stability** (`proof/Proof/TypedEtaStability.agda`): proved renaming and substitution stability (`≈η-rename`, `≈η-subst`, `eta-step-rename`, `eta-step-subst`) for `Core.TypedEta._≈η_`.
- **M6 / G1 bounded release-admission theorem & driver** (`proof/Core/ReleaseAdmission.agda`, `proof/Proof/ReleaseAdmissionExamples.agda`): composed `CheckedAdmission`, `ClosureContextTyping`, `FuelValueEval`, and `FailureImpossibility` into a fail-closed `admit-release` driver emitting a `ReleaseReceipt`.
- **G2 universal Elixir-producer correspondence** (`proof/Core/ProducerCorrespondence.agda`, `proof/Core/G2Admission.agda`, `proof/Proof/G2CorrespondenceExamples.agda`): formalised the pure functional semantics of `Cure.Core.ProofSnapshot.capture/1` over arbitrary finite `ElixirEnv` registries, discharging lookup/constructor-order preservation and `AdapterChecks.Validated` with Elixir conformance tests (`test/cure/core/g2_producer_correspondence_test.exs`).
- **G3 typed erasure simulation & BEAM lowering refinement** (`proof/Core/TypedErasure.agda`, `proof/Core/BeamLowering.agda`, `proof/Core/G3Refinement.agda`, `proof/Proof/G3RefinementExamples.agda`): proved grade-filtered forward simulation (`erase-simulates`) and universal Erlang Abstract-Form lowering refinement (`lower-refines`, `core-to-erl-refines`), cross-checked live on the BEAM (`test/cure/elab/g3_beam_lowering_refinement_test.exs`).

#### Editors, Interfaces & Documentation

- **Neovim live proof-goal view (`neovim-cure/lua/cure/goals.lua`)**: added `:CureGoals [toggle|open|close|refresh]` and `<leader>cg` querying LSP `cure/proofState` with offset-encoding, URI/version, and cancellation support.
- **Interface-only macro grammar publication**: persisted harvested `syntax` and `tactic` macro rules in `ModuleInterface.extension_payloads[:macro_rules]` (authenticated by `interface_hash`, preserving schema version 9) and seeded `Expansion.parse_units/2` from compiled `.cureinterface` files so downstream consumers compile without provider `.cure` sources on disk.
- Added `docs/PLAN_0.37.0.md` and recorded 82-module cold/warm elaboration baselines in `docs/COMPILER_PERFORMANCE_BASELINES.md`.

### Changed

- **DAG wave parallelism & warm-path speedups (`Cure.Compiler.ModulePipeline`, `Interface`, `Cache`, `Stdlib.Paths`, `Lexer`)**:
  - Partitioned topologically ordered SCC components into dependency waves (`component_waves/2`) and checked independent stale waves concurrently via ordered `Task.async_stream`, preserving `MacroExpand.execution_policy()`, deterministic diagnostics/timings, and lossless `BodyElaborationTrace` folding.
  - Eliminated 82× redundant `merge_canonical_environments` and SHA-256 re-validations in `Interface.load_roots/1` via `environment_validated/1` and `verify_all_in_universe/2`, and added a bounded `:persistent_term` verified-root cache (cutting stdlib `load_roots/1` from `11,224 ms` to `665.6 ms` cold / `41.3 ms` warm) with `without_root_cache/1` session-cache support for coverage runs.
  - Threaded `published_hashes` incrementally in `check_modules/8`, skipped unchanged cache rewrites in `Cache.store/3`, cached `:code.priv_dir(:cure)` and `Stdlib.Paths.all_source_dirs/0`, added ETS caches `:cure_fixity_harvest_cache` and `:cure_public_reexport_cache` in `Cure.Application`, and added an ASCII fast path to `Cure.Compiler.Lexer` token span attachment.
- **Monolith decomposition**:
  - Extracted `Cure.Elab.Record` (`lib/cure/elab/record.ex`) and `Cure.Elab.Binop` (`lib/cure/elab/binop.ex`) from `lib/cure/elab/elaborator.ex` (-326 LOC).
  - Extracted `Cure.Compiler.Parser.Fixity` (`lib/cure/compiler/parser/fixity.ex`) and `Cure.Compiler.Parser.Literals` (`lib/cure/compiler/parser/literals.ex`) from `lib/cure/compiler/parser.ex` (-363 LOC).
- **Documentation consolidation & sync**:
  - Consolidated the Lean 4 parity roadmap/status documents into `docs/LEAN4_PARITY.md`.
  - Updated `docs/SOUNDNESS.md` and `docs/KERNEL.md` for unbounded Phase 5 universe polymorphism (`Cure.Core.UniverseLevel` / `Sort`) and current TCB layout, and clarified `Cure.SMT.Process`'s guard-lint-only role in `README.md`.

### Fixed

- **Interface verification heap-copy storm & parallel load contention**: replaced per-interface `Task.async_stream` in `Interface.verify_all/2` and `load_roots/1` with sequential verification sharing the ~63 MB merged `base_env` in place (avoiding ~5.3 GB of cross-process heap copies per call), sliced `check_wave_parallel/8` results to the active component, and created the cache directory once in `Cache.store/3` before parallel writes.
- **Totality closure & isolated module lifting**: respected `sealed_totality_boundary?/2` (with resolved keys) in `Cure.Elab.TotalityClosure`, and filtered inherited enclosing declarations in `LiftModule.inherit_scope/2` under `inherit_imports: false` to the transitive closure referenced by the lifted module.
- **Rewrite delta exposure & printer/formatter precedence**: fixed delta-unfolded rewrite occurrence exposure (`Cure.Elab.Rewrite`) and operator precedence formatting/printing (`Cure.Compiler.Printer`, `Cure.Compiler.AlgebraFormatter`).

### Removed

- Removed dead legacy `Cure.Types.Holes` (`lib/cure/types/holes.ex`), `Cure.Types.Synth` (`lib/cure/types/synth.ex`), and `test/cure/types/synth_test.exs` (superseded by `Cure.Elab.ProofState` and `Cure.Elab.SourceContext`).

## [0.36.0] -- Universe Polymorphism, Interactive Tactics & Mechanised Verification -- 2026-11-26

### Added

#### Universe Polymorphism

- **Canonical universe level algebra (`Cure.Core.UniverseLevel`, `Cure.Core.LevelValue`, `Cure.Core.Sort`, `Cure.Core.UniverseCodec`)**:
  - Implemented Agda-style maximum-plus normal form (`%UniverseLevel{constant, atoms}`) with deduplicated, canonically ordered `{atom_term, offset}` entries and constant subsumption.
  - Added canonical constructors and operations (`zero`, `closed`, `atom`, `succ`, `max`, `equal?/3`, `leq?/3`), binder-aware `shift/3`, `subst/3`, and `free_vars/1`, and strict `validate/2` rejecting negative constants/offsets or non-canonical atom lists.
  - Audited and upgraded all Core walkers (`Closure.collect`, `Interface.mentioned_globals`, `Conformance.walk`, `MetadataLint.walk`, `Metadata.strip_diagnostics`, `Cycle`, `Expansion.collect_variables`) to be level-aware and fail-closed.
- **Surface universe syntax & inference (`Cure.Elab.UniverseSurface`, `Cure.Elab.UniverseTraversal`)**:
  - Added first-class surface syntax for `UniverseLevel`, `universe_zero`, `universe_succ`, `universe_max`, `Type(l)`, `TypeN`, `TypeLimit`, and `TypeLimitN` (previously misparsed as ordinary type variables).
  - Implemented least-upper-bound (LUB) inductive family sort inference, level unification, and use-site level inference so polymorphic definitions can be called without manual level annotations in common cases.
- **Universe-polymorphic standard library (82 modules: 71 in `lib/std/` + 11 in `lib/std_deps/`)**:
  - Migrated `Std.Equivalent`, `Std.List`, `Std.Option`, and `Std.Sigma` to single universe-polymorphic definitions across the entire bundled standard library.
- **Grade-0 erasure & backend invariance**:
  - Enforced grade-0 erasure for universe-level parameters: runtime-relevant level uses are rejected at elaboration/erasure time, and emitted BEAM bytecode is verified byte-identical to the monomorphic baseline.
- **Antigen universe-polymorphism hardening (`lib/antigen/generators/universes.ex`, `lib/antigen/shrink.ex`, `lib/antigen/corpus/{migration,legacy_import}.ex`)**:
  - Added polymorphic and adversarial universe generators, canonical maximum-plus shrinking, and §19.6 weak-kernel sensitivity antibodies.

#### Interactive Proofs, Tactics & Checked Solvers

- **Goal-state introspection across CLI, REPL, LSP, and VS Code (`Cure.Elab.ProofState`, `Cure.Elab.SourceContext`, `Cure.Elab.ProofDisplay`)**:
  - `E110` proof-failure diagnostics now render the remaining goal target and authored local hypotheses.
  - Added REPL `:goals` meta-command (retaining the last submission's proof states even when a definition is refused, without installing the failed definition).
  - Added LSP `cure/proofState` custom request honoring negotiated UTF-8/16/32 cursor positions and document versions (`-32801` on stale/closed buffers), plus LSP hole-goal inlay hints.
  - Added a native VS Code `cure.goals` tree view and `cure.showGoals` command with request coalescing, cancellation, and real Extension Host CI verification (`.github/workflows/extension.yml`, `vscode-cure/src/test/hostSuite.ts`).
- **Checked tactic engine & canonical-frame induction (`Cure.Elab.Tactic`, `Tactic.{Step,Result,Script,Apply,Computed}`, `Cure.Elab.Induction.Frame`)**:
  - Unified justification commands on `ProofGoal.new/5` and `inspect_goal/1` with original-goal identity and checked evidence retention across sequence, choice, focus, all-goals, and bounded repeat combinators.
  - Added application sessions (`apply`) retaining immutable pending parents with telescope-ordered independent premises, staged dependent premises, and visible typed witness obligations for unresolved implicits.
  - Added canonical-frame induction executing checked goal commands per branch with hygienic field and induction-hypothesis (`IH`) names.
- **Extensible tactic macros (`Std.Tactic`, `Cure.Elab.Tactic.Computed`)**:
  - Added declarative template tactic rules (`tactic ... becomes ...`) inside macro containers so libraries can define reusable, contextual proof commands.
  - Added typed goal-inspecting computed tactics taking captured `Syntax` arguments and a typed `Std.Tactic.Goal` (with `Hypothesis` records and structural target syntax), returning requests from a closed 256-operation vocabulary with fresh invocation handles, explicit `fresh(...)` hygiene markers, and strict kernel re-checking against the original goal.
- **Checked solver suite (`Cure.Elab.Solver`, `Cure.Elab.Omega`, `Omega.{Linear,Certificate,Proof}`, `Std.Proof.LinearArithmetic.Reflection`)**:
  - `by search`: local evidence, checked projections, and tagged lemmas (preserving ambiguity errors).
  - `by assumption`: matching local propositional evidence only.
  - `by positivity`: curated natural-number `IsPositive` fragment (successors, addition, multiplication, sign hypotheses).
  - `by decide` and `by decide using expr`: certified Core normalization of `Decision(P)` extracting actual `Yes` evidence checked at the original goal.
  - `by omega`: bounded checked reconstruction of non-strict `Std.Proof.IntOrder` goals (local evidence, reflexivity, transitivity, add-same, add-both, literal-natural scaling; bounds: 128 local slots, depth 12, 512 steps, scalars ≤ 1024).
- **Ambient simplification & deterministic rewrite-all (`Cure.Elab.SimpSet`)**:
  - Added explicit `@simp` and `@lemma(:simp)` admission with strict Core-size termination validation (`E112` on non-decreasing or binder-containing endpoints), certified recursive computation (`beta`, `iota`, `zeta`, certified `delta`), and opt-in `rewrite using h all` (and backwards form) visiting occurrences deterministically left-to-right via composed checked equality transports.
- **Automatic proof-admission totality (`Cure.Elab.ProofAdmission`)**:
  - Hole-free declarations executing proof syntax or implicit search now require totality certification after body checking (`E013` `proof_totality_unproven`, not waivable by `@total false`), preventing nonterminating recursive evidence from entering logical proofs while keeping partial runtime functions legal.
- **Lean 4 parity corpus & documentation**:
  - Added the pinned source corpus in `test/lean4_parity/` (`mix test test/lean4_parity_test.exs`) and documentation in `docs/PATH_TO_LEAN4.md`, `docs/PATH_TO_LEAN4_PLAN.md`, `docs/LEAN4_PARITY_STATUS.md`, `docs/LEAN4_MIGRATION_PLAN.md`, `docs/LEAN4_READINESS_AUDIT.md`, `docs/LEAN4_PHASE5_U0_INVENTORY.md`, `docs/CONFLUENCE.md`, and `docs/README.md`.

#### Mechanised Soundness & Executable Certificate Replay (`proof/`, `lib/cure/core/proof_*.ex`)

- **Expanded Agda formalisation (18 → 238 modules) & CI verification**:
  - Added CI job `ci(proof)` machine-checking the Agda soundness development and guarding its exact axiom surface.
  - Proved the diamond property and confluence of `_⇝_` via value-free strict parallel reduction `⇉` (`⇉-substS`, `substTopT-⇉*`, branch-reducing `ι`, `ξ-case-brs`) and derived the zero-postulate classical normal-form dichotomy `soundness-nf : Reached ⊎ DivergesNF` (`Proof.SoundnessConfluence`).
  - Mechanised erasure (`erase-idem`, zero postulates) and added regression suites for `docs/SOUNDNESS.md` §8 (hole firewall on both paths, SCC verifier forged-partition rejection, erasure-commutation congruence and negative `δ` commutation result).
  - Built the native dependent-typing soundness development (`Core.DependentTyping`, `Proof.DependentSoundness`, `Proof.DependentSoundnessModel`): general dependent transport, conversion inversion, recursive native subject reduction with checked literal layouts, local reduction witnesses, and constructive fuel/trace/tree soundness.
- **Executable wire-format & certificate replay (`Cure.Core.ProofWire`, `ProofSnapshot`, `ProofSnapshotWire`, `ProofRecipe`, `ProofContext`)**:
  - Implemented canonical executable snapshots, checked character codecs, and Elixir-produced recipe certificate artifacts replayed in Agda for family/constructor declarations, non-reflexive conversions, and dependent case elimination.
  - Completed M1 normalization-guided caller and packet replay (scoped closure quotation, bounded exact-arity constructor-case execution, recursive data-spine & residual-case readback, prefix-kind coherence), closing the M1 acceptance gate on a genuinely dependent converted argument.
  - Discharged representation and adapter obligations by construction and checked preconditions: host-shaped table resolution, failure impossibility for three evaluator raise sites, narrowed `δ`-unfolding policy, and typed `η` extending conversion without disturbing head separation.

#### Examples, Editors & Tooling

- **Linear resource pool example (`examples/cure_pool/`)**: Cure + Elixir/OTP pool where the compiler statically rejects checkout from an empty pool, double-return, and dropped leases (including negative compile-fail fixtures and OTP crash-reclaim tests).
- `neovim-cure` highlights with tree-sitter on Neovim 0.11+, using
  `tree-sitter-cure/` and the same highlight queries as `zed-cure`. It
  compiles the parser from the repository on first use and falls back to
  `syntax/cure.vim` without a C compiler; `:CureTSBuild` builds it by hand.
  Also registers the `.cure` icon with `nvim-web-devicons`.
- `vscode-cure` adds the extension icon and `.cure` file icon, and auto-indents
  after a trailing `=` or `->` with a two-space default.
- `mix cure.editors.sync` generates the keyword lists every editor grammar
  shares from the compiler: keywords and contextual keywords from
  `Cure.Compiler.Lexer` (new `Lexer.keywords/0`), declaration heads from the
  stdlib macros that take a module name. It writes
  `tree-sitter-cure/keywords.js` (used by `grammar.js` and vscode-cure's
  grammar builder), the keyword blocks of `neovim-cure/syntax/cure.vim` and
  `highlightjs-cure/src/languages/cure.js`, and `highlightjs-cure/dist/`.
  `--check`, run by `mix test`, also fails when `tree-sitter-cure/src`, the
  VS Code grammar or the query copies in `zed-cure`/`neovim-cure` are stale,
  or when an editor lacks a rule for a contextual keyword or macro word.
- `behavior` (`Std.Actor`'s `macro behavior <name: ModuleName>`) is
  highlighted as a declaration head, like `actor`.
- `cure-lsp` hover (`Cure.LSP.Docs`) shows a declaration's `##` documentation
  under its signature, as ElixirLS shows `@doc`: functions, modules, types,
  records, interfaces and constructors. Hover follows `use` (including `as`
  aliases) and qualified names (`Std.List.map`) into the standard library,
  other open documents, the document's directory, and the nearest `Cure.toml`'s
  source paths. Signatures now carry parameter types, the return type and effects.
- The web playground (`site/`) now highlights Cure code with the
  `tree-sitter-cure` grammar.

### Changed

- **Unbounded universe hierarchy**: removed `Universe.ceiling/0` (the fixed
  three-level `Type 0 : Type 1 : Type 2` ceiling). Trusted sorting and
  cumulativity now operate over unbounded canonical `UniverseLevel` expressions
  (`Cure.Core.HistoricalFinite3` preserves the historical 3-level model only for
  legacy comparison).
- **Honest classical soundness boundary in Agda**: retired the false postulate
  `never-reached→no-value` and the classical `soundness` theorem built on it
  (which failed for binder-reducing `_⇝_` on `tm-lam g d Ω`), replacing it with
  `soundness-nf` over normal forms; frozen legacy contradictory interfaces in
  `Proof.InterfaceAudit`.
- `cure help` is now generated from a single command registry
  (`Cure.CLI.Commands`) instead of a list hard-coded in three places (the
  `@moduledoc`, the unknown-command suggestion list, and the `help/0` text).
  Adding or renaming a subcommand now touches one list; the registry names are
  cross-checked against the dispatch `case`.
- Single-buffer parsing (`Cure.Compiler.BufferParse`) reuses canonical
  manifest/expansion grammar discovery so unsaved editor buffers resolve saved
  source-backed macro and tactic providers cleanly.
- Stdlib loading falls back to source when a published stdlib artifact was
  compiled by a different toolchain version.
- Refreshed locked dependency versions (`mix.lock`) and suppressed Elixir 1.18
  CI builds where formatter output diverged.

### Fixed

- **Universe polymorphism & elaborator fixes**:
  - Aligned `Sigma` tuple-pattern arity and remaining Antigen `Equivalent` arities after U5 migration.
  - Fixed stdlib elaboration under polymorphic universes via computed-index carrier propagation, multi-fixed-index motive retries, conversion fuel propagation, transport and alias repairs, bounded computed-with retries, and denominator-only coverage refresh.
  - Fixed Core printer (`Cure.Core.Printer`) and `Cure.Elab.ProofDisplay` formatting for universe-polymorphic terms and levels.
- **Proof language & tactic macro fixes**:
  - Added a parser `proof_context` flag so contextual proof commands (`apply`, `exact`) remain ordinary identifiers outside `because`/`induction` blocks, fixing regressions in `Std.Regex` (`rewrite exact in body` and pattern-bound `exact`).
  - Made `proof chain` usable directly as a function body and fixed inline proof commands.
  - Resolved 2026-11-22 tactic macro audit findings: silent printer deletion/crashes, nested expression keyword capture, unsafe literal lookahead, nested alias expansion, source-provider grammar shadowing, open-goal handling, unreachable statements after closure, trace duplication, and malformed command acceptance.
  - Repaired integer commutativity/associativity totality in `Std.Proof.IntOrder` via four private structural `Nat` helpers without changing public theorem types or trusted termination rules.
- **Diagnostics, CLI & Kernel**:
  - Unresolved modules now report `E091` instead of `E101`.
  - A hole that survives to the canonical emission boundary now renders as the
    user-facing `E014 UNFILLED HOLE` (source span, caret, hint) instead of
    `E101 CODE GENERATION FAILED` with the note "This is an internal compiler
    failure; report it with the diagnostic fingerprint". `cure compile hole.cure`
    now prints `-- UNFILLED HOLE [E014]`.
  - `cure watch --action` is validated against `compile | check | test` at the CLI
    boundary; an unknown value is an `E099` usage error instead of a
    `String.to_atom/1` of untrusted input handed to `Cure.Watch`.
  - `Term.from_external/1` decodes an `atom_lit` through the same bounded-interning
    path (`sym_atom/1`, existing atoms only) as every other symbol, closing the one
    atom-minting path that could exhaust the atom table from untrusted JSON (K12 §D).
  - `cure migrate`'s error path uses `exit({:shutdown, 1})` rather than the lone
    `System.halt(1)` in the CLI, so output flushes and shutdown hooks run.
  - `cmd_keys_generate`'s unreachable `exit({:shutdown, 1})` (after a `raise`) was
    removed; the `rescue` already owns the single exit.
- **Formatter, LSP & Lexer**:
  - `cure fmt` now indents every line of a multi-line node in the algebra formatter.
  - `cure-lsp` frames stdio `Content-Length` headers in bytes rather than Unicode characters, fixing protocol desync on multi-byte UTF-8 files.
  - `cure-lsp` keeps a predicate's trailing `?` in hover names and resolves hover names in the module they belong to.
  - `cure-lsp` marked keywords inside comments and strings as semantic tokens
    (a regex over each line), so editors coloured `type` or `when` in doc
    comments over their own grammar. Semantic tokens now come from the lexer's
    tokens, with columns in the negotiated position encoding. Contextual words
    (`proof`, `case`, `app`, `have`, ...) are keywords only in the position
    that makes them one, so `fn proof(...)` or `let case = 1` keep the
    editor's own colours.
  - `cure-lsp` put every inlay hint and code lens on the first line: symbols
    read a `:line` key the parser no longer sets. They now take the line from
    the source span. Sum-type variants were listed as functions, which gave
    constructor calls raw-AST parameter hints; they are constructors now. The
    `# fn name(...)` inlay hint, which repeated the line it sat on, is gone, and
    so is the `Type | Effects` code lens, whose `cure.type.*` command no client
    implements.
  - A `##` doc comment that followed another comment-only line got that line's
    position, so the parser could not see a blank line between two doc blocks:
    the doc of a module's first definition was merged into the module doc.
    Doc comments now start on their own line.
  - A `##` block right after `mod Name` always became the module doc, even
    when it sat on the first definition, so in
    `mod M` / `## Adds.` / `fn add(...)` the doc went to `M` instead of
    `add`. A block that touches the first definition now documents it; a
    module doc is separated from what follows by a blank line, as
    `docs/DOC.md` now says. A block above a `use` line or a plain `#`
    comment still documents the module. The stdlib modules written the other way
    (`Std.Atom`, `Std.Float`, `Std.Int`, `Std.ExitReason`, `Std.Syntax`,
    `Std.Syntax.Raw`, `Std.Proof.LinearArithmetic`, `Std.Regex`,
    `Std.Regex.Core`, `Std.Regex.Runtime`) gain that blank line.
    `Std.Comparable`, `Std.Equatable` and `Std.Tuple` had only a note on
    their `use` line where the module doc goes; they now have module docs.
- **Editors & Documentation**:
  - Documentation and version drift (audit §4.6): the CHANGELOG gained its
    `[0.35.0]` section; `RELEASE.md` was updated and the 0.34 launch
    checklist marked closed; the README "Status" and release history were
    refreshed; `examples/cure_exchange/cure/README.md`'s "Known limitations" was
    corrected (limitation 2 is fixed, 1/3/4 remain) along with the same claims in
    `docs/FSM_GUIDE.md`, `examples/cure_exchange/cure/lib/{escrow_fsm_dsl_reference,otp_demo}.cure`,
    and `examples/cure_pool/{README.md,docs/POOL.md}`; the `docs/SUPERVISION.md`
    actor example is now indentation-structured; `docs/GETTING_STARTED.md`,
    `docs/GLOSSARY.md`, and `docs/BIND_PIPE.md` were added to the HexDocs
    `extras`; and a `docs/README.md` index was added.
  - `neovim-cure` could not be installed: its README pointed lazy.nvim and
    packer at `cure-lang/neovim-cure`, a repository that does not exist. It now
    installs `cure-lang/cure-lang` and adds `neovim-cure/` to the runtimepath;
    `setup()` registers the filetype itself, since lazy.nvim does not source
    `ftdetect/` in a subdirectory.
  - `neovim-cure` started two LSP clients per buffer when nvim-lspconfig was
    installed (one through lspconfig, one through `vim.lsp.start`), and one
    client per directory. It now starts a single client per project root.
  - `vscode-cure` only found `cure-lsp` at the root of the workspace, so the
    LSP did not start in any project other than the Cure repository, and its
    check for `cure` on `PATH` always answered yes. It now looks on `PATH`,
    then in each workspace folder, expands `~` and `${workspaceFolder}` in
    `cure.lsp.path` / `cure.mcp.path`, and says which setting to change when
    it finds nothing. The REPL command uses the same lookup, and
    `cure.trace.server` now takes effect.
  - `vscode-cure`'s TextMate grammar is generated from `tree-sitter-cure`'s
    keyword list (`scripts/build-grammar.js`) and follows the tree-sitter
    grammar's tokens: `##`/`###` doc comments instead of a `#| |#` block
    comment Cure does not have, chars, regexes, holes, decorators, FSM
    transitions, contextual keywords and macro vocabulary.
  - Every editor grammar (tree-sitter, TextMate, Vim, highlight.js) matched
    regexes as `~r/.../`, which Cure does not have, so a real `/.../flags`
    literal was never highlighted, and one holding `#` or `"` turned the rest
    of the line into a comment or a string. They now match `/.../` where the
    lexer does: where an expression can begin, so `a / b / c` still divides.
    `language-configuration.json` no longer declares `#| |#` either.
  - `neovim-cure/syntax/cure.vim` (the fallback without tree-sitter) declared a
    `#| |#` block comment and keywords Cure does not have (`state`, `event`,
    `erased`, ...); it now follows the tree-sitter grammar's tokens.
  - No editor grammar knew `directly` in `computed directly by` (used by
    `Std.Supervisor`'s `child` rule); all of them highlight it now.
  - `highlightjs-cure` missed twenty keywords (`interface`, `deriving`,
    `quote`, `band`, ...), treated `assert_type`/`rewrite`/`with` as keywords,
    and its `dist/` bundle was a hand-kept copy of the source. Its keyword
    lists are now generated and `dist/cure.min.js` is built from the source.
  - Repository links in `zed-cure`, `vscode-cure`, `highlightjs-cure` and
    `tree-sitter-cure` pointed at `cure-lang/cure` or `am-kantox/cure`, which
    do not exist; they now point at `cure-lang/cure-lang`.

## [0.35.0] -- Mechanised Soundness, Tree-Sitter & Kernel Hardening -- 2026-10-11

### Added

- **A machine-checked soundness proof** (`proof/`): an 18-module Agda
  development that formalises the Core calculus (three-level universe
  hierarchy, QTT usage grades, graded `let`, indexed families, totality-gated
  δ-unfolding, inert effect formers) and proves **Progress**, **Preservation**
  (every case incl. β/ζ/ι/δ, with zero postulates), **canonical forms / head
  inversion**, **simultaneous substitution**, the **fuel-indexed** and
  **coinductive** soundness theorems, the **classical three-way soundness**
  theorem, and — new in this cycle — **confluence** of `_⇝_` via parallel
  reduction (`⇉-substS`, `⇉-diamond`). It is machine-checked in CI by a
  dedicated path-filtered workflow (`proof.yml`) that fails on any warning and
  guards the axiom surface. The development is honest about its remaining
  postulates (`funext`, two named classical inputs) and records a *falsified*
  lemma (`never-reached→no-value`) with a counterexample.
- **`docs/SOUNDNESS.md`**: an exhaustive written soundness argument mapping each
  lemma to the executable Antigen assay that tests it, covering the trusted
  computing base and the three load-bearing side conditions (strict positivity,
  totality-gated δ-reduction, coverage/branch unification).
- **`tree-sitter-cure/`**: a lexical tree-sitter grammar for Cure. It mirrors
  `Cure.Compiler.Lexer`, treats line boundaries as tokens so the highlight
  queries can recognise macro vocabulary (`syntax family`, `accepts`,
  `expands with`, family fields) at the start of a line, and parses every
  `.cure` file in the repository without errors.
- **`zed-cure/`**: the Zed extension now bundles and builds directly from the
  in-tree `tree-sitter-cure/` grammar, with complete highlight, outline, bracket
  and indentation queries.
- **`examples/cure_pool/`**: a linear-resource pool whose three headline
  guarantees (no over-checkout, no double-return, no leak) are proved by the
  compiler and demonstrated by fixtures that must fail to compile.

### Changed

- **`@total true` is now enforced.** `Cure.Elab.Declarations` records explicit
  totality obligations on the environment, and the compiler rejects any function
  decorated `@total true` with `E013` unless the size-change termination checker
  certifies structural descent. `@total false` is the explicit opt-out.
- **Standard-library unwrapping is normalised.** `Std.Option` and `Std.Result`
  now provide consistent `unwrap` and `unwrap_or` signatures with matching
  semantics, pinned by `test/cure/stdlib/consistency_test.exs`.

### Fixed

- **The hole firewall blocks code generation.** Unfilled holes (`?goal`)
  previously could bypass codegen checks under some compilation paths.
  `Emit.reject_holes/2` now guards every code-generation entry point, so an
  artifact containing an unfilled hole halts emission with `E014`
  (`{:codegen_error, {:unfilled_hole, details}}`). Pinned by
  `test/cure/elab/hole_firewall_test.exs`.
- A macro container missing an explicit module declaration previously crashed
  with an uninformative `POSIX error: module_identity_missing`. It is now
  surfaced as the ordinary `E123 MODULE IDENTITY MISSING` diagnostic.
- The test suite no longer contains false-green tests. The `:atomvm` tests
  (`atomvm_container_test.exs`, `atomvm_regex_container_test.exs`) guarded every
  assertion behind `File.exists?/1` on a hard-coded macOS AtomVM path and fell
  through to `assert true` when it was absent — so they passed while testing
  nothing (CI installs no AtomVM). `:atomvm` is now excluded by default in
  `test_helper.exs`, and when explicitly requested (`mix test --include atomvm`)
  a missing AtomVM fails loudly with the paths it needs instead of passing
  vacuously.
- The `:canonical_module_pipeline_red` test tag and the `_red` filenames were
  stale: the build-to-green pin had landed (commit `36b1dee2`), but the naming
  implied the tests were held out of the default suite — they were not, and a
  separate `scripts/check-canonical-module-pipeline` read as if they should be.
  The three files are renamed to
  `canonical_module_pipeline_{contract,full,boundary}_test.exs`, the modules drop
  the `Red` suffix, and the tag is `:canonical_module_pipeline` (grouping only).
- The `:examples` tests (the `examples/hello.cure` CLI smoke tests) were excluded
  by default and CI passed only `--include slow`, so they never ran. CI now runs
  `mix test --include slow --include examples`.
- A stale "genuinely red" comment on `type_directed_overload_test.exs` told the
  reader to "delete the `@tag :skip`" for a feature that had since landed (and
  there was no `@tag :skip`). The comment now records that the feature is landed
  and the module is green.
- A module that a `use` or qualified reference could not resolve was reported
  as `E101 INTERNAL COMPILER ERROR` (`unregistered_diagnostic`). It is now an
  ordinary `E091 Unknown module` diagnostic that names the importing module and
  how it reached the missing one, labels the module name in the source, offers a
  "did you mean" for a near-miss spelling, and otherwise explains that compiling
  a single file does not pick up its siblings. A dependency module outside its
  package's export surface gets the same treatment instead of crashing the
  presentation layer. Compiling `cure_pool`'s `lib/main.cure` on its own is the
  reproducer.
- A `use` was always attributed to line 1 of its file in the module manifest,
  because the harvester read a `:line` key that import nodes do not carry. It
  now uses the node's source position, as qualified references already did, so
  dependency diagnostics point at the `use` that wrote them.
- `zed-cure` could not be installed: its `extension.toml` pointed at
  `cure-lang/tree-sitter-cure`, a repository that does not exist, so Zed failed
  while fetching the grammar. It now builds the grammar from
  `tree-sitter-cure/` in this repository, and its highlight, outline and
  bracket queries are rewritten for it. `languages/cure/config.toml` used keys
  Zed does not recognise (`indent_pattern`, `outdent_pattern`,
  `autoclosing_pairs`) and a `#| |#` block comment Cure does not have; it now
  uses `increase_indent_pattern` / `decrease_indent_pattern`.

## [0.34.0] -- One Dependent Pipeline -- 2026-10-10

### Added

- `docs/GETTING_STARTED.md`: an end-to-end guide from an empty directory to a
  compiled, running, tested project -- toolchain build, stdlib resolution order,
  `Cure.toml` reference, the `check` / `compile` / `run` / `test` loop, the
  content-addressed artifact layout, formatting, docs, the REPL, dependencies,
  and a troubleshooting table keyed by diagnostic code.
- `examples/cure_calc/`: the worked example behind that guide. A pure Cure
  project (no `mix.exs`) holding a four-function calculator: a recursive `Expr`
  ADT, a total `Result`-returning evaluator, a renderer, an `@extern` float
  formatter, and eight `Std.Test` assertions.
- `Cure.Compiler.check_source/2`: type-check a source string with scoped
  `:source_roots` and no emission. `cure check` now routes through it.
- `Cure.Project.source_roots/1`: the project's own `.cure` source roots
  (`[project] source_paths`), for tooling that compiles or checks files living
  outside them.
- **Binder pipe `|x|>`** (`docs/BIND_PIPE.md`): a monadic pipe that threads the
  previous stage's *unwrapped* value into a named binder and short-circuits on
  the monad's failure arm, flattening the `Result`/`Option` staircase:

  ```cure
  find_account(id)
  |account|> subtract(account.balance, amount)
  |new_balance|> add(account.held, new_balance)
  ```

  It introduces no new lexeme (recognition is a parser-side, adjacency-required
  lookahead over the existing `:bar`/`:identifier`/`:pipe` tokens) and no new AST
  node: a chain parses to the exact `do`-block node a `let`-chain desugars to,
  and elaborates through the ordinary interface coherence — `a |x|> f(x)` lowers
  to `and_then(a, fn(x) -> f(x))`, and a pure final stage auto-lifts with `pure`.
  A lone `|` (list cons) is untouched.
- `Std.Monad` (`lib/std/monad.cure`): the `Monad(m)` interface (`pure` /
  `and_then`) that the binder pipe resolves its bind through, with built-in
  instances for `Result` and `Option`. The interface is genuinely higher-kinded
  (`m : Type -> Type`); a binary constructor such as `Result(T, E)` is admitted
  by applying the head to its payload only, the remaining parameters filled by a
  fresh universally-quantified variable on each instance method.

### Fixed

- `@total true` was a documented no-op: the decorator was parsed and attached to
  the function's meta, but nothing consumed it, so `cure check` accepted a
  non-terminating function marked `@total true` (`AUDIT-20261009.md` §4.3). It is
  now enforced. `Declarations` records the obligation on the environment and the
  program pipeline rejects the module (`E013`) unless the kernel certifies every
  `@total true` definition total. `@total false` is an explicit opt-out; a bare
  `@total` or a non-boolean argument is a malformed-annotation error rather than a
  silently-ignored one.
- Binder pipe `|x|>` (`docs/BIND_PIPE.md`) rejected a chain whose stage had no
  `Monad` instance in scope (the spec's `E122`, e.g. `1 |x|> x + 1`) by raising
  `Cure.Diagnostic.UnhandledError` at the compiler's presentation boundary: the
  elaborator returned `{:bind_pipe_no_monad, _}` with no registered diagnostic
  conversion, so `cure check`/`build`/`run` crashed instead of reporting the
  error. `E122` is now a registered code with its own diagnostic, and the
  binder-pipe diagnostics no longer borrow the `E120` slot (which belongs to
  `primitive_declaration`; a malformed binder pipe is an ordinary `E094` syntax
  error). `E121` (`:bind_pipe_monad_mismatch`) is registered alongside it.
- Binder pipe `|x|>` crashed with a `CaseClauseError` when a stage's final
  auto-lift failed (the spec's `E121` mismatch case, e.g. `ok(1) |x|> Some(x)`):
  `elaborate_let_block/6` matched only the lift's `{:ok, _}` and `:not_monadic`
  results, so an `{:error, _}` escaped as an unhandled case. The error now
  propagates as an ordinary clean rejection.
- `cure run` did not load the current project's own `lib/` before executing the
  file it was given, so any multi-module project died with `:undef` on its first
  cross-module call even though the file compiled. It now bootstraps the project
  the way `cure test` already did.
- `cure check` resolved no project modules: checking a file that imported a
  sibling reported the sibling's every function as `UNKNOWN VALUE [E091]`.
  Checking a `test/` module failed for the same reason, as did `cure test`
  itself, which never passed the project's source roots to the test compile.
- `cure new` scaffolds did not survive their own printed "next steps". The `lib`
  template's `lib/main.cure` had no `main/0` (so `cure run lib/main.cure` only
  reported its absence), its test declared `-> Atom` for an assertion returning
  `Unit` (so `cure test` failed to compile), and the generated `Cure.toml`
  declared no `edition` (so every command warned about it). The `fsm` template
  additionally declared the same module name as `lib/main.cure` -- a duplicate
  module identity -- and used a retired FSM event syntax.

- `Cure.Protocol.Verifier` hardcoded `E056` for protocol-violation
  diagnostics, colliding with the unrelated, fully-catalogued
  `E056 @extern Declaration Missing a Typed Head` compiler diagnostic
  in `Cure.Diagnostic.Registry`. The protocol DSL runs outside the
  `.cure` compiler pipeline and was never actually registered in the
  registry, so it now uses its own `PROTO001` code instead of
  borrowing from the `E`-catalog namespace.

### Changed -- one dependent compiler pipeline

- The classic checker and code generator have been removed. Parsing now feeds
  `Cure.Elab.Program`, dependent Core validation, quantitative erasure, and the
  BEAM emitter for every program.
- The kernel now validates cumulative universes, Pi and Sigma types, indexed
  inductive families, dependent case elimination, strict positivity,
  definitional equality by normalization, and size-change totality
  certificates, including mutual recursion.
- Every Core binder carries a `{0, 1, ω}` usage grade, with affine and linear
  surface modes. Erased values cannot escape into runtime computation.
- Primitive `Eq`/`refl`/`rewrite` tokens were retired. `Std.Equivalent`
  provides the kernel-recognised inductive identity type
  `Equivalent(a, x, y)` and its `reflexive` constructor.
- Refinement predicates no longer enter the trusted type theory. SMT/Z3 guard
  coverage and shadow analysis remain explicitly untrusted diagnostics.

### Added -- dependent language surface

- Indexed families use `indices` to separate uniform parameters from
  constructor-varying indices. Dependent results may mention arguments, and
  brace-implicit parameters are inferred and erased when grade `0`.
- Empty and single-constructor types, bare nullary constructor patterns,
  forced patterns, impossible arms, `with` abstraction, unions,
  `typealias`, and visible `primitive` declarations are supported.
- Structural pattern elaboration is shared by `match`, multi-clause heads, and
  pattern-valued `let`: literals, tuples, nested list/cons patterns, maps,
  records, ADT/Option/Result constructors, pins, repeated variables, and guards
  retain narrowed types and nested source spans.
- Anonymous functions support single-expression, indented, brace-delimited,
  and `end`-terminated multi-expression bodies with expected-type propagation.
- `Any` is a genuine top type in safe covariant positions. For example,
  `List(Int)` satisfies `List(Any)`; invariant and index-sensitive positions
  continue to reject unsafe widening.
- Integer literals default to `Int` but may be interpreted contextually through
  `ExpressibleByNaturalLiteral` / `ExpressibleByIntegerLiteral`. Total
  `LiteralResult` conversion lets finite domains reject invalid literals at
  compile time rather than wrap or trap.

### Changed -- interfaces, implementations, and modules

- `interface` / `implementation` replace `proto` / `impl`; generic functions
  state obligations with `requires`. `cure migrate` performs the keyword
  rewrite.
- `Std.Equatable` backs runtime `==`/`!=`; `Std.Comparable` replaces
  `Std.Ord` and backs ordering operators. `Std.Equivalent` is proof equality
  and is deliberately separate from both.
- Canonical module interfaces publish authored and generated declarations
  under stable owner-qualified identities. Lexical imports remain separate
  from qualified availability, repeated loading is idempotent, and transitive
  bare names do not leak.
- Module graphs determine declaration/loading order, including implementation
  providers and user `@prelude` modules, rather than relying on file order.
- User precedence groups and infix/prefix/postfix declarations propagate
  through `use` edges and ambient project preludes; conflicts and cycles are
  diagnosed before authoritative parsing.

### Added -- derivation and macros

- `@derive(Show, Equatable, Ord)` publishes structural record
  implementations; the `Ord` derive tag targets `Comparable`.
  `@derive(JSON)` publishes `to_json/1`. Generated declarations use the same
  canonical tables and provenance as authored functions.
- Staged `syntax ... becomes`, typed/repeated/hygienic holes, `quote` with
  splicing, `computed by`, and `Std.Syntax` reflection provide user-defined
  syntax. OTP actor/FSM/supervisor/application and reactive DSLs are authored
  through this macro surface.

### Changed -- standard library

- `Option`, `Some`, and `None` have the canonical home `Std.Option`; `Result`,
  `Ok`, and `Error` have the canonical home `Std.Result`. Import the module
  with `use` and write the bare type/constructors; no
  `Std.Result.Result` spelling is required.
- `String` is the transparent `List(Char)` alias. Primitive `Char`, `Atom`,
  `Binary`, `Int`, and `Float` have visible standard-library homes.
- Added or reshaped `Std.Optic`, length-indexed `Std.Vector`,
  `Std.NonEmpty`, `Std.Decision`, `Std.Sigma`, `Std.Tuple`, the typed
  `Std.Otp` algebra, proof/reflection modules, and the expanded `Std.Iter`.
- `Std.Regex` is indexed by its extraction result and compiles to a direct
  pattern machine with typed evidence decoding. The unindexed tree, recursive
  suffix matcher, and OTP regex shim are removed.
- `Std.Access`, `Std.Equal`, and `Std.Ord` are retired in favor of
  `Std.Optic`, `Std.Equivalent`, and `Std.Comparable`.
- `Std.Test` assertions and ordinary property runners return `Unit`.
  Shrinking runners return `Result(Unit, t)`, with a minimized
  counterexample in `Error`.

### Added -- diagnostics, migration, and build tooling

- Structured diagnostics now retain stable codes, authored/related ranges,
  canonical definition identities, and machine-safe fixes across terminal,
  JSON, and LSP consumers.
- Editions (`@edition` and `[project].edition`) pin grammar and keyword sets.
  `cure migrate` supports check/print/strict modes, atomic batches,
  fixpoint/reparse validation, import-order-independent rewrites, and refuses
  unsafe dirty-tree mutation.
- `cure audit trust <Module>` reports reachable `postulate`, bodyless
  `@extern`, and `believe_me` roots.
- Multi-file and incremental builds share dependency ordering, canonical
  module loading, user-prelude discovery, and sound cache invalidation.
- `mix cure.check.examples` compiles every root example and executes every
  recorded `main/0` expectation. The corpus currently reports 40 passing
  examples with no skips or failures.

### Added -- canonical `%[A, B]` tuple-type syntax

Tuple types use the same `%[...]` sigil as tuple values. `%[A, B]`, `%[A]`,
and `%[]` enter the dependent tuple pipeline directly; positions may also carry
dependent binders such as `%[x: A, B(x)]`. Legacy `(A, B)` remains accepted and
compiles to the same Core and BEAM representation, while parser tooling emits
the explainable `E086 / E-TYPE-TUPLE-PAREN` deprecation. Grouped `(A)` and
function domains `(A, B) -> C` are unchanged.

### Added -- `Std.Iter` becomes a peer of `Std.List`

The lazy half of the collections story is fleshed out. `Std.Iter`
previously shipped only `empty`, `from_list`, `range`, `fold`, `take`,
and `to_list` (v0.19.0). It is now a complete lazy-iterator API,
designed so a chain like

```cure
use Std.List

fn pipeline() -> List(Int) =
  map([1, 2, 3, 4, 5], fn(x) -> x * x)
```

reads left to right and only materialises at the terminal consumer.

- **`lazy/1`** -- documented entry point for the lazy-pipeline idiom.
  Identical to `from_list/1`; the alternate name signals at the call
  site that the rest of the chain should be read as lazy.
- **Producers** -- `iterate(x0, f)`, `unfold(seed, f)`, `repeat(x)`,
  `cycle(list)`. The first three are infinite and must be paired
  with a slicer. `cycle/1` collapses to `empty/0` for an empty input
  so consumers terminate.
- **Transformers (lazy in, lazy out)** -- `map(it, f)`,
  `filter(it, pred)`, `flat_map(it, f)`, `concat(a, b)`,
  `zip_with(a, b, f)` (curried), `intersperse(it, sep)`. None of
  these force the iterator; they wrap a thunk that defers work.
- **Slicers (lazy in, lazy out)** -- `take_while(it, pred)`,
  `drop(it, n)`, `drop_while(it, pred)`. `drop/2` with non-positive
  `n` is a no-op.
- **Consumers (terminal)** -- `each(it, f)`, `count(it, pred)`,
  `any(it, pred)`, `all(it, pred)`, `find(it, pred, default)`.
  `any` and `all` short-circuit; `find` returns at the first hit.
  Existing `fold`, `take`, and `to_list` continue to materialise.

### Added -- documentation

- **`docs/STDLIB.md`** -- `Std.Iter` section rewritten. Covers the
  `lazy/1` idiom, the four function categories (constructors,
  transformers, slicers, consumers), and per-function signatures.
- **`lib/std/iter.cure` moduledoc** -- expanded with the
  lazy-pipeline idiom, a Fibonacci `unfold` worked example, and
  the existing fold/take examples preserved verbatim.

### Added -- tests

- **`test/cure/stdlib/iter_test.exs`** -- 43 tests covering every
  new function, edge cases (empty inputs, predicates that never
  match, drop past the end, cycle of empty, single-element
  intersperse), and a laziness-verification test that drives a
  ten-million-element range through `map` + `take(5)` and asserts
  `map`'s callback ran exactly five times.

### Notes on backward compatibility

No language-surface or behaviour changes. `Std.Iter`'s pre-existing
functions keep their signatures and semantics; the additions are
purely additive. Code that compiled and ran against the v0.19.0
shape compiles and runs unchanged.

No new operator was introduced. The `|~>` "lazy pipe" was
considered and rejected: in Cure, `|>` is a syntactic transform
(`a |> f(b)` desugars to `f(a, b)`), and a sibling operator that
flipped module dispatch would either require a global eager-to-lazy
rewrite map (fragile) or polymorphic dispatch by argument shape (in
which case the operator stops earning its keep relative to a plain
`lazy/1` call). Explicit dispatch via `lazy/1` keeps the language
small and the call site honest about when laziness begins.

## [0.33.0] -- Formalisation

v0.33.0 is the formalisation release. The two branching constructs in
the language -- `match` and `pickup` -- graduate from "described in a
tutorial" to "specified, normatively, at version 1.0.0". Two long-form
documents land in HexDocs, the website grows a dedicated `pickup`
page, and the language reference cross-links the new sources of truth.

Nothing in the compiler moves. The specifications were written against
the behaviour the implementation already exhibits; v0.33.0 ships the
contract, not a behaviour change.

### Added -- Normative specifications

- **`docs/MATCH.md`** -- *The `match` Construct, Language
  Specification, Version 1.0.0*. Covers the lexical syntax, EBNF
  grammar, the full pattern sub-grammar (literals, wildcards, silent
  bindings, tuples, lists, maps, records, ADT constructors, the pin
  operator, binary segments, repeated variables, refutability, and
  arbitrary nesting), the static semantics (typing judgement T-Match,
  Maranget-style exhaustiveness, reachability, scoping, refinement
  interaction, polymorphism, decidability, erasure), the dynamic
  semantics (evaluation order, side-effect observability, exceptions,
  divergence), the formal operational semantics (big-step rules
  M-Hit / M-Skip-Pat / M-Skip-Guard / M-NoClause, small-step rules
  SM-Scrut / SM-Hit / SM-Skip-Pat / SM-Skip-Guard / SM-NoClause,
  evaluation contexts, determinism / progress / preservation /
  equivalence / confluence, cost and memory models), formatter
  conformance (twenty-five clauses), tail-position behaviour,
  compilation / lowering rules, constant folding obligations, macro
  hygiene, IDE / language-server requirements, the diagnostic
  catalogue, non-goals, the soundness proof sketch (Appendix J), an
  acceptance test corpus (Appendix A), worked pattern examples
  (Appendix F), the style guide (Appendix G), anti-patterns
  (Appendix H), reserved future syntax (Appendix I -- or-patterns,
  view patterns, range patterns, dependent patterns, as-patterns), a
  bibliography (Appendix K), open questions (Appendix L), and the
  colophon (Appendix M).
- **`docs/PICKUP.md`** -- *The `pickup` Construct, Language
  Specification, Version 1.0.0*. Mirrors the `match` document in
  shape: lexical syntax, grammar, static semantics (typing rules
  T-Pickup-Else and T-Pickup-Cons, exhaustiveness via the mandatory
  terminator, reachability lattice, scoping, refinement interaction,
  type-inference algorithm, polymorphism, decidability, erasure),
  dynamic semantics, operational semantics (big-step rules
  P-Else / P-Hit / P-Skip / P-Guard-Raise / P-Guard-Diverge,
  small-step rules SP-Guard / SP-Hit / SP-Skip / SP-Else /
  SP-Guard-Raise, properties, cost model, memory model), the
  formatter rules (alignment, default-clause normalisation, comment
  fidelity, idempotence, round-trip, performance bounds, plugin
  interface, editor-folding integration, the formatter conformance
  grammar), tail-position behaviour, lowering, constant folding, the
  algebraic-laws table, the migration story for legacy `if`/`elif`
  including `cure rewrite if-to-pickup` and the new `E-IF-REMOVED`
  diagnostic, IDE / language-server requirements, the diagnostic
  catalogue (errors `E-PICKUP-NO-ELSE`, `E-PICKUP-ELSE-NOT-LAST`,
  `E-PICKUP-MULTIPLE-ELSE`, `E-PICKUP-GUARD-TYPE`,
  `E-PICKUP-BRANCH-MISMATCH`, `E-IF-REMOVED`; warnings
  `W-PICKUP-UNREACHABLE`, `W-PICKUP-DEAD-ELSE`,
  `W-PICKUP-EFFECTFUL-GUARD`; hints `H-PICKUP-PREFER-ELSE`,
  `H-PICKUP-DEGENERATE`, `H-PICKUP-LINE-TOO-LONG`,
  `H-PICKUP-COMMENT-RELOCATED`), non-goals, an acceptance test
  corpus, worked migration examples, the style guide, anti-patterns,
  reserved future syntax (`pickup as`, `pickup with`, `pickup async`,
  trailing `where`), a bibliography, open questions, and the
  colophon.

### Added -- Surrounding documentation

- **`docs/MATCH.md` and `docs/PICKUP.md`** wired into the `mix.exs`
  documentation extras list, so HexDocs renders both specifications
  alongside `docs/PATTERNS.md`, `docs/BINARIES.md`, and the rest of
  the language references.
- **`docs/LANGUAGE_SPEC.md`** -- the existing `## Pattern Matching`
  section now opens with a normative pointer to `docs/MATCH.md`; a
  new `## Conditional Dispatch (`pickup`)` section opens with a
  pointer to `docs/PICKUP.md` and recapitulates the mental model in
  one paragraph for inline readers.
- **`site/priv/pages/match.md`** -- a leading note frames the page
  as the user-facing tutorial complement to `docs/MATCH.md`; a
  closing note links to the new `pickup` page and to
  `docs/PICKUP.md`.
- **`site/priv/pages/pickup.md`** (new) -- user-facing reference
  page for `pickup`. Covers the grammar, the totality requirement,
  guard evaluation order, strict-`Bool` typing, per-clause scoping,
  worked examples (sign classification, HTTP routing, nested
  `match`/`pickup`, `pickup` as an expression), the migration story
  from legacy `if`/`elif`, the error catalogue, and the formatter's
  alignment / `else` normalisation rules. Cross-links
  `docs/PICKUP.md` and `docs/MATCH.md`.
- **`site/priv/pages/roadmap.md`** -- new `## Implemented: v0.33.0
  -- Formalisation` section.
- **`site/priv/pages/tooling.md`** -- new v0.33.0 additions section
  pointing at the formal specifications and highlighting the
  tooling-relevant clauses (formatter conformance, language-server
  requirements, the per-construct diagnostic catalogue).
- **`site/priv/posts/2026/04-26-cure-v0.33.0.md`** -- release blog
  post.

### Changed

- `mix.exs` version bumped to `0.33.0`.
- `docs/MATCH.md` and `docs/PICKUP.md` each gain a `v0.33.0` entry
  under Appendix C -- Change Log, recording the publication into
  HexDocs and the surrounding documentation work. The 1.0.0 normative
  body of both documents is unchanged.
- `RELEASE.md` rewritten to lead with the formalisation theme.
- `stuff/TODO-IDEAS.md` updated: a new `## v0.33.0 -- accepted
  bundle` block describes the formalisation theme; the Cure-native
  notebook block is rescheduled to `## v0.34.0 -- planned next
  sprint`.

### Notes on backward compatibility

No language-surface behaviour changes. The implementation already
honours every clause of the published specifications; v0.33.0 turns
the contract into a published artefact. Code that compiled and ran
under v0.32.0 compiles and runs identically under v0.33.0.

## [0.32.0] -- Trust, Export, Recall, Narrate

Four independent features completing the v0.32.0 sprint.

### Added -- Proof-carrying packages

- **`Cure.Project.Proof`** -- certificate serialization core. Binary
  format: `"CUREPROOF\0" <> <<0x01>> <> gzip(term_to_binary([cert, ...])))`.
  `collect/1` re-invokes the compiler in `proof_collect` mode and drains
  the accumulated certificate ETS table. `serialize/1`, `deserialize/1`,
  and `verify/1` cover the full lifecycle. Four certificate kinds:
  `:equality`, `:refinement`, `:smt`, `:totality`.
- **`Cure.Project.Proof.Verifier`** -- offline replay engine. Equality
  certificates verified by structural term equality against `:cure_refl`.
  Refinement certificates via lightweight Z3-free bounds arithmetic.
  SMT certificates via local Z3 query replay (degrades to `:ok` when
  no solver is present). Totality certificates via SCC structural-decrease
  check.
- **`Cure.Compiler`** -- `proof_collect: true` compile flag; when the
  checker result carries a list of certificate maps, each cert is deposited
  into the named ETS table `cure_proof_certs` via `Cure.Project.Proof.deposit/1`.
- **`Cure.Project.Publisher.build_tarball/2`** -- gains `include_proofs:
  boolean()` option (default `true`). When enabled, calls
  `Cure.Project.Proof.collect/1` and appends `<name>.cureproof` to the
  tar entries. `project_include_proofs/1` reads the flag from the new
  `[publish]` TOML table.
- **`Cure.Project`** -- new `publish` struct field. TOML parser reads a
  new `[publish]` table; `normalize_publish/1` extracts
  `include_proofs :: boolean()`. Default: `true`.
- **`Mix.Tasks.Cure.Verify`** -- `mix cure.verify [path] [--strict]`.
  Dispatches to tarball extraction, directory glob, or current-project
  proof collection depending on the path argument.
- **`docs/PROOF_CARRYING.md`** -- file format spec, CLI reference, CI
  integration guide, `strict_proofs: true` config, certificate-kind table.
- **Error codes E065--E067**: Proof File Missing, Proof Verification
  Failed, Proof Schema Incompatible.

### Added -- Cross-language ADT export

- **`Cure.ExportTypes`** -- orchestrator. Walks `.cure` source files,
  parses with the compiler's lexer+parser, classifies `:enum`, `:struct`,
  and `:type_annotation` AST nodes, delegates to backend emitters.
- **`Cure.ExportTypes.Protobuf`** -- proto3 emitter. Complete type
  mapping: `Int->int64`, `Float->double`, `Bool->bool`, `String->string`,
  `Bytes->bytes`, `List(T)->repeated T`, `Option(T)->optional T`, pure-enum
  ADTs to proto3 `enum` with `_UNSPECIFIED = 0`, payload-bearing ADTs to
  wrapper `message` + `oneof value` blocks + one synthetic payload message
  per variant. Field names `camelCase->snake_case`; field numbers by
  declaration order. Refinements / dependent types emit `bytes` with a
  comment and call `IO.warn/2` with E068.
- **`Mix.Tasks.Cure.ExportTypes`** -- `mix cure.export_types
  [--target protobuf] [--out dir] [--dry-run] [--verbose] [files...]`.
  Default output: `_build/cure/export/<target>/`.
- **`docs/EXPORT_TYPES.md`** -- type mapping table, CLI flags, proto3
  field numbering rules, `@export_as` annotation hint, guidance on ADT
  shapes.
- **Error code E068**: Export Type Unmappable (warning, not hard error).

### Added -- `cure snap` (REPL session snapshots)

- **`Cure.REPL.Snap`** -- snapshot serialization. Binary format:
  `"CURESNAP\0" <> <<0x01>> <> gzip(term_to_binary(snap_map))`.
  `save/2`, `load/1`, `apply_snap/2`, `list/1`. Captures: session entries,
  up to 500 history lines, use imports, holes, stdlib mode, theme, editing
  mode, advisory loaded paths. Merge semantics on load: last-writer-wins
  per entry key for defs; union for uses; prepend for history.
- **`Cure.REPL`** -- six new `handle_meta` clauses:
  `:snap save [path]`, `:snap load <path>`, `:snap list [dir]`,
  bare `:snap` (shows sub-command help). Alias `Snap` added to the
  module alias list. `:help` text updated.
- **`Mix.Tasks.Cure.Snap`** -- `mix cure.snap save|load|list`.
  `save` creates an empty stub snap; `load` prints the snap manifest
  (definition count, history entries, imports); `list` prints paths.
- **`docs/SNAP.md`** -- file format spec, merge semantics table, CI
  workflow, E069/E070 guidance.
- **Error codes E069--E070**: Snap Schema Incompatible, Snap Module
  Missing.

### Added -- `cure story` (narrative architecture generator)

- **`Cure.Story.Outline`** -- AST walker. Parses every `.cure` file
  under `lib/` silently (parse errors skipped). Classifies `:app`,
  `:supervisor`, `:actor`, `:fsm`, `:enum`, `:struct`, and
  `:type_annotation` containers into a five-layer outline map.
- **`Cure.Story.Narrator`** -- template-driven prose generator. One
  section per outline level. `--diagrams` option embeds
  `stateDiagram-v2` Mermaid code blocks for each FSM (reuses
  `Cure.Doc.Mermaid` conventions).
- **`Cure.Story`** -- orchestrator. Reads `[project].name` from
  `Cure.toml`; supports `--format html` (minimal HTML shell),
  `--stdout` (return content without writing), `--out`.
- **`Mix.Tasks.Cure.Story`** -- `mix cure.story [--out path]
  [--stdout] [--diagrams] [--format md|html]`.
- **`docs/STORY.md`** -- CLI reference, container classification table,
  example output excerpt, CI gate pattern.

### Added -- Cross-cutting

- **`Cure.Compiler.Errors`** -- six new catalog entries E065--E070
  following the existing `"E0XX" => """..."""` pattern.
- **`Cure.CLI`** -- `verify`, `export-types`, `snap`, `story` dispatch
  clauses; all four wired into `known_commands` and `cure help`.
- **`mix.exs`** -- version `0.32.0`; four new extras:
  `docs/PROOF_CARRYING.md`, `docs/EXPORT_TYPES.md`, `docs/SNAP.md`,
  `docs/STORY.md`.
- **`site/priv/posts/2026/04-25-cure-v0.32.0.md`** -- release blog post.
- **`site/priv/pages/roadmap.md`** -- new v0.32.0 Implemented section.
- **`site/priv/pages/tooling.md`** -- new v0.32.0 additions section.
- **`site/priv/pages/repl.md`** -- `:snap save/load/list` added to the
  Session meta-commands section.

### Changed

- `Cure.Project.Publisher` alias list: `Proof` alias removed (module
  is called via full name `Cure.Project.Proof`).
- `Cure.REPL` `known_commands` list and `:help` markdown updated with
  `:snap`.
- `stuff/TODO-IDEAS.md` updated: v0.32.0 accepted bundle section
  added; v0.31.0 deferred block updated to point at v0.33.0 notebook;
  `cure snap` and proof-carrying packages removed from parked pool.

## [0.30.2] -- `john`, polished

Patch release that makes the three `john` surfaces render identically
and keeps the task pleasant to re-run a hundred times a session.

### Fixed

- **`mix cure.john` no longer mojibakes its bullet markers.**
  `Cure.John.run/1` now writes its rendered report through
  `IO.write/2` rather than `IO.binwrite/2`. Under the Mix-owned
  `:stdio` IO server, `binwrite` transcodes binaries byte-by-byte
  as Latin-1 into UTF-8, which double-encoded every multi-byte glyph
  Marcli emits -- most visibly its `U+25B8` bullet, which used to
  surface as the now-infamous `U+00E2 U+00B8` (`a-circumflex + cedilla`)
  pair in the terminal. `IO.write/2` goes through the Unicode-aware
  path and passes the original UTF-8 bytes untouched.

### Changed

- **Tighter, repeatable banner.** The multi-line italic tribute
  paragraph was dropped from every `john` surface so the report
  stays welcome when run repeatedly during a debugging session.
  The headline is now a single line:

  ```
  # Cure X.Y.Z  --  John  --  'What I need is visibility'
  ```

  The em dashes and curly quotes are literal Unicode (`U+2014`,
  `U+2018`, `U+2019`). Marcli renders them as text, and
  `Cure.REPL.Markdown.render/2` decodes them via its UTF-8 clause,
  so both pipelines preserve the codepoints.

## [0.30.1] -- `john` formatting follow-up

Post-release polish for the `john` diagnostic. No feature changes.

### Fixed

- Structured `erl_crash.dump` summary extraction replaces the old
  raw-tail view that flooded terminals with illegible process-state
  blobs. Only the first 64 KiB of the dump are scanned; standard
  header fields (`Slogan`, `System version`, `Atoms`, the `=memory`
  block) and section counts (`=proc:`, `=ets:`, `=mod:` ...) are
  rendered as Markdown bullets.
- Log tails and crash-dump bodies are run through a UTF-8 sanitiser
  that substitutes ill-formed bytes with `?`, so mid-line binary
  payloads no longer break the downstream Markdown renderer.
- Fallback renderer uses `*italic*` instead of `_italic_` because
  `Cure.REPL.Markdown.render/2` only understands the asterisk form.
- Removed the redundant catch-all clause in `Cure.REPL`'s
  `bare_use?/1` that caused a dialyzer pattern-match warning.
- Aligned REPL / CLI banners to ASCII-only punctuation for the
  renderers that did not yet handle every Unicode dash.

## [0.30.0] -- John

v0.30.0 is the `john` release. The headline feature is a single
panoramic diagnostic -- call it by any of three names, get the same
report -- that gathers everything worth knowing about Cure, the BEAM
VM it is running on, the project under the cursor, and the last few
log entries, and prints it as Markdown-to-ANSI. Everything else is
quiet: a handful of small bugfixes, documentation refreshes, and
alignment between the CLI, the Mix task registry, and the REPL
meta-command list.

The feature is named in tribute to **John Carbajal**, who taught the
author that the most useful button on any dashboard is the one that
shows everything.

### Added -- `john`: the everything-at-once diagnostic

A single Markdown-rendered report exposed through three surfaces that
all funnel into one implementation:

- **`mix cure.john`** -- `Mix.Tasks.Cure.John`. Supports `--width`,
  `--ansi` / `--no-ansi`, `--banner` / `--no-banner`, `--root PATH`.
- **`cure john`** -- `Cure.CLI` subcommand. Same flags. Listed in
  `cure help` alongside `cure top` and `cure doctor`.
- **`:john`** -- `Cure.REPL` meta-command. Inherits the current
  session's theme and colour state; listed in `:help` and in the
  Levenshtein suggestion set so a typo surfaces a "Did you mean?".

The collector (`Cure.John.collect/1`) produces a plain Elixir map --
no PIDs, references, or functions -- so the result can be inspected
in tests, serialised to JSON, or piped into a structured logger.
Sections:

- **Cure** -- version, escript entry point, application loaded /
  started state, count of loaded stdlib modules, pipeline event-bus
  size, protocol registry size, UTC snapshot timestamp.
- **BEAM / OTP** -- Elixir / OTP / ERTS versions, full system banner,
  scheduler topology (online / total / dirty CPU / dirty I/O),
  logical processor count, process / port / atom counts with their
  limits, ETS table count, memory breakdown (total / processes /
  atom / binary / code / ETS / system), reductions, runtime,
  wall-clock uptime, internal / external wordsize.
- **System** -- OS family and version, architecture, hostname,
  user, home, cwd, and selected environment variables (`LANG`,
  `TERM`, `SHELL`, `PATH` entry count).
- **Tooling** -- Elixir / OTP / Cure versions, plus the resolved
  paths of `z3`, `git`, `make`, `cc` and the loaded versions of every
  declared dependency.
- **Project** -- when `Cure.toml` is present in the current
  directory: name, version, root, source paths, lockfile status,
  and the full dependency table with per-entry
  `version` / `path` / `git` markers.
- **Runtime** -- a condensed `Cure.Observe.Top` snapshot: supervisor
  / actor / FSM counts plus the top five supervisors.
- **Doctor** -- severity counters from `Cure.Doctor.run/1`
  (info / warning / error) plus the overall `ok?` flag. The report
  itself still lives behind `cure doctor` for the detail.
- **Recent logs** -- tails of up to five log files under
  `.cure/logs/*.log`, `_build/cure/logs/*`, or an `erl_crash.dump`
  at the project root, sorted by mtime.

`Cure.John.render/2` turns the map into CommonMark. `Cure.John.run/1`
renders through `Marcli.render/2` when the MDEx NIF can load
(`mix cure.john`, `iex -S mix`), and transparently falls back to
`Cure.REPL.Markdown.render/2` when it cannot (most notably inside
the bundled `cure` escript), so the three call sites always produce
a human-readable report.

### Added -- Documentation

- **`docs/JOHN.md`** -- authoritative on-disk reference for the
  `john` subcommand, Mix task, and REPL meta-command, plus the
  `Cure.John.collect/1` / `Cure.John.render/2` / `Cure.John.run/1`
  API and the fallback Marcli-to-pure-Elixir rendering path. Added
  to `mix.exs` docs extras.
- **`docs/REPL.md`** -- `:john` added to the Quit section next to
  `:help` and `:quit`.
- **`site/priv/pages/tooling.md`** -- new v0.30.0 section pointing
  at `cure john` and at `docs/JOHN.md`.
- **`site/priv/pages/repl.md`** -- `:john` added to the
  meta-commands reference.
- **`site/priv/pages/roadmap.md`** -- new Implemented: v0.30.0
  entry above v0.29.0.
- **`site/priv/posts/2026/04-24-cure-v0.30.0.md`** -- release blog
  post.

### Changed

- `mix.exs` version bumped to `0.30.0`.
- `cure help`, `Cure.CLI`'s `known_commands` list, and the REPL's
  `known_commands` list now all advertise `john` / `:john`.

## [0.29.0] -- Make Documentation Great

v0.29.0 is the documentation release. Nothing else was the primary
target. Every compiler module, the REPL, the website, the editor
plugins, the Hex docs, and the escript's own `cure doc` output were
pulled up to the same bar: real explanations, real examples, real
cross-links. The compiler surface itself is quiet -- one parser fix
for doc-comment merging -- but the result is a codebase where every
public surface is now discoverable in the place a reader would expect
to find it.

### Added -- `cure doc`: ExDoc-like two-pane layout

`cure doc` now produces a full documentation site, not a per-module
HTML fragment. The new layout mirrors ExDoc's shape: a persistent
left sidebar lists orphan pages and every extracted module, the right
pane shows the selected page with anchored entries for every public
function, type, and protocol, and a small vanilla-JS bundle wires up
a `prefers-color-scheme` theme toggle and a keyboard-focusable
(`/`) filter over the sidebar.

- **`[doc]` section in `Cure.toml`** drives the layout. Supported
  keys: `main` (landing-page slug), `title`, `extras` (array of
  relative Markdown paths turned into orphan pages), `logo`,
  `source_url`, `source_ref`.
- **`[doc.groups_for_modules]`** lets the sidebar group the module
  list. Unassigned modules land in a trailing `"Other"` bucket so
  nothing is silently dropped.
- **`Cure.Doc.Markdown`** -- new module. Thin wrapper over the
  NIF-free `:md` library with two escript-safe extras: placeholder
  interpolation (`{{cure_version}}`, `{{cure_vversion}}`) and
  Makeup-powered syntax highlighting for `cure`, `elixir`, and
  `erlang` fenced code blocks.
- **`--title`, `--main`, `--extras`** CLI switches on `cure doc`
  override the matching `[doc]` keys per invocation. `--extras` is
  repeatable.
- **Project-root extras discovery.** Relative paths in `[doc].extras`
  resolve against the directory that contains `Cure.toml`, so the
  same configuration works from any sub-directory.
- **Anchored entries.** Every public function, type, and protocol
  inside a module page gets a stable `#fn-<name>`, `#type-<name>`,
  `#proto-<name>` anchor. Sources URLs link back to
  `github.com/cure-lang/cure-lang/blob/main/lib/std/<module>.cure`
  at the right symbol.

### Added -- Stdlib Examples blocks

Every module under `lib/std/` now carries a module-level
`## Examples` block in its `##` doc comments, showcasing idiomatic
usage. Four high-traffic `Std.Core` functions also carry per-function
examples: `compose`, `map_ok`, `and_then`, `map_option`.

All examples round-trip through `mix cure.compile_stdlib` without
modification -- the Examples blocks are valid Cure, not hand-waved
pseudo-code.

### Added -- `/stdlib` site integration

The Cure website now renders stdlib docs as first-class pages,
identical to what `cure doc` would produce from the same sources:

- **`CureSite.Stdlib`** -- compile-time bundle of every `Std.*`
  module, extracted from `cure/lib/std/*.cure` at
  `site/` compile time. Module doc maps are keyed by name and
  grouped via a curated `@groups_for_modules` list. Modules added
  in future releases that are not in the curated list fall into
  the trailing `"Other"` bucket.
- **`CureSiteWeb.StdlibController`** + `stdlib_html/` templates --
  `/stdlib` lists every module, `/stdlib/:module` renders a single
  module page with a DaisyUI-styled two-pane layout and a GitHub
  "View source" link. The old hand-written
  `site/priv/pages/standard-library.md` is removed;
  `/standard-library` now 301-redirects to `/stdlib` via the new
  `CureSiteWeb.RedirectController`.
- **Navigation** -- the "Standard Library" sidebar entry points at
  `/stdlib`.

### Added -- REPL Markdown renderer upgrade

`Cure.REPL.Markdown` was a flat line-renderer; it is now a small
block-aware parser that produces richer ANSI output in `:help` and
`:doc` commands:

- Fenced code blocks (` ```lang...``` `) and indented code blocks.
- Bullet lists (`-`, `*`) and numbered lists (`1.`).
- Blockquotes (`> `).
- Inline backtick code, `**bold**`, `*italic*`, and `[text](url)`
  links rendered as `text (url)`.
- Horizontal rules (`---`, `***`) and blank-line paragraph
  separation.

The renderer remains NIF-free so `:help` keeps working inside the
escript (unlike the richer Marcli/MDEx path).

### Fixed -- Parser: consecutive doc-comment blocks across blank lines

`collect_all_doc_comments/1,2` now merges consecutive `##` blocks
separated by blank-line gaps (or by plain `#` comments dropped by the
lexer) with a paragraph break, and then binds the merged text to the
following definition. Previously, the second block was left dangling
as a stray `:doc_comment` token that would trip `parse_expr/2` with
an `unexpected doc_comment` error.

### Added -- Editor and highlighter alignment

- **`highlightjs-cure/`** -- ship a highlight.js language
  description for Cure, a demo page, and a minified bundle
  (`dist/cure.min.js`). Suitable for any site that uses highlight.js
  to syntax-highlight `.cure` snippets in blog posts and READMEs.
- **`vicure/`** -- vim/neovim plugin updated to Cure 0.28.2 grammar:
  `syntax/cure.vim`, `indent/cure.vim`, `ftplugin/cure.vim`,
  `ftdetect/cure.vim`, matching tests, and refreshed README /
  CHANGELOG.
- **`vscode-cure/`** -- the VS Code extension's TextMate grammar
  (`syntaxes/cure.tmLanguage.json`), language configuration, and
  entry point are re-aligned with the same Cure 0.28.2 grammar so
  highlighting, auto-indent, and bracket matching keep parity with
  vicure.

### Added -- REPL top-level declarations and signatures

The REPL session surface introduced during v0.28.1 and v0.28.2 is
promoted into a documented release surface:

- **`Cure.REPL.Session`** -- accumulates top-level declarations
  (`fn`, `local fn`, `type` ADT and alias, `rec`, `proto`, `impl`,
  `proof`) between submissions, synthesises a stable
  `:"Cure.Repl.Session"` module on the fly, and auto-prepends
  `use Repl.Session` to every expression module the REPL compiles.
  Redefinitions replace the matching entry in place, keyed by kind
  + name + arity.
- **`:defs` meta-command** lists installed declarations. `:reset`
  now also clears the session and unloads the synthesised module.
- **`Cure.Types.Checker.infer_expr/2`** grows an `:extra_bindings`
  keyword option. `Cure.REPL.Session.signatures/1` projects public
  `fn` entries into the `{name, {:fun, param_types, ret_type}}`
  shape the checker expects, and `:t` / `:effects` in the REPL now
  show the declared type/effects for session fns rather than
  `Any`.

### Added -- Documentation (on disk)

- **`docs/DOC.md`** -- authoritative on-disk reference for the new
  `cure doc` pipeline: `[doc]` / `[doc.groups_for_modules]`
  tables, `--title` / `--main` / `--extras` flags, Cure.Doc.Markdown
  placeholder interpolation and Makeup highlighting, the generated
  HTML layout, and the REPL markdown renderer.
- **`docs/TUTORIAL.md`** -- new Chapter 13 "Documenting your
  modules" walks through `##` doc comments, `## Examples` blocks,
  `Cure.toml [doc]` configuration, and `cure doc`.
- **`docs/LANGUAGE_SPEC.md`** -- doc-comment grammar clarified:
  consecutive `##` blocks separated by blank lines merge with a
  paragraph break, `###` fences accept full Markdown with placeholder
  interpolation.
- **`docs/STDLIB.md`** -- introduction reworked to reference
  `/stdlib` on the website and the Examples blocks under each
  module.
- **`site/priv/pages/tooling.md`** -- `cure doc` section updated to
  the v0.29.0 surface.
- **`site/priv/pages/roadmap.md`** -- new Implemented: v0.29.0 entry.
- **`site/priv/posts/2026/04-23-cure-v0.29.0.md`** -- release blog
  post.

### Changed

- `mix.exs` version bumped to `0.29.0`; `docs/DOC.md` added to the
  docs extras list.
- `extra_applications` unchanged; the doc pipeline uses
  `:inets` / `:ssl` / `:crypto` already declared for the registry
  client.

## [0.28.0] -- Talk Back

v0.28.0 closes feedback loops. The compiler now emits all parse errors
per file (not just the first), every name-resolution failure carries a
"did you mean?" suggestion, the formatter gains a colour diff view,
type errors get an interactive fix assistant (`cure bless`), FSMs and
actors can opt into time-travel journaling (`@record` + `cure replay`),
and the Playground gains an in-browser type-check panel and sandboxed
evaluator. A lurking type-checker bug that returned `List(U)` for
ill-typed polymorphic lambdas is fixed at the source.

### Fixed

- **Checker: lambda body errors silenced in `infer_and_unify_args`.**
  `:t Std.List.map(["1","2","3"], fn (x) -> x + 1)` previously returned
  `List(U)` because `infer_and_unify_args` swallowed errors from
  `infer_arg_with_expected` and substituted `:any`, leaving `U` unbound.
  The fix threads an error accumulator through `infer_and_unify_args`;
  when any argument expression is internally ill-typed the first error
  is propagated instead of returning the garbage return type.
- **Type.numeric?: named types and type variables treated as potentially
  numeric.** User-defined numeric aliases (`type Rate = {r: Float | ...}`)
  and polymorphic type variables (`T` in `fn(x: T) -> x + 1`) no longer
  produce false-positive arithmetic type errors.

### Added -- Parser

- **Error recovery (E063).** `parse_block_body` and `parse_program` now
  synchronise to the next statement boundary after every error-producing
  expression so a broken statement cannot consume tokens belonging to the
  next well-formed definition. New error code `E063 Parse Error
  (recovered)` documents the behaviour.

### Added -- "Did you mean?" suggestions

- Unbound variable errors include the closest in-scope name.
- Record field pattern errors include the closest declared field name.
- `cure <unknown-subcommand>` suggests the closest known command.
- REPL `:use <unknown-module>` warns and suggests the closest stdlib
  module name.
- REPL `:unknown-command` suggests the closest known meta-command.

### Added -- `cure fmt --diff`

`cure fmt --dry-run` (alias: `--diff`) shows a colour-annotated unified
diff for every file that would be reformatted without touching disk.
Exits 1 when any file has pending changes (CI-friendly).

### Added -- `cure bless`

New Socratic type-error assistant. For each type or refinement error
in a `.cure` file, `cure bless` displays the error, explains what went
wrong, and offers a concrete fix with a `[y/n/s]` prompt. On `y`, the
fix is applied and the checker is re-run to confirm resolution.

- New modules: `Cure.Bless`, `Cure.Bless.Advisor`.
- New Mix task: `mix cure.bless`.
- REPL `:bless <path>` command.

### Added -- Time-travel: `@record` + `cure replay`

`@record` decorator on a `fsm` container opts every transition into
`Cure.Observe.Journal`, which writes ETS entries and flushes them to
`.cure-trace/<pid>.journal`. `cure replay <path>` loads a journal file,
prints the event trace, and optionally replays it against a live FSM
with `--step` single-step mode.

- New modules: `Cure.Observe.Journal`, `Cure.Observe.Replay`.
- New Mix task: `mix cure.replay`.
- `Cure.FSM.Compiler` extended to detect `@record` and inject journal
  calls into the generated `handle_cast`.

### Added -- Playground v2

- **In-browser type checker.** `CureSiteWeb.PlaygroundLive` now runs
  `Cure.Types.Checker` on every debounced keystroke and renders results
  in a live type-check panel.
- **Sandboxed evaluator.** `CureSiteWeb.Eval` spawns an isolated BEAM
  process with `max_heap_size` and a 2-second kill timer, captures
  stdout, and returns the `main/0` return value. A "Run" button in the
  playground triggers it on demand.

### Added -- Error catalog

- **E063 Parse Error (recovered)** -- emitted implicitly when the
  parser skips tokens to reach the next statement boundary after a
  syntax error.

### Changed

- `mix.exs` version bumped to `0.28.0`.

## [0.27.0] -- See Your System Breathe

v0.27.0 is the observability-and-verification release. It turns the
v0.26.0 OTP application surface into something users can *watch*
running (`cure top`, `cure trace`, `Cure.OTel` spans), *reason
about* (`Cure.Temporal` LTL properties over FSMs,
`Cure.Protocol` session types between actors), and *fill in by hand*
(`cure synth` typed-hole suggestions). Three new stdlib modules
(`Std.CRDT`, `Std.Time`, `Std.Regex`) round out the practical
toolbox, and compiler errors now carry OSC 8 terminal hyperlinks so
file paths are clickable in WezTerm, Kitty, iTerm2, VTE, and Warp.
A companion LiveView Playground ships at
[`cure-lang.org/playground`](https://cure-lang.org/playground).

### Added -- Observability

- `Cure.OTel` -- OpenTelemetry-compatible span bridge on top of
  `Cure.Pipeline.Events`. Manual span helper `span/3`, cross-process
  context injection via `inject_ctx/1` + `extract_ctx/1`, pluggable
  exporter, configurable service name and sample ratio.
- `Cure.OTel.MemoryExporter` -- bundled in-memory ETS exporter for
  tests and the showcase example; exposes `all/0`, `flush/0`,
  `count/0`, `reset/0`.
- `Cure.Observe.Top` -- snapshot-based supervisor/actor/FSM reader
  with a text renderer. `Mix.Tasks.Cure.Top` exposes the output as
  `mix cure.top` (also `cure top`).
- `Cure.Observe.Trace` -- typed tracer wrapper over `:dbg` with
  per-function signature lookup from the new
  `Cure.Observe.Trace.Registry` ETS table. CLI surface via
  `mix cure.trace Module.fun/arity --duration N`.

### Added -- Verification

- `Cure.Temporal.Formula` -- LTL formula ADT with smart
  constructors and a pretty-printer.
- `Cure.Temporal.Parser` -- hand-written recursive-descent parser
  for the temporal DSL (`always`, `eventually`, `never`, `next`,
  `and`, `or`, `->`, `until`, `!`; multi-property scripts separated
  by `;` or newlines; parentheses for grouping).
- `Cure.Temporal.Checker` -- bounded model checker with explicit
  safety, liveness, `next`, and `until` semantics; produces
  concrete counterexample traces on violations.
- `Cure.Protocol` -- session-typed binary protocols between actor
  roles. Parser (`Cure.Protocol.Parser`), ADT
  (`Cure.Protocol.Script`), structural verifier
  (`Cure.Protocol.Verifier`) surfacing `E056`, and
  `participant_trace/2` that plugs into `Cure.Temporal.Checker`.

### Added -- Typed holes synthesis

- `Cure.Types.Synth` -- depth-budgeted enumeration of well-typed
  candidates for a given goal type and local context. Seeded with a
  hand-maintained subset of `Std.Core`, `Std.Option`, `Std.Result`,
  `Std.List`, `Std.Math`, `Std.String`, and `Std.Io`. Candidates are
  ranked by cost, filtered by a declared effect budget, and emitted
  through the new `:synthesis` pipeline stage.
- `Mix.Tasks.Cure.Synth` -- `mix cure.synth --goal T --ctx var=T`
  CLI driver that prints the top-`N` candidates.

### Added -- Stdlib

- `Std.Time` (14 functions) -- `Instant`, `Duration`, ISO 8601
  parsing/formatting, arithmetic, Unix conversions, smart duration
  constructors. Runtime: `:cure_std_time`.
- `Std.Regex` (7 functions) -- `compile`, `compile_bang`,
  `is_match`, `run`, `scan`, `replace`, `split` on top of `:re`.
  Invalid patterns surface as `E060 Regex Invalid`. Runtime:
  `:cure_std_regex`.
- `Std.CRDT` (5 CRDTs × 4 ops + `pn_decrement`) -- `GCounter`,
  `PNCounter`, `ORSet`, `LWWRegister`, `MVRegister` with
  commutative / associative / idempotent `*_merge/2`. Runtime:
  `:cure_std_crdt`.
- `Cure.Stdlib.Preload` updated to load the three new modules.

### Added -- Developer UX

- `Cure.Term.Hyperlink` -- OSC 8 terminal-hyperlink helper with a
  `TERM`-based allowlist (`wezterm`, `xterm-kitty`, `iterm`,
  `iterm2`, `vte`, `warp`) plus `NO_COLOR` and `CURE_HYPERLINKS`
  environment overrides. Wired into
  `Cure.Compiler.Errors.format_diagnostic/5` so every error location
  emits clickable links when the terminal supports them.
- `Cure.Doc.Mermaid` -- emits Mermaid source for FSM / sup / app
  containers ready to embed in `cure doc` HTML output.

### Added -- Playground

- `CureSiteWeb.PlaygroundLive` on the Cure website serves a
  two-pane LiveView editor with live Makeup-driven syntax
  highlighting at `/playground`.
- `site/priv/pages/playground.md` documents the current surface and
  what lands in v0.28 (type-check + sandboxed evaluator +
  WASM target).

### Added -- Documentation and examples

- `docs/OBSERVABILITY.md`, `docs/PROTOCOL.md`, `docs/TEMPORAL.md`,
  `docs/PLAYGROUND.md`.
- `docs/STDLIB.md` extended with `Std.Time`, `Std.Regex`,
  `Std.CRDT`.
- `examples/cure_atelier/` -- showcase project that exercises
  every v0.27.0 surface in a single compact test suite:
  `Std.CRDT.ORSet`, `Std.Time.Instant`, `Std.Regex`,
  `Cure.Protocol`, `Cure.Temporal`, `Cure.OTel`, `Cure.Types.Synth`,
  `Cure.Term.Hyperlink`.

### Added -- Error catalog

- **E056 Protocol Violation** -- role / reachability / projection
  failures inside a `protocol` declaration.
- **E059 Temporal Property Violated** -- with a minimal
  counterexample trace.
- **E060 Regex Invalid** -- bad pattern surfaced at compile or call
  time.
- **E061 Synthesis Budget Exhausted** -- warning emitted when
  `Cure.Types.Synth` runs out of depth without finding a candidate.
- **E062 Temporal Target Unknown** -- temporal formula references a
  state absent from the model.

### Changed

- `mix.exs` version bumped to `0.27.0`.
- `extra_applications` grew `:runtime_tools` so `:dbg` is visible
  to `Cure.Observe.Trace` without a separate load step.

## [0.26.0] -- Applications and Releases

v0.26.0 promotes the supervision surface from v0.25.0 into a full OTP
application lifecycle. A new `app` container declares the project's
OTP application directly in Cure source, cross-checked against
`Cure.toml`'s new `[application]` and `[release]` tables. The same
compiler cycle emits the `<name>.app` OTP resource file and a
`:"Cure.App.<Name>"` `Application`-behaviour module; a new
`cure release` subcommand (also available as `mix cure.release`)
packages the whole thing as a bootable BEAM release.

### Added -- `app` container

- `app Name` containers declare an OTP application with
  `vsn`, `description`, `root`, `applications`,
  `included_applications`, `registered`, `env` assignments and
  `on_start`, `on_stop`, `on_phase :name` lifecycle clauses. The
  clause grammar is shared with `actor` / `sup` (pattern tuple +
  optional `when` guard + body).
- `app` is a *contextual* soft keyword, treated the same way as
  `sup`: the lexer keeps it as an identifier so existing Cure
  programs that use `app` as a field or variable name keep
  compiling; the parser dispatches `app <Name>` to the application
  container parser only at statement-prefix position.
- `Cure.App.Compiler` emits a loaded `Application`-behaviour
  module via `Code.compile_string/2`; the codegen dispatcher returns
  `{:ok, {:app, module()}}`. When `:output_dir` is provided, the
  bytecode and an OTP `<name>.app` resource file are persisted
  alongside every other Cure module.
- `Cure.App.Verifier` enforces exactly one `app` container per
  project, matches its name against `[application].name` in
  `Cure.toml` (both sides are normalised through
  `Macro.underscore/1`), cross-checks start-phase names, and
  validates that `root = ...` resolves to a known module atom.
- `Cure.App.Resource` emits the OTP `<name>.app` resource file from
  the container's metadata merged with `[application]`.
- `Cure.App.Builtins` bridges `Std.App` to `:application` with
  plain-atom returns.

### Added -- Release builder

- `Cure.Release` assembles a bootable BEAM release under
  `_build/cure/rel/<name>/`:
  `lib/<app>-<vsn>/ebin/*.{beam,app}`, `releases/<vsn>/<name>.rel`,
  `releases/<vsn>/start.boot`, `releases/<vsn>/start.script`,
  `releases/<vsn>/sys.config`, `releases/<vsn>/vm.args`, and a
  POSIX `bin/<name>` runner script.
- The boot script seeds its application closure with `:kernel`,
  `:stdlib`, `:compiler`, `:elixir`, the project's own application
  atom, and every entry in `[release].applications`; out-of-tree
  dependencies are loaded from the live code path.
- `--include-erts` (or `[release].include_erts = true`) bundles the
  running ERTS into the release directory.
- The runner script uses `${ERL:-erl}` so the release can be tested
  against any Erlang VM on `PATH`.
- `Mix.Tasks.Cure.Release` exposes the subcommand as
  `mix cure.release`.

### Added -- `Cure.toml` sections

- `[application]` -- `name`, `vsn`, `description`, `applications`,
  `included_applications`, `registered`, `start_phases`, plus nested
  `[application.env]`. `name` is the source of truth for the emitted
  `<name>.app`; `applications` is merged with the container's own
  list; `start_phases` is authoritative and every entry must have a
  matching `on_phase :name` clause.
- `[release]` -- `name`, `vsn`, `include_erts`, `applications`,
  `vm_args`, `sys_config`. `Cure.Release` threads these values into
  release assembly.
- The TOML parser accepts a minimal subset: scalar string / integer /
  bool / array-of-strings values, plus nested tables for
  `[application.env]`.

### Added -- Standard library

- `lib/std/app.cure` -- `Std.App`: `ensure_all_started/1`,
  `start/1`, `stop/1`, `get_env/2`, `get_env/3`, `put_env/3`,
  `which_applications/0`, `loaded_applications/0`,
  `start_phase/3`. Thin wrappers over `:application` that return
  plain atoms and values rather than OTP's tagged-tuple shapes.

### Added -- Documentation and examples

- `docs/APP.md` -- full reference for the `app` container,
  `Cure.toml` `[application]` / `[release]` sections, `cure release`
  subcommand, `Std.App`, and error codes.
- `docs/TUTORIAL.md` -- new Chapter 13 "Applications" covering the
  whole lifecycle end to end.
- `docs/LANGUAGE_SPEC.md` -- new "Applications (v0.26.0)" section and
  `app` soft-keyword note.
- `docs/STDLIB.md` -- new `Std.App` section.
- `docs/SUPERVISION.md` -- cross-references to `docs/APP.md` and
  `examples/cure_forge/`.
- `examples/cure_forge/` -- fully-fledged showcase: an
  `app CureForge` container with `vsn`, `description`, `env`,
  `applications`, `on_start`, `on_stop`, and a `:warm_cache` start
  phase; a `sup Forge.Root` supervision tree; a metrics actor, a
  logger actor, a queue actor, and a pool actor cooperating through
  the Melquiades Operator `<-|`.
- `site/priv/pages/applications.md` -- user-facing reference on the
  Cure website.
- `site/priv/posts/2026/04-21-cure-v0.26.0.md` -- release blog post.

### Added -- Error catalog

- **E051 Duplicate Application** -- more than one `app` container in
  a project, or a name mismatch against `[application].name`.
- **E052 Missing Application** -- `cure release` invoked with no
  `app` declared.
- **E053 Start Phase Mismatch** -- TOML and container disagree on
  phase names.
- **E054 Unresolved Root Supervisor** -- `root = ...` does not
  resolve to a known module reference.
- **E055 Release Build Failed** -- wraps `:systools.make_script/2`
  or release-write I/O errors.

### Changed

- `mix.exs` version bumped to `0.26.0`. `Cure.CLI` banner and
  `cure version` output updated accordingly.
- `cure new --app` scaffolds a project with a minimal `app`
  container, a `sup` root, and the matching `[application]` /
  `[release]` sections in `Cure.toml`.

## [0.25.0] -- Typed Supervision Trees

v0.25.0 turns Cure into a first-class language for writing OTP-style
supervision trees. The release introduces a typed send operator --
the Melquiades Operator `<-|` (unicode alias `✉`) -- a typed `actor`
container that compiles to a live `GenServer` module, and a `sup`
container that compiles to a verified `Supervisor` behaviour module.
A small stdlib surface (`Std.Actor`, `Std.Process`, `Std.Supervisor`)
exposes the runtime from Cure source.

### Added -- Melquiades Operator

- `pid <-| message` sends `message` to `pid`, returning the message.
  The unicode form `✉` is interchangeable with the ASCII form; the
  lexer preserves the author's choice via a `:melquiades_form` meta
  key so the printer round-trips it faithfully.
- Non-associative operator binding one notch below `|>` so pipelines
  feed naturally into sends.
- `send target, msg` keyword form desugars to the same `{:send, ...}`
  MetaAST node so one codegen path handles both forms.
- Codegen lowers to Erlang's `!` operator (`{:op, Line, :!, ...}`).
- Effect inference: `<-|` attracts the `:state` effect.

### Added -- Typed primitives

- `Pid(Inbox)` is a new compound type constructor. Bare `Pid` in
  source resolves to `{:pid, :any}`, the top of the covariant family.
- `Ref` is a new primitive for monitor references.
- The type checker has a dedicated clause for `{:send, ...}` that
  unifies the message type against the receiver's declared inbox and
  emits `E046 Inbox Mismatch` when the types disagree.

### Added -- Actors

- `actor Name with <init>` declares a typed process. Lifecycle hooks
  `on_start`, `on_message`, `on_stop` reuse the FSM callback-clause
  machinery (pattern tuple + optional `when` guard + body).
- `Cure.Actor.Compiler` emits a `GenServer` module loaded eagerly;
  the codegen dispatcher returns `{:ok, {:actor, module()}}` for
  actor containers.
- `Cure.Actor.Runtime` (GenServer) tracks spawned actors in an ETS
  registry, monitors each pid, and cleans up on `DOWN`. Started by
  `Cure.Application` alongside `Cure.FSM.Runtime`.
- `Cure.Actor.State` struct holds `caller`, `meta`, `payload`; exposes
  `notify/1` / `notify_self/1` for the sugar available inside hook
  bodies.
- `Cure.Actor.Builtins` bridges `Std.Actor` to the runtime.

### Added -- Supervisors

- `sup Name` declares a supervisor container. Inline settings
  (`strategy`, `intensity`, `period`) and a `children` block with
  per-line child specs (`Module as id (restart: ..., shutdown: ...)`).
- `Cure.Sup.Verifier` rejects invalid strategies / restarts /
  shutdowns, non-positive period, duplicate child ids, and trivial
  cycles. Emits `:sup_verifier` pipeline events.
- `Cure.Sup.Compiler` emits a `Supervisor`-behaviour module via
  `Code.compile_string/2`; the compiler returns
  `{:ok, {:supervisor, module()}}`.
- `Cure.Sup.Runtime` wraps the compiled module with a lazy ETS
  registry (`start/1,2`, `stop/1`, `lookup/1`, `which_children/1`,
  `list/0`).
- `Cure.Sup.Builtins` bridges `Std.Supervisor` to the runtime.
- `sup` is a *contextual* keyword: the lexer keeps it as an
  identifier so existing Cure programs that use `sup` as a field or
  variable name (for instance the superdiagonal row in a tridiagonal
  system) keep compiling; the parser dispatches on `sup <Name>` only
  at statement-prefix position.

### Added -- Standard library

- `lib/std/actor.cure` -- `spawn/1`, `spawn_with_payload/2`,
  `spawn_named/2`, `stop/1`, `send/2`, `get_state/1`, `is_alive/1`,
  `lookup/1`.
- `lib/std/process.cure` -- `link/1`, `unlink/1`, `monitor/1`,
  `demonitor/1`, `trap_exit/1`, `exit/2`, `self/0`, `is_alive/1`.
- `lib/std/supervisor.cure` -- `start/1`, `start_with/2`, `stop/1`,
  `which_children/1`, `count_children/1`, `lookup/1`, `list/0`.
- New Elixir bridges: `Cure.Process.Builtins` (`proc_monitor/1`,
  `proc_trap_exit/1`) and `Cure.Sup.Builtins`.

### Added -- Documentation & examples

- `docs/SUPERVISION.md` -- full reference for the new surface.
- `examples/cure_colony/` -- minimal typed supervision tree demo.
- Error catalog entries `E045` -- `E050` covering untyped sends,
  inbox mismatches, unknown children, cycles, non-exhaustive actor
  handlers, and invalid supervisor strategies.

### Added -- Tests

- `test/cure/compiler/melquiades_lexer_test.exs`,
  `melquiades_parser_test.exs` -- lexer, parser, printer, effect, and
  runtime coverage for the Melquiades Operator.
- `test/cure/types/typed_pid_test.exs` -- `Pid(Inbox)` covariance,
  inbox mismatch diagnostics.
- `test/cure/actor/actor_test.exs` -- actor parsing, codegen,
  spawn/send/stop, notify/1, runtime registry.
- `test/cure/sup/sup_test.exs` -- supervisor parsing, verifier,
  compiler, runtime, and actor-child composition.

## [0.24.0] -- The REPL You Deserve

v0.24.0 is the release where the interactive cycle catches up with
the rest of the language. The legacy `IO.gets`-backed REPL, present
since v0.15.0 and only lightly touched in v0.17.0, has been rewritten
whole-cloth on top of a raw-mode line editor with live syntax
highlighting, persistent history, incremental reverse search, Tab
completion, a minimal vi mode, and a Marcli-rendered `:help`. The
compiler itself is untouched; every change in this release is on the
read-eval-print side.

### Added -- REPL overhaul

The interactive REPL (`cure repl`) has been rewritten on top of a
raw-mode line editor with live syntax highlighting.

- `Cure.REPL.Terminal` puts stdin in cbreak/no-echo mode via `stty`,
  restores it on any exit path, and decodes raw byte streams into
  high-level key events (arrows, `Home`/`End`/`Delete`, `PgUp`/`PgDn`,
  `Ctrl+<letter>`, `Alt+<char>`, `Ctrl+Arrow`, F-keys, bracketed
  paste).
- `Cure.REPL.LineEditor` is a pure-function line buffer supporting
  cursor movement, word-wise movement, kill ring, yank, transpose,
  case changes, undo/redo and a minimal vi normal mode (`h/j/k/l`,
  `w/b/e`, `0`/`^`/`$`, `i/a/I/A`, `x`, `D`, `C`, `u`).
- `Cure.REPL.History` adds proper `Up`/`Down` navigation with draft
  preservation, consecutive-duplicate dedup, a 10,000 entry cap, and
  atomic write-and-rename persistence.
- `Cure.REPL.Search` implements `Ctrl+R` / `Ctrl+S` incremental
  reverse and forward search with an inverse-video status line and
  accept-and-edit semantics.
- `Cure.REPL.Completer` offers `Tab` completion for meta-commands,
  file paths (for `:load`/`:save`/`:edit`), loaded modules (for
  `:use`/`:doc`), theme / mode / colour argument literals, and Cure
  keywords.
- `Cure.REPL.Highlight` pipes input through `Makeup.Lexers.CureLexer`
  and `Marcli.Formatter` for live ANSI syntax highlighting, cached by
  buffer hash.
- `Cure.REPL.Theme` defines `:dark` (default), `:light`, and `:mono`
  presets; `NO_COLOR`, non-tty output, and `TERM=dumb` automatically
  drop to `:mono`.
- New meta-commands: `:history [n]`, `:search term`, `:clear`,
  `:save path`, `:edit`, `:time expr`, `:bench expr [n]`, `:ast expr`,
  `:theme dark|light|mono`, `:mode emacs|vi`, `:color on|off`. All
  existing meta-commands are preserved.
- `:help` output is rendered via `Marcli.render/2` so the key bindings
  table arrives as ANSI-styled Markdown.
- Non-tty stdin (CI, pipes) short-circuits to a legacy `IO.gets` loop
  so test automation continues to work.

### Added -- Dependencies

- `{:marcli, "~> 0.3"}` -- Markdown-to-ANSI renderer / Makeup ANSI
  formatter.
- `{:makeup, "~> 1.2"}` -- explicit dependency so `Makeup.Registry` is
  available at runtime.
- `{:makeup_cure, "~> 0.1"}` -- Cure language lexer for Makeup.

### Added -- Documentation

- `docs/REPL.md` -- full key-bindings table, meta-command reference,
  configuration, environment variables, vi-mode subset.
- `site/priv/pages/repl.md` -- user-facing REPL reference on
  [cure-lang.org](https://cure-lang.org) with the full key-bindings
  table and meta-command reference.

### Changed

- `mix.exs` version bumped to `0.24.0`. `Cure.CLI` banner and
  `cure version` output updated accordingly.
- `cure repl` defaults to raw-mode when stdin is a tty; the legacy
  line-mode loop is kept behind `Cure.REPL.start/1` `raw: false` and
  used automatically when the terminal cannot be put into cbreak mode.
- `Cure.Stdlib.Preload.preload/1` is invoked from `Cure.REPL.start/1`
  so expressions can reference `Std.List`, `Std.Math`, etc. without
  an explicit `:use`.

### Deferred to v0.25.0

- Profile-guided optimisation wiring between `Cure.Profiler` and the
  inliner / pattern-aware SMT encoder.
- First-class Helix / Zed configurations and a VS Code extension
  upgrade to track the current LSP surface.
- REPL-level hot reload that recompiles-and-rebinds on every file
  save for long-running REPL sessions.

## [0.23.0] -- Packaging, Proof, and Polish

v0.23.0 ships the remote package-registry story that has been
rescheduled three releases in a row. It lands alongside a broad
ergonomics upgrade -- property-based shrinking, two new stdlib
modules, a doctor diagnostic, a project-wide fixer, a telemetry
bridge, coverage reporting -- and the `cure_brainloop` showcase
example that exercises every Cure feature in a single project.

### Added -- Remote package registry

- `Cure.Project.Registry` -- read-only HTTP client over OTP's
  `:httpc`. Implements the full endpoint set from
  `docs/PACKAGE_REGISTRY.md`: `GET /packages/:name`,
  `/packages/:name/:version`, `/packages/:name/:version/tarball`,
  `GET /packages?q=<query>`, `GET /log`, `POST /packages`. Content-
  addressed caching under `~/.cure/registry_cache/`. Emits `:registry`
  pipeline events for every network call (`:fetch_start`, `:fetch_ok`,
  `:fetch_failed`, `:cache_hit`, `:hash_mismatch`).
- `Cure.Project.Lock` -- `Cure.lock` reader and writer. Grows a
  `resolve_with_lock/2` entry point so `cure deps` can reuse the
  lockfile when every constraint is still satisfied.
- `Cure.Project.resolve_deps/1` extended: dependencies without `path`
  or `git` are treated as registry dependencies -- fetched, hash-
  checked, unpacked under `_build/deps/<name>-<version>/`, and added
  to the code path.
- `Cure.Project.Signing` -- Ed25519 key management on top of OTP
  `:crypto`. Keys under `~/.cure/keys/` with tight file perms. Signs
  `name || NUL || version || NUL || sha256(tarball)`. Verifies every
  install against the trusted-key list.
- `Cure.Project.Transparency` -- client-side verifier for the
  Rekor-style publish log. Canonicalises entries by key-sorted JSON,
  validates the Merkle-like hash chain, degrades gracefully to
  `{:ok, :unverified}` when `/log` is unreachable. Promotable to a
  hard failure with `config :cure, strict_transparency: true`.
- `Cure.Project.Publisher` -- assembles the package tarball, signs,
  and uploads. `build_hex_tarball/1` emits a Hex-compatible tarball
  (`VERSION` / `CHECKSUM` / `metadata.config` / `contents.tar.gz`)
  for cross-publishing via `mix hex.publish package --replace`.
- `Cure.Project.Json` -- minimal internal JSON codec used by every
  packaging module so the compiler has no runtime JSON dependency.

### Added -- CLI

- `cure publish`, `cure publish --dry-run`, `cure publish --hex`.
- `cure search <query>`, `cure info <name>[:version]`.
- `cure keys generate <handle>`, `cure keys list`.
- `cure doctor` -- environment / project / source health report,
  suitable as a CI gate.
- `cure fix [--dry-run]` -- project-wide safe rewrites
  (`normalize_line_endings`, `strip_trailing_whitespace`,
  `strip_mixed_tabs`, `collapse_blank_lines`,
  `ensure_trailing_newline`).
- `cure test --cover` -- runs the self-hosted test suite under
  `:cover`, emits an HTML index under `_build/cure/cover/`.
- New switches: `--dry-run`, `--hex`, `--handle`, `--token`,
  `--cover`, `--strict`, `--registry`.

### Added -- Standard library (brings total to 27)

- **`Std.Json`** (`lib/std/json.cure`) -- JSON encoder + decoder via
  the `Value = Null | Bool(Bool) | Num(Float) | Str(String) |
  Arr(List(Value)) | Obj(List((String, Value)))` ADT. Runtime is
  `:cure_std_json`. Companion to the v0.21.0 `@derive(JSON)` target.
- **`Std.Http`** (`lib/std/http.cure`) -- thin wrapper over `:httpc`.
  `get/1`, `get/2`, `post/3`, `head/1` returning `Result(Response,
  HttpError)`. Runtime is `:cure_std_http`.
- **`Std.Gen.shrink_int/1`**, **`shrink_list/1`**, **`shrink/1`** --
  shrinking primitives backing the property-based tests. Runtime is
  `:cure_std_gen`.
- **`Std.Test.forall_shrunk/3`** and
  **`Std.Test.forall_shrunk_default/2`** -- shrinking-aware property
  runner. Raises `{:property_failed_with_shrunk, value}` on the
  minimised counterexample. Runtime is `:cure_std_test`.

### Added -- Infrastructure

- `Cure.Telemetry` -- subscribes to every stage of
  `Cure.Pipeline.Events` and re-emits `[:cure, :pipeline, <stage>,
  <event_type>]` events through OTP's optional `:telemetry` library.
  Silent no-op when `:telemetry` is not on the load path.
- `Cure.Doctor` -- structured diagnostic (Elixir / OTP / Z3 /
  registry URL / telemetry / project / source health). Non-zero exit
  on any warning or error finding.
- `Cure.Fix` -- project-wide safe rewrites via `Cure.Fix.run/2`.
- `Cure.Cover` -- instrumentation harness around OTP's `:cover`;
  HTML report under `_build/cure/cover/`.

### Added -- Example project

- `examples/cure_brainloop/` -- the top-pick showcase from
  `stuff/ideas_for_cure_apps.md`. A toy expression-language
  interpreter with a REPL driven by a Cure FSM. Exercises ADTs,
  records, refinement types, protocols, effects, FSM callback mode,
  OTP interop, FFI, and the new `Std.Json` module in one coherent
  codebase. Ships with an ExUnit suite covering lexer, parser,
  evaluator, and environment semantics.

### Added -- Error catalog

Five new codes `E038` -- `E042`:
- `E038 Registry Fetch Failed`
- `E039 Registry Hash Mismatch`
- `E040 Registry Package Not Found`
- `E041 Registry Signature Invalid`
- `E042 Transparency Log Unreachable`

### Added -- Documentation

- `docs/PACKAGE_REGISTRY.md` rewritten from a v0.17.0-era design
  document into the authoritative shipped contract.
- `docs/PUBLISHING.md` -- end-to-end walkthrough for publishing a
  Cure package, including Hex cross-publishing and strict
  transparency-verification mode.

### Changed

- `mix.exs` version bumped to `0.23.0`. `:telemetry, "~> 1.3"`
  declared as an optional dependency. `:inets`, `:ssl`, `:crypto`,
  `:public_key` listed as `extra_applications` so the registry and
  signing code work out of the box.
- `Cure.toml` dependency parser recognises three forms:
  `name = { path = "..." }`, `name = { git = "...", tag = "..." }`,
  and the new bare `name = "<constraint>"` for registry deps.
- `cure deps` prefers the lockfile path when every constraint is
  still satisfied by the locked versions; otherwise falls back to
  fresh resolution and rewrites `Cure.lock`.

### Tests

- New test modules under `test/cure/project/`: `json_test.exs`,
  `lock_test.exs`, `signing_test.exs`, `transparency_test.exs`,
  `registry_test.exs`.
- New `test/cure/doctor_test.exs`, `test/cure/fix_test.exs`,
  `test/cure/telemetry_test.exs`.
- New `test/cure/stdlib/cure_std_json_test.exs`,
  `cure_std_gen_test.exs`, `cure_std_test_test.exs`.
- `examples/cure_brainloop/test/cure_brainloop_test.exs` covers the
  interpreter end-to-end.

## [0.22.0] -- Loose Ends

v0.22.0 closes three language-surface gaps that the v0.20.0 / v0.21.0
work scaffolded but deliberately left open, and elevates the v0.21.0
"Unreleased" first-class FSM overhaul into a shipped release. Lambdas
gain explicit multi-statement body shapes that work inside argument
lists, binary comprehension generators land (`for <<b <- buf>>`), and
trailing `rest::binary` segments now carry a `byte_size`-based
refinement so subsequent binary patterns type-check without having to
re-assert every invariant.

### Added -- Multi-statement lambda bodies

- `Cure.Compiler.Parser.parse_lambda_body/2` routes the body through
  a new `parse_lambda_block_body/2` dispatcher with four shapes:
  indented block (unchanged from v0.19.0), single expression
  (unchanged), brace-delimited `fn (x) -> { s1; s2; final }`, and
  `end`-terminated `fn (x) -> s1; s2; final; end`. The brace and end
  forms work inside argument positions where the lexer suppresses
  newlines and `:indent`/`:dedent` are never emitted.
- Both new forms compile to the same `{:block, meta, exprs}` AST
  node the indented form produces; `:block_shape` meta keys
  (`:brace` or `:end`) let the Printer and algebra formatter
  round-trip the author's chosen shape.
- `end` is now a reserved keyword (previously unused in `.cure`
  source). The lexer's `@keywords` list grows by one.
- `E035 Lambda Block Unterminated` error-catalog entry for an
  unclosed `{` or missing `end` inside a lambda body.

### Added -- Binary comprehension generators

- `Cure.Compiler.Parser.parse_generator_or_filter/1` dispatches on
  `:binary_open` and delegates to a new `parse_binary_generator/1`
  path. The resulting AST is `{:binary_generator, meta, [pattern,
  source]}` where `pattern` is the v0.21.0 `{:literal, [subtype:
  :bytes], segments}` shape and the segments are parsed at BP 42 so
  the trailing `<-` of the generator is not mis-tokenised as a
  less-than comparison inside `<<...>>`.
- `Cure.Compiler.Codegen.compile_comprehension/3` lowers
  `:binary_generator` qualifiers to Erlang's `b_generate` form
  inside the existing `:lc` comprehension so mixed qualifier lists
  still compile uniformly.
- `Cure.Types.Checker.do_infer/2` on `:comprehension` now binds
  every qualifier's pattern variables via `bind_pattern_vars/3` so
  the comprehension body type-checks with the generator variables
  in scope.
- `E036 Binary Comprehension Source Not Bitstring` error-catalog
  entry.

### Added -- `byte_size` arithmetic refinements

- `Cure.SMT.Translator` speaks `byte_size/1` as an uninterpreted
  `(Int) -> Int` function. Queries that reference `byte_size`
  prepend `(declare-fun byte_size (Int) Int)` and switch to the
  `QF_UFLIA` logic automatically.
- `Cure.Types.PatternRefinement.narrow/2` rewrites its binary-
  segment branch. Trailing `rest::binary` (`::bytes`, `::bitstring`,
  `::bits`) tails receive a refinement whose predicate captures
  `byte_size(__value__) == byte_size(__scrutinee__) - sum_of_preceding`,
  where the sum is the byte-aligned count of preceding segments. When
  any preceding segment's size cannot be linearised, the tail stays
  bound to plain `:bitstring` and the pipeline emits a
  `:refinement_ignored` event under code `E037`.
- `E037 Binary Segment Size Non-Linear` error-catalog entry.

### Added -- First-class FSM handling
- `Cure.FSM.State` -- the canonical runtime state record carried by
  every callback-mode FSM. A single struct with three fields:
  `:caller` (pid notified by lifecycle hooks), `:meta` (FSM-private
  bookkeeping), and `:payload` (user-visible domain value). Exposes
  `from_init/1`, `merge/2`, `notify/2`, `notify_self/1`, and the
  process-dictionary helpers `register_self/1` and `current/0`.
- Callback-mode FSMs generated by `Cure.FSM.Compiler` now store a
  `%Cure.FSM.State{}` as their primary state. The `start_link/1` entry
  point accepts three init shapes: a pre-built struct, a keyword list
  or map with `:caller`/`:meta`/`:payload` keys, or any bare value
  (treated as the initial `:payload` for backward compatibility).
- `on_transition` clauses now receive the struct as their 4th argument
  (`(current_state, event, event_payload, %FsmState{}) -> ...`) and
  may return either a full struct, a partial map containing
  `:payload` / `:meta` keys (merged into the current struct), or any
  bare value (interpreted as the new payload). The `:__same__` return
  path is unchanged.
- `on_enter`, `on_exit`, `on_failure`, `on_timer` receive the struct
  too.
- Two new lifecycle blocks: `on_start` (invoked inside `init/1`; may
  return `:ok`, `{:ok, full_or_partial_state}`) and `on_stop` (invoked
  from `terminate/2`).
- Three new `fsm` annotations:
  - `@initial :state_name` -- override the initial state.
  - `@notify_transitions` -- after every successful transition, send
    `{:cure_fsm, pid, {:transition, from, event, to, payload}}` to the
    caller.
  - `@auto_caller` -- when `:caller` is not explicitly provided, fall
    back to the spawning process registered via
    `:cure_fsm_spawner` in the FSM's process dictionary.
- Event payloads are a first-class concept: generated callback-mode
  FSMs expose `send_event/3` that wraps the event + payload into the
  `{:event, event, payload}` tuple already expected by `handle_cast`.
  `Cure.FSM.Runtime.send_event/3` and `Cure.FSM.Builtins.fsm_send_with/3`
  surface the same.
- `Std.Fsm` (`lib/std/fsm.cure`) grows `spawn_with_payload/2`,
  `spawn_with/2`, `send_with/3`, `full_state/1`, `notify/1`, and
  `caller/1` for full caller/meta/payload control from Cure.
- Inside any lifecycle hook body, a bare `notify(msg)` call reaches
  the FSM's `:caller` (implemented as a private helper in the
  generated module, resolving to `Cure.FSM.State.notify_self/1`).
- `Cure.FSM.Runtime.spawn_fsm/2` accepts `:caller`, `:meta`,
  `:payload`, `:init`, and the legacy `:data`. By default the
  spawning process is installed as the FSM's caller, so notifications
  reach the expected pid without ceremony.
- `Cure.FSM.Runtime.get_fsm_state/1` and the generated FSM module's
  `get_fsm_state/1` expose the full struct (not just the payload).
- `Cure.FSM.Runtime.send_event/2,3` routes through the target FSM
  module's own `send_event/2,3` when available, so simple-mode
  (`gen_statem`) FSMs continue to receive bare event atoms, while
  callback-mode FSMs receive the `{:event, event, payload}` tuple.

### Changed -- cure_turnstile example
- `examples/cure_turnstile/cure_src/turnstile.cure` now owns every bit
  of state (coin count in `:payload`, passage count in `:meta`) and
  opts into `@notify_transitions`. The Elixir wrapper
  (`lib/cure_turnstile.ex`) no longer wraps a host GenServer: it just
  calls `Runtime.spawn_fsm`, forwards events, and exposes a `stats/1`
  helper that reads the `%FsmState{}` struct.

### Added -- Tests
- `test/cure/fsm/fsm_first_class_test.exs` -- 21 tests covering the
  struct helpers, the three `start_link/1` init shapes, `send_event/3`
  with payload, `@notify_transitions`, `on_start`, and
  `Cure.FSM.Runtime.spawn_fsm` option mapping.
- Turnstile test suite updated for the struct-backed state and
  extended with a `@notify_transitions` receive assertion.

### Notes on backward compatibility
Legacy callback-mode FSMs that accessed the 4th argument as a bare
data term continue to compile -- the return-value contract still
accepts bare values, which are interpreted as the new payload with
`:caller` and `:meta` left untouched. However, any code that reached
into the handler's 4th argument directly (e.g. `data + 1`) must now
destructure the struct (`%{payload: n}` -- map pattern against the
struct works because structs are maps) to read the underlying payload.
Simple-mode (`gen_statem`) FSMs are entirely unchanged.

`end` is a new reserved keyword. No `.cure` file in the stdlib or
examples uses `end` as an identifier, but third-party code that
does will need to rename the binding.

### Numbers

- 1114 tests pass (up from 1078; 3 doctests + 1111 tests);
  `mix credo --strict`: 0 issues across 142 source files;
  `mix cure.check.stdlib`: 25/25; `mix cure.check.examples`:
  44/44 (up from 40/40 -- 4 new example files:
  `lambda_block.cure`, `binary_comprehension.cure`,
  `byte_size_refinement.cure`, and the first-class FSM example).

### Deferred to v0.23.0

- Remote package-registry index service, publication signing, and
  Hex.pm cross-publishing -- the `Cure.Project.Registry` HTTP
  client, Ed25519 archive signing, and `cure publish --hex`
  export path remain rescheduled for v0.23.0.

---
## [0.21.0] -- Through the Segments

v0.21.0 turns the v0.20.0 AST scaffolding into user-visible features
and clears three language gaps that surfaced during the v0.20.0
cycle. The headline is full Erlang-style destructuring of binaries
in `match`, multi-clause function heads, and `let` bindings, with a
dedicated exhaustiveness pass and the corresponding `E031`
diagnostic. ADT constructor payloads now accept function arrows,
`type` ADT declarations parse multi-line, `let` bindings admit deep
destructuring, the algebra pretty-printer is promoted to be the
default formatter, and three new `@derive` targets (Functor,
Monoid, JSON) land on top of the existing Show/Eq/Ord trio.

### Added -- Binary destructuring

- `Cure.Types.Checker.bind_pattern_vars/3` grows a `:bin_segment`
  clause. Every `<<...>>` pattern in `match` arms, multi-clause
  function heads, and `let` bindings now introduces its inner
  variables with the type implied by the segment specifier:
  `integer`/`size(n)` -> `Int`, `float` -> `Float`,
  `utf8`/`utf16`/`utf32` -> `Char`,
  `binary`/`bytes`/`bitstring`/`bits` -> `Bitstring`.
- `Cure.Types.PatternChecker.check_binary_exhaustiveness/2` --
  dedicated Maranget-lite coverage analysis over a sequence of
  binary-pattern arms. A top-level wildcard, or the combination of
  an empty-binary arm and an open-ended tail arm, covers the
  scrutinee; otherwise a concrete witness (`"<<>>"` or
  `"<<_, _rest::binary>>"`) is reported under code `E031`.
- `Cure.Types.PatternRefinement.narrow/2` grows a binary-literal
  branch that narrows the scrutinee type through the segments and
  returns the variable bindings separately.
- `E031` Binary Pattern Not Exhaustive error-catalog entry with
  example and fix guidance.

### Added -- Let destructuring

- `let` bindings reuse the v0.18.0 deep-destructuring engine.
  `let Ok(x) = expr`, `let %[a, b] = pair`, `let [h | t] = xs`,
  `let Point{x, y} = p`, and `let <<tag, _::binary>> = buf` all
  bind the right variables with the right narrowed types.
- Non-exhaustive `let` patterns emit code `E034` as a warning; the
  binding still compiles, and Erlang's `=` raises at runtime on a
  failed match. Setting `partial: true` on the assignment metadata
  suppresses the warning.
- `E034` Let Pattern Not Exhaustive error-catalog entry.

### Added -- Multi-line `type` ADT declarations

- `parse_type_def/1`, `parse_type_variant/1`, and
  `parse_more_variants/1` accept the canonical multi-line ADT
  layout with leading `|` on every continuation line, or with the
  first variant on the same line as `=` and subsequent variants
  marked with `|`. An optional wrapping `:indent`/`:dedent` pair
  emitted by the lexer is absorbed by the type-def recogniser.
- `E033` Multi-line Type Layout Invalid error-catalog entry.

### Added -- ADT function-type payloads

- Validated: constructor payloads accept arbitrary type
  expressions including function arrows
  (`type Callback = On(Int -> Int) | Off` and
  `type Transform = Morph((Int, Int) -> Int) | Id`). Function-typed
  payloads compile to first-class functions and are callable from
  inside match arms.
- `E032` Function Type Payload Invalid error-catalog entry reserved
  for the case where a variant payload is not a resolvable type
  expression.

### Added -- `@derive(Functor, Monoid, JSON)`

- `Cure.Types.Derive.derive/3` gains three new targets:
  - `:functor` emits `fmap(x, f)` that applies `f` to every field.
    Intended for single-parameter records; works on any record.
  - `:monoid` emits `combine(a, b)` that pairwise combines every
    field with the `<>` operator. Users supply `empty/0`
    separately; the derivation does not guess a neutral element.
  - `:json` emits `to_json(x)` that renders a record as a JSON
    object string with field names as JSON keys. `from_json/1`
    is reserved for a future release.
- `can_derive?/1` extended accordingly.

### Added -- Algebra formatter is the default

- `cure fmt` now runs the Wadler/`Inspect.Algebra`-style pretty
  printer from v0.20.0 by default. The legacy byte-level formatter
  remains available via `cure fmt --safe`. `cure fmt --algebra`
  stays as a synonym for the default. `cure fmt --check` routes
  through the same algebra formatter so CI agrees with interactive
  use.

### Added -- Multi-clause parameter destructuring

- `Cure.Types.Checker.check_multi_clause/7` routes every clause
  parameter through `bind_pattern_vars/3` instead of only binding
  bare variables. ADT constructors, tuples, cons patterns, record
  patterns, and binary patterns in function heads now introduce
  their inner variables for the clause body.

### Added -- Std.Access (carried from 0.20.x)

- New `Std.Access` stdlib module implementing an Elixir-style
  `Access` behaviour for Cure. Self-hosted under
  `lib/std/access.cure` and dispatched through the existing
  `proto`/`impl` machinery.
- Core protocol `proto Access(C)` with callbacks `fetch/2`,
  `get_and_update/3`, and `pop/2`. Implementations are provided for
  `Map` (which also covers records, since records compile to maps
  with a `__struct__` discriminator) and for `List` interpreted as
  a keyword-style list of `%[key, value]` pairs. Popping from a
  map that carries a `:__struct__` key raises
  `:struct_pop_not_allowed`, matching Elixir's struct semantics.
- Direct helpers: `fetch/2`, `fetch_bang/2` (raises `:key_error`),
  `get/3` (with default), `get_and_update/3`, `pop/2`.
- Composable lens ADT `Accessor` with factories `key/1`,
  `key_default/2`, `key_bang/1`, `elem_at/1`, `at/1`, `all/0`,
  `filter/1`.
- Nested traversal helpers: `fetch_in/2`, `get_in/2`, `put_in/3`,
  `update_in/3`, `get_and_update_in/3`, `pop_in/2`, accepting a
  `List(Accessor)` path.
- `Cure.Stdlib.Preload` updated to load `Cure.Std.Access` alongside
  the rest of the stdlib beams.

### Added -- Examples

- `examples/binary_destructuring.cure`, `examples/adt_fn_payload.cure`,
  `examples/multi_line_adt.cure`, `examples/let_destructuring.cure`,
  `examples/json_derive.cure`.

### Added -- Docs

- `docs/BINARIES.md` -- authoritative binary pattern reference.
- `docs/LANGUAGE_SPEC.md` updates: multi-line ADT layout, ADT
  function-type payloads, `let` destructuring, binary patterns.
- `docs/TUTORIAL.md` -- new Chapter 11 "Binary parsing"; FSMs
  renumbered to Chapter 12.

### Numbers

- 1078 tests pass (up from 1050); `mix credo --strict`: 0 issues
  across 137 source files; `mix cure.check.stdlib`: 25/25;
  `mix cure.check.examples`: 40/40.

### Deferred to v0.22.0

- Multi-statement lambda bodies -- brace-delimited
  (`fn (x) -> { stmt1; stmt2; final }`) and `end`-terminated block
  forms for anonymous functions embedded in argument lists where
  the existing indented-block form is not usable.
- Binary comprehension generators (`for <<b <- buf>>`) -- the
  parser currently mis-tokenises `<-` inside `<<...>>` as a
  less-than comparison; a dedicated binary-generator path in
  `parse_generator_or_filter/1` will unlock this shape.
- Full byte-size refinement propagation through `rest::binary`
  tail segments -- v0.21.0 binds `rest` to plain `Bitstring`;
  v0.22.0 will emit
  `byte_size(rest) == byte_size(scrutinee) - sum_of_preceding_sizes`
  once the SMT translator grows the arithmetic support.

### Deferred to v0.23.0

- Remote package-registry index service, publication signing, and
  Hex.pm cross-publishing -- the `Cure.Project.Registry` HTTP
  client, Ed25519 archive signing, and `cure publish --hex`
  export path are rescheduled to v0.23.0 so that v0.22.0 can
  focus on closing out the lambda / binary language-surface work.

---

## [0.20.0] -- The Shape of Things

v0.20.0 is the AST-polish release. Plain `#` comments are now
first-class nodes in the tree, binary literals and patterns gain the
full Elixir-style segment grammar (`<<x::utf8, rest::binary>>`), a
Wadler/Inspect.Algebra-style pretty-printer replaces the historical
byte-level formatter in `--algebra` mode, and pattern narrowing can
expose disjoint-tag and literal-equality witnesses through
`Cure.Types.PatternRefinement`.

### Added -- Plain comment nodes

- `Cure.Compiler.Lexer.tokenize/2` gains a `preserve_comments: true`
  option. When set, plain `#` comments emit `:line_comment` tokens
  instead of being discarded; doc comments (`##`, `###`) continue to
  be preserved regardless.
- `Cure.Compiler.Parser` threads `:line_comment` tokens into the AST
  as `{:comment, [line:, col:], text}` nodes in top-level programs,
  container bodies, and block bodies. Indented comment-only lines
  that precede a block's `:indent` token are rerouted inside the
  block body so they attach to the surrounding scope.
- `Cure.Compiler.Codegen` and `Cure.Types.Checker` silently skip
  comment nodes so preserving them has no effect on compilation or
  type checking.

### Added -- Full bitstring segments

- `:colon_colon` lexer token for `::`, distinct from `:colon` (type
  ascription) and `:atom` (symbol literals).
- `Cure.Compiler.Parser.parse_binary_literal/1` now wraps every
  element of `<<...>>` in a `{:bin_segment, meta, [value]}` node.
  The meta carries normalised specifier keys: `:type` (`:integer`,
  `:float`, `:bits`, `:bitstring`, `:bytes`, `:binary`, `:utf8`,
  `:utf16`, `:utf32`), `:signedness` (`:signed`/`:unsigned`),
  `:endianness` (`:big`/`:little`/`:native`), `:size` (an AST node),
  and `:unit` (integer). Specifiers chain with `-`
  (`::binary-size(n)`); bare integers are shorthand for `size(n)`.
- `Cure.Compiler.Codegen` and `Cure.Compiler.PatternCompiler` emit
  full Erlang `:bin_element` forms with the correct size/type/unit/
  sign/endian tuples from the segment AST.
- `Cure.Compiler.Printer` round-trips segment AST back into surface
  syntax.

### Added -- Algebra formatter

- `Cure.Compiler.Algebra` -- an `Inspect.Algebra`-style pretty-printing
  document module with `empty`, `concat`, `nest`, `break`, `line`,
  `group`, `string`, `space`, and a `format/2` best-fit layout.
- `Cure.Compiler.AlgebraFormatter` -- AST-to-document renderer that
  walks top-level programs, containers, and blocks, and delegates
  per-node rendering to `Cure.Compiler.Printer`. Standalone
  `{:comment, ...}` nodes round-trip as `# <text>` lines; sequences
  are separated by blank lines.
- `Cure.Compiler.Formatter.format_algebra/2` runs the algebra
  formatter with round-trip verification: the result must re-parse
  to an AST structurally equal to the input (modulo comment
  placement and position metadata); otherwise the original source is
  returned unchanged.
- `cure fmt --algebra` opt-in CLI flag. The existing byte-level safe
  formatter remains the default for v0.20.0 and will be promoted to
  `--algebra` as the default in v0.21.0.

### Added -- Structural refinement narrowing

- `Cure.Types.PatternRefinement` -- `narrow/2` returns
  `{bindings, narrowed_scrutinee}` for any pattern against any
  scrutinee type. Literal sub-patterns produce refinement types
  (`{x: Int | x == 0}` for `0`); constructor patterns (`Ok(v)`,
  `Error(e)`) and map patterns with `kind: :tag` narrow the
  scrutinee to `{:variant, tag, args}`. Integrates with the existing
  `Cure.Types.Refinement` SMT representation.

### Changed

- `Cure.Compiler.Formatter` ships `format_algebra/2` alongside the
  existing safe `format/2`; neither replaces the other in v0.20.0.
- `Cure.Compiler.Printer.bytes_to_string/2` handles both segment AST
  and legacy flat-list bytes representations.
- `Cure.Types.Checker.do_infer` skips `{:comment, ...}` nodes and
  reports `:unit` for them.

---

## [0.19.0] -- Bring the Furniture

The v0.18.0 release deliberately stayed laser-focused on deep
destructuring. v0.19.0 brings the previously-deferred "furniture"
home: proof containers, `assert_type`, record field defaults,
`@derive(Show, Eq, Ord)` wiring, property-based testing, a lazy
iterator protocol, the first half of the package registry, mutual
recursion totality, and multi-head cons patterns.

### Added -- Language
- `proof` containers (new keyword) -- `proof Name.Path` compiles to a
  regular BEAM module but the type checker requires every binding to
  return `Eq(T, a, b)` or a refinement witness. Error code `E026`.
- `assert_type expr : T` -- compile-time type assertion that vanishes
  at runtime; errors surface as `E027`.
- Record field defaults: `rec Person\n  name: String = ""\n  age: Int = 0`.
  Construction merges declared defaults with user-supplied fields.
  Default type mismatches emit `E028`.
- `@derive(Show, Eq, Ord)` on `rec` -- wires `Cure.Types.Derive` end
  to end; synthesised functions are plain exports usable from any
  caller.
- Multi-head cons patterns: `[a, b | rest]` and deeper now parse,
  desugaring to right-associated cons cells.

### Added -- Standard library
- **`Std.Proof`** -- reflexivity-based laws (`plus_zero`, `zero_plus`,
  `plus_comm`, `append_nil`, `map_id`).
- **`Std.Gen`** -- tiny stateless generator API (`int_in/2`, `bool/0`,
  `one_of/2`, `list_of_int/3`, `list_int/3`).
- **`Std.Iter`** -- lazy iterator protocol; constructors `empty/0`,
  `from_list/1`, `range/2`; consumers `fold/3`, `take/2`, `to_list/1`.
- **`Std.Test.forall/3`** and **`Std.Test.forall_default/2`** --
  property-based runner backed by `Std.Gen`.

### Added -- Totality
- `Cure.Types.Totality.check_mutual/1` -- Tarjan SCC over a module's
  call graph. Non-trivial cycles are reported as `:ok` (structural
  decrease proved) or `:suspect` (`E029` for `@total true` callers).

### Added -- Packaging
- `Cure.Project.Version` -- SemVer + constraint parser (`~>`, `>=`,
  `<=`, `<`, `>`, `==`), compound constraints joined by `and`.
  MAJOR.MINOR is accepted as shorthand for MAJOR.MINOR.0.
- `Cure.Project.Resolver` -- deterministic backtracking resolver over
  a local registry. Conflicts surface as `E030`.

### Added -- Error catalog
- `E026` Proof Shape Mismatch.
- `E027` `assert_type` Failed.
- `E028` Record Default Type Mismatch.
- `E029` Mutual Recursion Not Structural.
- `E030` Package Version Conflict.

### Added -- Examples and docs
- `examples/defaults.cure`, `examples/derived_show.cure`,
  `examples/proof_laws.cure`, `examples/lazy_iter.cure`.
- `docs/PROOFS.md` -- proof containers + `assert_type` reference.

### Changed
- `Cure.Types.Type.subtype?` accepts `:atom` as an inhabitant of any
  `Eq(...)` type (proof atoms are erased at runtime as `:cure_refl`).
- `Cure.Compiler.Codegen` gains a per-module `records` registry plus
  a `@derive` expansion pass that runs before signature collection.
- Parser: `proof` added to the keyword list; `@derive(...)` decorators
  now attach to record containers; multi-head cons desugars in
  `parse_list_or_comprehension/1`.
- `Cure.Stdlib.Preload` preloads `Std.Match`, `Std.Proof`, `Std.Gen`,
  `Std.Iter`.

---

## [0.18.0] -- Deep Destructuring

`match` and `let` grow up. Patterns can now destructure arbitrary
nesting across tuples, lists (cons and fixed), maps, records, and ADT
constructors -- any combination, any depth. Along the way the pattern
engine gained a pin operator (`^x`), repeated-variable equality
guards, record field-punning shorthand, and a nested-exhaustiveness
analyser.

### Added -- Pattern engine

- `Cure.Compiler.PatternCompiler` -- a dedicated pattern-to-Erlang
  translator extracted from the old in-place `compile_pattern` in
  `Cure.Compiler.Codegen`. Every pattern shape recurses through this
  module rather than bottoming out at expression codegen.
- Map patterns now use `map_field_exact` (`K := V`) instead of the
  (wrong) `map_field_assoc` (`K => V`); matching a map pattern now
  actually matches the subject instead of silently succeeding.
- Record patterns: `Point{x: a, y: b}` in pattern position compiles to
  a map pattern with an exact `__struct__ := :point` tag and per-field
  exact matches. Unmentioned fields are open-matched.
- Record field punning: `Point{x, y}` is shorthand for
  `Point{x: x, y: y}`, both in patterns and in constructions.
- ADT constructor patterns and cons patterns recurse correctly through
  the new engine; `[Ok(x) | rest]` now binds `x`.
- Pin operator `^x` in pattern position compares against a
  previously-bound value by emitting a synthetic equality guard.
- Repeated variable occurrences in the same pattern emit synthetic
  equality guards too (`%[x, x]` matches only when both slots agree).

### Added -- Type checker

- `Cure.Types.Checker.bind_pattern_vars/3` rewritten for deep
  recursion. Tuple patterns narrow element-by-element from the
  scrutinee tuple type; map patterns narrow via the record schema
  (when the scrutinee is a record) or the map value type; record
  patterns resolve per-field via `Cure.Types.Env.lookup_type/2`.
- Nested exhaustiveness pass in `Cure.Types.PatternChecker.check_nested/2`
  -- a Maranget-style column walker that emits concrete missing
  witnesses (`%[Error(_)]`, etc.) for tuple-of-ADT scrutinees. The
  old flat classifier remains as a fast-path.
- New error codes `E021` -- `E025`: unknown record field in pattern,
  record pattern field type mismatch, non-literal map pattern key,
  unbound pin variable, non-exhaustive nested match.

### Added -- Parser

- `^` lexed as `:caret` and parsed as the pin prefix operator,
  producing `{:pin, meta, [inner]}`.
- Field-punning in record patterns and map literals: a bare
  identifier at a key position followed by `,` or `}` now desugars
  to `name: name`.

### Added -- Standard library

- `Std.Match` -- new module with destructuring helpers
  (`unpack_pair/1`, `fst/1`, `snd/1`, `head_tail/2`, `uncons/1`,
  `first_two/2`, `unwrap_ok/2`, `unwrap_some/2`); every function
  exercises the new pattern engine.
- `Std.List.uncons/1` and `Std.List.split_first/2` added using cons
  destructuring.

### Added -- Examples

- `examples/destructuring.cure` -- end-to-end showcase of nested
  tuples, maps, records, cons, ADT constructors, and the pin operator.
- `examples/json_tree.cure` -- small JSON-like interpreter driven
  entirely by nested destructuring.
- `examples/pattern_guards.cure` extended with record patterns,
  field-punning, and nested ADT destructuring.

### Added -- Documentation

- `docs/PATTERNS.md` -- authoritative pattern matching reference with
  Cure surface syntax, Erlang abstract-form mapping, and binding
  semantics.
- `docs/LANGUAGE_SPEC.md` pattern-matching section rewritten from a
  12-line stub to a full reference.
- `docs/TUTORIAL.md` -- new Chapter 4 "Destructuring in `match`" and
  renumbering of later chapters.

### Changed

- `Cure.Compiler.Codegen` structure gains `:pattern_guards` and
  `:pattern_dup_counter` fields used by `PatternCompiler` to
  accumulate synthetic guards.
- `Cure.Compiler.Formatter` (v0.17.0) -- a source-preserving
  formatter that normalises line endings, strips trailing whitespace,
  expands leading tabs into two spaces, collapses runs of blank lines
  to a single blank line, and canonicalises operator spacing.
  Operates directly on the source buffer rather than re-printing from
  the AST, so plain `#` comments, string/regex/char literals, and doc
  comments are preserved byte-for-byte. Every rewrite is
  round-trip-validated against the original AST before being returned,
  and the formatter degrades to the unchanged buffer on any mismatch
  or on unparseable input.
- `cure fmt --check` -- exits non-zero if any file would be
  reformatted, suitable for CI.
- `cure fmt --aggressive` / `--ast` -- opt-in access to the
  destructive AST pretty printer.
- `Cure.LSP.Server` advertises `documentFormattingProvider: true`
  again; the handler delegates to `Cure.Compiler.Formatter`.

### Deferred to v0.19.0

The original v0.18.0 "Bring the Furniture" items (`proof` containers,
`assert_type`, record defaults, `@derive`, property-based testing,
`Std.Iter`, package registry first half, mutual-recursion totality)
are moved to v0.19.0. The pin operator remains gated behind
`--experimental-pin` in v0.18.0 and is promoted to default in v0.19.0
once real-world feedback is in.

---

## [0.17.0] -- Proofs & Polish: Toward Idris

The dependent-typing core grows up and the everyday UX catches up.
Three themes land together: dependent-type maturation, friction-free
UX, and ecosystem groundwork.

### Added -- Dependent-type maturation (Theme A)
- `Cure.Types.Sigma` -- dependent pairs; `Sigma(name: T1, T2)` surface
  syntax, subtyping rules, `Type.resolve/1` integration.
- `Cure.Types.Pi` -- dependent function types with `:explicit`,
  `:implicit`, `:erased` parameter modes and an AST-based return type.
- `Cure.Types.Reduce` -- terminating normaliser for type-level
  arithmetic, booleans, comparisons, and pair projection.
- `Cure.Types.Equality` -- propositional equality (`Eq(T, a, b)`),
  `refl` constructor, `rewrite` eliminator; runtime-erased via
  `:cure_refl`.
- `Cure.Types.Unify` -- first-order unification with occurs check for
  implicit-argument inference; `:unification_trace` pipeline event.
- `Cure.Types.Holes` -- `?name` and `??` placeholders with goal-type
  and local-context reporting via the `:hole_goal` event.
- `Cure.Types.Totality` -- coverage + structural-recursion analysis;
  `:total | :partial | :unknown` classification; `@total true` decorator.
- `Cure.Types.PathRefinement` -- path-sensitive refinement flow along
  `if`/`match` guards.
- `Std.Equal` -- equality combinators (`refl`, `sym`, `trans`, `cong`).
- `Std.Refine` -- `NonZero`, `Positive`, `Negative`, `NonNegative`,
  `Percentage`, `Probability`, and predicate helpers.

### Added -- Friction-free UX (Theme B)
- `Cure.REPL` -- multi-line input, `:t`, `:doc`, `:effects`, `:load`,
  `:reload`, `:use`, `:holes`, `:env`, `:reset`, `:fmt`, `:help`,
  `:quit`. History persisted to `~/.cure_history`.
- `Cure.Watch` -- `cure watch` recompiles, checks, or tests on every
  change with a 200 ms debounce.
- `Cure.LSP.Server` -- inlay hints, signature help, formatting,
  prepareRename / rename, code lenses, semantic tokens, workspace
  symbols.
- Error catalog codes `E011`-`E020` in `Cure.Compiler.Errors` covering
  implicit-argument failures, sigma destructuring, totality,
  unfilled holes, refinement counterexamples, dependent-type
  mismatches, equality proof mismatches, and doctests.
- `cure new <name> [--lib | --app | --fsm]` with three templates.
- `Cure.lock` lockfile; `cure deps update`, `cure deps tree`;
  git-based dependency resolution in `Cure.Project.resolve_git_dep/2`.
- `cure bench` -- benchmark runner for `bench/**/*.cure`.
- `cure test --filter PATTERN --doctests`.
- `Cure.Doc.Doctests` -- harvests `cure>` / `=>` doctests from `##`
  blocks and runs them.
- `docs/TUTORIAL.md` -- ten progressive chapters.
- `docs/DEPENDENT_TYPES.md` -- full guide for the new type-system
  features.

### Added -- Ecosystem groundwork (Theme C)
- MIT `LICENSE` file.
- Complete `mix.exs` `package` block for Hex publication, including
  docs extras.
- `vscode-cure/` -- TypeScript/LSP VS Code extension scaffold with
  TextMate grammar and language configuration.
- `docs/PACKAGE_REGISTRY.md` -- design document for the v0.18.0+
  package registry.

### Changed
- `Cure.CLI`: adds `watch`, `new`, `bench`, `deps update`, `deps tree`,
  `why`; extended OptionParser switches.
- `Cure.Project`: `scaffold/2` supersedes `init/1`; lockfile and
  git-dep support.
- `Cure.Types.Type`: recognises `Sigma`, `DPair`, `Eq`, `Pi` names in
  `resolve/1`; subtyping for sigma/eq/pi; `display/1` covers new
  shapes.

### Numbers
- ~9 new Elixir modules, ~9 new test files, ~150 new tests.
- 2 new `.cure` stdlib modules (total now 20).
- 6 new examples; 3 new docs.

---

## [0.16.0] -- Finitomata-Inspired FSM Rewrite

Complete rethinking of FSM handling. The FSM definition and transition logic
now coexist in the same `.cure` file via callback mode, inspired by
[Finitomata](https://hexdocs.pm/finitomata). Simple mode remains
backward-compatible.

### Added -- Dual-Mode FSM Compilation
- **Callback mode**: FSMs with an `on_transition` block compile to
  `GenServer`-based modules with embedded transition tables, user-defined
  `on_transition/4` dispatch, and lifecycle callbacks
- **Simple mode** (backward-compatible): `gen_statem` codegen now includes
  `transitions/0` and `allowed/2` introspection, hard event auto-fire via
  `next_event` actions, and soft event silent catch-all clauses
- `Cure.Compiler` pipeline handles both modes transparently

### Added -- Event Suffixes
- **Hard events** (`event!`): auto-fire when the FSM enters a state where
  the event is the sole outgoing transition. Compiler verifies this constraint.
- **Soft events** (`event?`): failed transitions are silently swallowed
  without logging or calling `on_failure`

### Added -- Lifecycle Callbacks
- `on_enter` -- called after entering a state
- `on_exit` -- called before leaving a state
- `on_failure` -- called when a normal (non-soft) transition fails
- `on_timer` -- called periodically when `@timer <ms>` is set

### Added -- FSM Callback Clause Syntax
- Parser: `(pat1, pat2, ...) -> body` clause syntax for FSM callbacks
- Lexer: `fsm_transition_depth` tracking for `!`/`?` identifier suffixes
- Parser: `@timer <ms>` annotation support
- Parser: `event_kind` classification (`:hard`, `:soft`, `:normal`)

### Added -- Verifier Enhancements
- Hard event validation: `!` events must be the sole outgoing event
- `on_transition` coverage warnings for ambiguous transitions
- Informational pipeline events for coverage analysis

### Added -- Introspection API
- `transitions/0` -- compiled transition table (both modes)
- `allowed/2` / `allowed?/2` -- check transition validity
- `responds?/2` -- check event availability from a state (callback mode)
- `Cure.FSM.Runtime.allowed?/3` and `responds?/3` delegation

### Changed -- LSP
- Symbols: FSM transitions as children with event suffix and kind labels;
  callback blocks and `@timer` as FSM children; detail shows compilation mode
- Hover: `on_transition` and lifecycle callbacks show signature documentation;
  hard/soft event patterns show explanatory hover text
- Completions: FSM callback names offered inside FSM blocks

### Changed -- MCP
- `analyze_fsm`: reports compilation mode, timer, event kinds with suffixes,
  and callback blocks with clause counts
- `syntax_help("fsm")`: documents both modes, event suffixes, lifecycle callbacks

### Changed -- Printer
- Event suffix output (`!`/`?`) in transition rendering
- Callback block rendering in FSM output
- `@timer` annotation rendering

### Changed -- Examples
- `cure_turnstile/` rewritten to use callback mode with `on_transition`

---

## [0.15.0] -- Developer Experience

Public API for parsing and printing Cure source, an effect system for tracking
side effects through the type system, HTML documentation generation, a code
formatter, and an interactive REPL.

### Added -- Public API
- `Cure.quote/2` -- parse Cure source into MetaAST 3-tuples
- `Cure.quoted_to_string/2` -- convert MetaAST back to Cure source (round-trip capable)
- Clean entry point for tooling, macros, and metaprogramming

### Added -- Effect System
- `Cure.Types.Effects` -- infer side effects from function bodies
- Effect kinds: `:io`, `:state`, `:exception`, `:spawn`, `:extern`
- Effect checking: declared effects validated against inferred effects
- `@extern` classification by target module (`:io` -> IO, `:ets` -> state, etc.)
- Pipeline event emission (`:effects_inferred`) for effect inference results
- Pure functions identified for aggressive optimization

### Added -- Source Printer
- `Cure.Compiler.Printer` -- full AST-to-source printer covering all Cure constructs
- Handles literals, operators, bindings, conditionals, pattern matching, collections,
  comprehensions, lambdas, function definitions, containers (mod/rec/enum/proto/impl/fsm),
  type annotations, decorators, imports, exception handling
- Round-trip verified: `quote -> print -> re-quote` produces equivalent AST

### Added -- Documentation Generator
- `Cure.Doc.Extractor` -- extract structured documentation from module ASTs
  (functions, protocols, types, effects, visibility, guards, clauses)
- `Cure.Doc.HTMLGenerator` -- static HTML docs with dark/light theme (system preference),
  per-module pages, function signature rendering, effect badges
- `cure doc [path|dir]` CLI command

### Added -- Code Formatter
- `cure fmt [path|dir]` -- format `.cure` source files via parse-then-print
- Consistent indentation and style across projects

### Added -- Interactive REPL
- `cure repl` -- evaluate Cure expressions interactively
- Wraps input in temporary modules, compiles and executes on the fly

### Added -- Compiler Refactoring
- `Cure.Compiler.Token` -- extracted Token struct with type, value, line, col
- `Cure.Compiler.Parser.Precedence` -- extracted Pratt parser binding power table
  with operator category and symbol lookup

### Added -- Stdlib
- `Std.Test` (5 fns) -- assert, assert_eq, assert_ne, assert_gt, assert_lt
- Total: 18 stdlib modules

### Added -- Examples
- `dependent_types.cure` -- refinement types and guarded functions (12 examples total)

---

## [0.14.0] -- Real-World Readiness

A language is real-world ready when programs can have dependencies, protocols
work across module boundaries, and tests can be written in the language itself.

### Added -- Package Management (Phase 1)
- `Cure.Project` -- Cure.toml project file parsing (minimal TOML subset)
- `Cure.Project.resolve_deps/1` -- compile path-based dependencies, add to code path
- `Cure.Project.init/1` -- scaffold new projects with Cure.toml, lib/, test/
- `Cure.Project.compiler_opts/1` -- read compiler options from project config
- `cure init <name>` CLI command
- `cure deps` CLI command

### Added -- Cross-Module Protocol Dispatch (Phase 5)
- `Cure.Types.ProtocolRegistry` -- ETS-backed global protocol implementation registry
- `register_impl/4`, `lookup_impl/3`, `has_impl?/2`, `list_impls/1` APIs
- `list_impls_by_method/1` -- cross-protocol method lookup
- Started automatically in `Cure.Application`
- Used by codegen for cross-module protocol dispatch

### Added -- Testing Infrastructure (Phase 6)
- `cure test` CLI command -- compile and run `.cure` test files from test/
- Discovers functions starting with `test`, reports pass/fail counts
- `Std.Test` stdlib module -- assert, assert_eq, assert_ne, assert_gt, assert_lt

---

## [0.13.0] -- Depth Over Breadth

Deepened every subsystem from "working foundation" to "production ready."
Closed remaining gaps with the legacy Erlang implementation (~17,000 lines
ported, primarily the type optimizer and 5 LSP modules).

### Added -- Dependent Type Verification (Phase 1)
- Constrained function signatures stored in type env
- Call-site verification via SMT (`Cure.SMT.Solver.prove_implication/4`)
- Counterexample extraction from Z3 models via `Cure.SMT.Parser.parse_model/1`
- Type-level arithmetic in return types (`Vector(T, m + n)`)
- Value parameter parsing: `fn f(v: Vector(T, n: Nat))`
- `Std.Vector` stdlib module -- length-indexed vectors using dependent types

### Added -- Cross-Module Protocol Registry (Phase 2)
- ETS-backed global protocol registry started in `Cure.Application`
- Implementations registered during codegen, discovered at compile time
- `has_impl?` / `lookup_impl` APIs for protocol resolution
- `where Show(T)` constraint validation at call sites
- Cross-module `@derive(Show)` wired into codegen pipeline

### Added -- LSP Production Features (Phase 3)
- `textDocument/definition` with source location tracking
- Type holes: `_` in type annotations inferred and reported as LSP hint diagnostics
- Code actions: add missing match arms, add missing imports, typo correction
- Incremental compilation: AST caching per document URI + version
- Debounced diagnostic publication
- SMT feedback: refinement type info on hover, inline counterexamples

### Added -- Experimental Optimizer (Phase 4)
- Function inlining (small pure functions, recursion-safe)
- Guard simplification (algebraic rules, clause merging, redundancy elimination)
- Pattern-aware SMT encoding for precise exhaustiveness checking
- Deep pipe chain optimizer (Result propagation, Ok wrap/unwrap elimination)
- 5 optimizer passes: inline, constant_fold, dead_code, pipe_inline, guard_simplify

### Added -- FSM Actions & Monitoring (Phase 5)
- Transition actions: `Red --timer--> Green do count = count + 1`
- Guard codegen on transitions: `Red --timer when count > 0--> Green`
- Supervisor-compatible FSM processes with health check API
- Automatic restart tracking (last event time, transition count, error count)

### Added -- Error Reporting (Phase 6)
- CLI uses `format_with_source` for source-annotated errors with caret pointing
- Error catalog with codes E001-E005
- `cure explain E001` command with detailed explanations and examples
- "Did you mean?" suggestions wired into LSP code action quick fixes
- ANSI color output with TTY detection

### Added -- Stdlib Completion (Phase 7)
- `Std.Map` (14 fns) -- put, get, delete, merge, keys, values
- `Std.Set` (11 fns) -- add, remove, member, union, intersection
- `Std.Option` (10 fns) -- separate Option module from Std.Core
- `Std.Functor` (1 fn) -- functor protocol (map over any container)
- Total: 17 stdlib modules, ~200 functions

---

## [0.12.0] -- The Complete Rewrite

Completed the full rewrite from Erlang to Elixir, reimplementing all 12
phases of the original roadmap plus 8 additional phases of advanced features.

### Added -- Import Resolution (Phase A)
- `collect_imports/2` extracts module atoms from `use` declarations
- `resolve_import/3` checks imported modules for matching exports at compile time
- `collect_local_fn_names/1` ensures local functions take priority over imports
- Supports `use Std.List`, `use Std.{List, Core}`

### Added -- Dependent Types (Phase B)
- `Cure.Types.Dependent` -- dependent type representation with value parameters
- Type-level expression substitution
- Verification condition generation for SMT
- Compatibility checking

### Added -- Typeclass Derive (Phase C)
- `Cure.Types.Derive` -- auto-derive Show, Eq, Ord from type structure
- Generates protocol method AST from type name + field list

### Added -- LSP Enhancements (Phase D)
- `Cure.LSP.Symbols` -- symbol extraction from parsed AST
- Hierarchical DocumentSymbol format for `textDocument/documentSymbol`

### Added -- SMT Depth (Phase E)
- `Cure.SMT.Parser` -- Z3 S-expression output parser
- `parse_model/1` extracts variable -> value maps from `(get-model)` output
- General `parse_sexp/1` for nested S-expressions

### Added -- FSM Depth (Phase F)
- `Cure.FSM.TypeSafety` -- FSM transition consistency analysis
- Duplicate transition detection, wildcard shadow detection, self-loop detection

### Added -- Error Reporting Enhancements (Phase G)
- `Cure.Compiler.Errors.suggest/2` -- Levenshtein-based "did you mean?" suggestions
- `format_with_source/3` -- source-annotated errors with caret pointing

### Added -- Remaining Stdlib (Phase H)
- `Std.Eq` (2 fns) -- equality protocol with impls for all primitives
- `Std.Ord` (5 fns) -- ordering protocol with compare, lt, le, gt, ge
- `Std.Result` (11 fns) -- dedicated Result module with flatten

### Stats
- 569 tests, all passing
- 0 credo issues (strict mode)
- 0 compilation warnings
- 44 Elixir source files (~11,500 lines)
- 12 stdlib `.cure` modules (~160 functions)
- 10 example programs
- 4 documentation guides

---

## [0.11.0] -- First Roadmap Complete (Phases 1-12)

### Added -- Standard Library (Phase 1)
- 9 self-hosted stdlib modules (~140 functions) written in Cure itself
- `Std.Core` (36 fns) -- identity, compose, pipe, booleans, comparisons, Result, Option
- `Std.List` (25 fns) -- map, filter, foldl/foldr, flat_map, zip_with, take, drop
- `Std.Math` (18 fns) -- abs, sqrt, pow, log, ceil, floor, pi, max, min, clamp
- `Std.String` (17 fns) -- concat, split, trim, reverse, type conversions
- `Std.Pair` (9 fns) -- first, second, swap, map_first, map_second
- `Std.Io` (8 fns) -- println, print, type-to-string conversions
- `Std.System` (10 fns) -- timestamps, process info, system info
- `Std.Show` (protocol) -- Show with impls for Int, Float, String, Bool, Atom
- `Std.Fsm` (12 fns) -- spawn, send, state, history, lookup
- `mix cure.compile_stdlib` task

### Fixed -- Compiler Bugfixes (Phase 1)
- Lexer: blank/comment-only lines no longer break indentation
- Codegen: variable-as-function calls, lambda closure scoping, chained calls `f(x)(y)`
- Parser: qualified calls via dotted path reconstruction, guard binding power fix

### Added -- Protocol / Typeclass System (Phase 2)
- `Cure.Types.Protocol` -- protocol/impl tracking, type-to-guard mapping
- Codegen: 3-phase module body compilation (collect protos/impls, generate dispatch, compile)
- Type checker: protocol method signature registration, impl body validation
- Dispatch clause ordering by type specificity (Bool before Atom)

### Added -- SMT Solver + Refinement Types (Phase 3)
- `Cure.SMT.Process` -- Z3 GenServer via Erlang port, sentinel-based response parsing
- `Cure.SMT.Translator` -- MetaAST to SMT-LIB2, logic inference (QF_LIA/QF_LRA/QF_NIA)
- `Cure.SMT.Solver` -- check_sat, prove_implication, check_refinement_subtype
- `Cure.Types.Refinement` -- refinement type representation, SMT-backed subtype checking
- `Type.subtype?` extended for refinement-to-base and refinement-to-refinement

### Added -- Guard System Enhancements (Phase 4)
- `Cure.Types.GuardRefinement` -- guard constraint extraction, flow-sensitive refinement
- SMT-backed guard coverage analysis, unreachable clause detection
- Codegen fix: single-body functions with guards compile correctly
- Parser fix: guard expressions parse at BP 6 to stop before `=`

### Added -- Type-Directed Optimizations (Phase 5)
- `Cure.Optimizer` -- pass manager wired into compiler pipeline (`optimize: true`)
- `Cure.Optimizer.ConstantFold` -- arithmetic, boolean, comparison, string, unary folding
- `Cure.Optimizer.DeadCode` -- constant-condition branches, code after return/throw
- `Cure.Optimizer.PipeInline` -- identity elimination in pipe chains

### Added -- Pattern Exhaustiveness Checker (Phase 6)
- `Cure.Types.PatternChecker` -- classify patterns, compute coverage against scrutinee type
- Supports Bool, Result/Option ADTs, List, infinite types (require wildcard)
- Integrated into type checker as `:type_warning` pipeline events

### Added -- FSM Runtime (Phase 7)
- `Cure.FSM.Runtime` -- GenServer with ETS registry, event history, batch operations
- `Cure.FSM.Builtins` -- FFI bridge (fsm_spawn, fsm_send, fsm_state, etc.)
- Started automatically via Application supervisor

### Added -- Language Server Protocol (Phase 8)
- `Cure.LSP.Transport` -- Content-Length framing, JSON-RPC 2.0 over stdio
- `Cure.LSP.Server` -- initialize, textDocument lifecycle, diagnostics, hover, completions
- `cure-lsp` executable for editor integration
- `mix cure.lsp` task

### Added -- Standalone CLI (Phase 9)
- `Cure.CLI` -- escript entry point with 6 subcommands
- `cure compile|run|check|lsp|stdlib|version`
- Options: `--output-dir`, `--type-check`, `--optimize`, `--verbose`

### Added -- MCP Server (Phase 10)
- `Cure.MCP.Server` -- newline-delimited JSON-RPC with 7 tools
- Tools: compile_cure, parse_cure, type_check_cure, analyze_fsm, validate_syntax,
  get_syntax_help, get_stdlib_docs
- `mix cure.mcp` task

### Added -- Extended Examples & Documentation (Phase 11)
- 10 example programs: hello, math, traffic_light, list_basics, result_handling,
  pattern_guards, recursion, protocols, ffi, adt
- 4 doc guides: LANGUAGE_SPEC.md, TYPE_SYSTEM.md, FSM_GUIDE.md, STDLIB.md

### Added -- Profiler & Developer Tools (Phase 12)
- `Cure.Profiler` -- per-stage event counting, total time measurement
- `mix cure.profile` task

---

## [0.10.0] -- Project Bootstrap

Complete rewrite of Cure from Erlang to Elixir using Metastatic's MetaAST
format. Milestones 1-7 of the initial roadmap.

### Added -- Project Bootstrap & Lexer (Milestone 1)
- Elixir project with full tooling (credo, oeditus_credo, ex_doc, dialyxir, excoveralls)
- `Cure.Pipeline.Events` -- Registry-backed PubSub for pipeline stage events
- `Cure.Compiler.Lexer` -- tokenizes all Cure syntax keywords, operators, literals
- Indentation tracking (`:indent`, `:dedent`, `:newline` tokens)
- String interpolation tokenization
- Position tracking (line, column) on every token

### Added -- Parser: Expressions & Bindings (Milestone 2)
- Pratt (precedence-climbing) parser with indentation awareness
- All literal types, variables, binary/unary operators, function calls
- Let bindings, augmented assignment, conditionals, pattern matching
- Blocks, collections (list, tuple, map, range), pipe desugaring
- String interpolation, comprehensions, early return, throw, yield

### Added -- Parser: Definitions, Modules & FSMs (Milestone 3)
- Named function definitions (single-line, multi-line, multi-clause, guards, constraints)
- Modules, records, ADT/sum types, type aliases, refinement types
- Protocols, implementations, imports
- FSM definitions with transitions, wildcards, @terminal, @invariant, @verify
- Metastatic Cure adapter (ToMeta + FromMeta)

### Added -- BEAM Code Generation (Milestone 4)
- `Cure.Compiler.Codegen` -- MetaAST -> Erlang abstract forms
- Module assembly with exports, @extern wrappers, multi-clause functions
- ADT constructors as tagged tuples, records as maps
- `Cure.Compiler.BeamWriter` -- `:compile.forms/2` wrapper + `.beam` file writing
- `Cure.Compiler` -- orchestrator (lex -> parse -> codegen -> beam_write)
- `Mix.Tasks.Cure.Compile` -- `mix cure.compile` task

### Added -- Type System Foundation (Milestone 5)
- `Cure.Types.Type` -- canonical type representations, subtyping, join, AST resolution
- `Cure.Types.Env` -- scoped typing environment with builtins
- `Cure.Types.Checker` -- bidirectional type checker (infer + check modes)
- Two-pass module checking (signatures then bodies), @extern trusted

### Added -- FSM Compilation & Verification (Milestone 6)
- `Cure.FSM.Verifier` -- reachability (BFS), deadlock freedom, terminal state validation
- `Cure.FSM.Compiler` -- FSM MetaAST -> gen_statem Erlang abstract forms
- start_link, send_event, get_state, callback_mode, init, handle_event

### Added -- CLI, Error Reporting, CI, Examples (Milestone 7)
- `Cure.Compiler.Errors` -- structured error formatter for all pipeline stages
- GitHub Actions CI (`.github/workflows/ci.yml`)
- Example programs (hello.cure, math.cure, traffic_light.cure)
- Comprehensive README

### Stats
- 28 source files
- 290 tests, all passing
- 0 credo issues (strict mode)
- Clean dialyzer
