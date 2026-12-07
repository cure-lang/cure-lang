# Moving proofs out of `lib/` into a top-level `proofs/` directory

**Status:** Design proposal — awaiting review before implementation
**Decision owner:** (you)
**Scope:** Toolchain source discovery across `Cure.Project`, `Cure.Project.Proof`,
`Cure.Project.Publisher`, `Cure.Audit.Source`, `Cure.LSP.Server`, `Cure.CLI`

---

## 1. The question

> Currently, cure proofs live in `lib`, in regular files like `foo_proof.cure`.
> Would it not make sense to store them in the top-level `proofs` directory
> instead? That would most likely require some tweaks in how the toolchain looks
> up the code.

Answer: **yes, but the premise needs one correction first**, because the
correction changes the size of the job by roughly an order of magnitude.

## 2. Premise correction: these are modules, not annotations

The files in `lib/` are not proofs *attached to* a sibling module. There is no
`foo.cure` ↔ `foo_proof.cure` pairing anywhere in the tree, and no naming
convention the toolchain could exploit to link a proof file to the code it
proves. What actually exists:

| File | Declared module | Imported by |
|---|---|---|
| `lib/std/proof.cure` | `Std.Proof` | `std/refine.cure`, `std/proof_math.cure` |
| `lib/std/proof_int_order.cure` | `Std.Proof.IntOrder` | 4 other proof modules |
| `lib/std/proof_math.cure` | `Std.Proof.Math` | `std/refine.cure` |
| `lib/std_deps/regex/regex_proof.cure` | `Std.Regex.Proof` | public API (4,883 lines) |

These are **first-class modules with real import edges and exported API**. In
particular `Std.Regex.Proof` exports dependent types (`RoutineExecution`,
`AppendedRoutineExecution`) that downstream regex consumers use directly — it is
not evidence *about* the regex engine, it is part of the regex engine's
contract.

Consequence: this is a **relocation of modules**, not a reclassification of
metadata. That is the option chosen in review — proof files stay fully
imported, exported, typed, compiled and shipped; only their directory changes.

## 3. What the toolchain does today

The `lib/` assumption is hardcoded in **18 sites across 6 layers**, and they are
*not* uniform. Three of them are already generic and need no work; the rest do.

### 3.1 Already generic (free)

| Site | Why it's fine |
|---|---|
| `Cure.Project.compile_project/2` (`project.ex:928-952`) | Globs `**/*.cure` under each expanded `source_paths` entry. |
| `Cure.Project.source_roots/1` (`project.ex:389-396`) | Maps `source_paths` → expanded existing dirs. |
| `Cure.Compiler.SourceResolver` (`source_resolver.ex:119-129`) | Wildcards **every** root; treats a module name declared in two roots as *ambiguous* (`:not_found`) rather than silently picking one. Correct multi-root semantics already. |
| `Cure.Compiler.Artifacts.Sweep` | Hashes `source_roots` into the build-manifest context (`sweep.ex:379`), so adding a root correctly invalidates the cache. |

**The compiler itself needs no changes.** All work is in the project/tooling layer.

### 3.2 Hardcoded on `lib` (must change)

| # | Site | Current behaviour | Breaks how |
|---|---|---|---|
| 1 | `Cure.Project.Proof.collect/1` (`project/proof.ex:55`) | Globs `root/lib/**/*.cure`, **ignores `source_paths` entirely** | Proofs in `proofs/` are never collected → `.cureproof` is empty |
| 2 | `Cure.Project.dependency_source_paths/1` (`project.ex:406-426`) | Hardcodes `"lib"` for path, git *and* registry deps | Dep proofs unreachable |
| 3 | `Cure.Project.Publisher.collect_files/1` (`publisher.ex:183-200`) | Manifest lists `lib/**/*.cure` | **`proofs/` silently does not ship** |
| 4 | `Cure.Audit.Source.project_source_dirs/0` (`audit/source.ex:95-105`) | Probes `["lib", "src", "."]` | `cure audit trust` degrades to `:not_found` |
| 5 | `Cure.LSP.Server` (`lsp/server.ex:737`) | Workspace roots `[root, root/lib]` | Go-to-definition into proofs lost |
| 6 | `Cure.CLI` (`cli.ex:1200, 1240, 1294, 1438, 1768`) | Six `Path.wildcard("lib/**/*.cure")` calls | `cure test`, doctests, run, eval miss proofs |
| 7 | `Cure.Fix` (`fix.ex:54`), `Cure.ExportTypes` (`export_types.ex:58`), `Cure.Doctor` (`doctor.ex:250`), `Cure.Story.Outline` (`outline.ex:39`) | Four more `lib/**` globs | Formatting / type export / diagnostics / docs skip proofs |

Site 1 is worth calling out separately: `Cure.Project.Proof.collect/1` is
**already a bug today**, independent of this proposal. It hardcodes `lib/`
instead of consulting `source_paths`, so any project that legitimately declares
`source_paths = ["src"]` collects zero proofs. This proposal fixes it as a side
effect.

## 4. Design

### 4.1 New `[project] proof_paths` key — separate from `source_paths`

```toml
[project]
name         = "my_app"
source_paths = ["lib"]
proof_paths  = ["proofs"]     # NEW — defaults to ["proofs"]
```

Kept **separate** from `source_paths` rather than merged into it, for two
reasons:

1. **Emit/ship policy can diverge later** without a second migration. Today both
   tiers compile and ship identically; keeping the keys distinct leaves room to
   make proof artifacts non-emitted (or non-shipped) later without re-plumbing.
2. **Diagnostics stay honest.** "Your proof failed" and "your source failed" are
   different messages; the tier is needed to word them.

`Cure.Project` gains `proof_paths: ["proofs"]` in the struct and a
`proof_roots/1` accessor mirroring `source_roots/1`.

### 4.2 TOML parser change (small, one line)

`apply_kv({:table, "project"}, ...)` (`project.ex:1412-1430`) currently special-
cases exactly one array-valued key:

```elixir
value =
  case key do
    "source_paths" -> parse_scalar(val)
    _ -> strip_quotes(val)
  end
```

becomes

```elixir
value =
  case key do
    key when key in ["source_paths", "proof_paths"] -> parse_scalar(val)
    _ -> strip_quotes(val)
  end
```

and `parse_toml/1` (`project.ex:1355-1359`) gains a parallel `proof_paths` block
defaulting to `["proofs"]`.

### 4.3 Dual-root discovery with a deprecation warning

Per review: **both roots are discovered during a deprecation window**.

- Canonical: `proofs/**/*.cure`
- Legacy: `lib/**/*_proof.cure` (still found, still compiled, still shipped)

When a legacy file is found, emit a single consolidated warning per build:

```
warning: 13 proof modules found under lib/ (e.g. lib/std/proof.cure).
Proofs now live in the top-level proofs/ directory. Move them with
`cure migrate --proofs`, or keep them in place by setting
[project] proof_paths = ["lib"] in Cure.toml.
```

Consolidated, not per-file — 13 warnings would be noise. The escape hatch
(`proof_paths = ["lib"]`) means the warning is actionable and suppressible.

The legacy glob is deliberately `*_proof.cure` and **not** `proof*.cure`, so
`lib/std/proof.cure` (a *foundation* module, not a leaf proof) is not
double-classified as a stray. Discovery de-duplicates by expanded path, so a
file matched by both roots is compiled once.

### 4.4 `Cure.Project.Proof.collect/1` rewrite

This is the substantive change. Today it hardcodes `lib/` and threads a single
`lib_root` as `source_roots`:

```elixir
cure_files = root |> Path.join("lib/**/*.cure") |> Path.wildcard() |> Enum.sort()
...
lib_root = Path.expand(Path.join(root, "lib"))
... check_source(source, file: abs_file, source_roots: [lib_root])
```

It must become project-aware: load `Cure.toml` (falling back to defaults when
absent), glob `source_roots ++ proof_roots ++ legacy_proof_globs`, and pass the
**full root list** as `source_roots` so cross-root `use` resolution works. That
multi-root resolution is already correct in `SourceResolver`, so this is a
call-site fix, not a resolver change.

Note the ordering constraint: `collect/1` currently takes a bare `root` string
and is called from `cure.verify` (`cure.verify.ex:78`). The signature should
stay `collect(root)` for compatibility, with project loading internal.

### 4.5 Publish manifest

`publisher.ex:183-200` gains `"proofs/**/*.cure"`. This is the highest-risk
omission in the whole change — a missed entry here produces a package that
publishes successfully, installs successfully, and then fails to verify because
the proof modules its `use` statements reference are absent. Must be covered by
a test that publishes a fixture with `proofs/` and asserts the tarball contents.

### 4.6 Remaining consumers

| Site | Change |
|---|---|
| `dependency_source_paths/1` | `[dep/lib, dep/proofs]` for path/git/registry, filtered to existing |
| `Audit.Source.project_source_dirs/0` | Probe `["lib", "src", "proofs", "."]` |
| `LSP.Server` | Workspace roots `[root, root/lib, root/proofs]` |
| `CLI` (6 sites) | Route through a shared `project_source_files(project)` helper instead of inline globs |
| `Fix`, `ExportTypes`, `Doctor`, `Story.Outline` | Same shared helper |

The CLI sites should be consolidated onto one helper rather than patched
individually — six inline globs is how this bug recurs.

## 5. Migration

### 5.1 `cure migrate --proofs` codemod

Per review, the stdlib relocation ships with a codemod that:

1. Moves `lib/**/*_proof.cure` → `proofs/` (preserving subpaths:
   `lib/std/proof_int_order.cure` → `proofs/std/proof_int_order.cure`).
2. Rewrites `use` paths if any module name changes (it should not — module names
   are independent of directory).
3. Writes `proof_paths = ["proofs"]` into `Cure.toml` if absent.

`Cure.Migrate` already exists (`lib/cure/migrate.ex`, 719+ lines) and has
module-name extraction at line 719 — the codemod should extend it rather than
start fresh.

### 5.2 The stdlib itself

The 13 files in this repo are the first migration target, but **not in this
change**. Relocating `lib/std/proof*.cure` touches `Cure.Stdlib.Packages`
(`packages.ex:108,138,156` enumerates `foundation_sources` / `regex_sources`
explicitly), the bundling tasks (`cure.bundle_stdlib.ex:32`,
`cure.bundle_stdlib_beams.ex:47`), and `Cure.Stdlib.Paths`. The toolchain change
should land first and be proven on a fixture project; the stdlib move is a
separate follow-up PR.

## 6. File-by-file change list

| # | File | Change |
|---|---|---|
| 1 | `lib/cure/project.ex` | Add `proof_paths` to struct (L59-70); add `proof_roots/1`; parse `proof_paths` (L1355-1359, L1412-1430); fix `dependency_source_paths/1` (L406-426); add `project_source_files/1` helper |
| 2 | `lib/cure/project/proof.ex` | Rewrite `collect/1` (L50-100): project-aware glob over `source_roots ++ proof_roots ++ legacy`, full root list to `check_source` |
| 3 | `lib/cure/project/publisher.ex` | Add `"proofs/**/*.cure"` to patterns (L183-191) |
| 4 | `lib/cure/audit/source.ex` | Add `"proofs"` to probe list (L101) |
| 5 | `lib/cure/lsp/server.ex` | Add `proofs` to workspace roots (L737) |
| 6 | `lib/cure/cli.ex` | Replace 6 inline globs (L1200, 1240, 1294, 1438, 1768) with `project_source_files/1` |
| 7 | `lib/cure/fix.ex`, `export_types.ex`, `doctor.ex`, `story/outline.ex` | Route through `project_source_files/1` |
| 8 | `lib/cure/migrate.ex` | Add `--proofs` codemod |
| 9 | `lib/cure/diagnostic/registry.ex` | Register the legacy-location warning code |
| 10 | `lib/mix/tasks/cure.migrate.ex` (if present) | Wire `--proofs` flag |

## 7. Test plan

- **Unit:** `parse_toml/1` reads `proof_paths`; defaults to `["proofs"]` when absent.
- **Unit:** `Proof.collect/1` finds proofs under `proofs/`; finds legacy
  `lib/**/*_proof.cure`; de-duplicates a file matched by both; honours
  `source_paths = ["src"]` (the pre-existing bug).
- **Integration:** fixture project with `proofs/` → `cure publish --dry-run`
  tarball **contains** the proof modules; `cure verify` round-trips.
- **Integration:** cross-root `use` — a module in `lib/` importing a proof module
  in `proofs/` resolves.
- **Regression:** a project with no `proofs/` directory behaves exactly as today
  (no warning, no behaviour change).
- **Warning:** legacy layout emits exactly one consolidated warning, and
  `proof_paths = ["lib"]` suppresses it.

## 8. Risks

| Risk | Severity | Mitigation |
|---|---|---|
| Publish manifest omission → unverifiable packages | **High** | Dedicated tarball-contents test (§7) |
| Ambiguous module name across `lib`/`proofs` | Medium | `SourceResolver` already returns `:not_found` on ambiguity; add a clearer diagnostic than "module not found" |
| Legacy glob `*_proof.cure` misclassifies a real module | Medium | Narrow glob; `proof_paths = ["lib"]` escape hatch |
| Build-cache invalidation on new root | Low | `Sweep` already hashes `source_roots` |
| Stdlib relocation regressions | Medium | Explicitly deferred to a follow-up PR (§5.2) |

## 9. Resolved questions

1. **Root-level `proofs/` vs `proof/<subpath>`** — the codemod **preserves** the
   subpath with the leading `lib/` segment stripped:
   `lib/std/proof_int_order.cure` → `proofs/std/proof_int_order.cure`. Preserving
   keeps the layout legible and mirrors the source tree; stripping `lib/` avoids
   the redundant `proofs/lib/...`.
2. **Legacy discovery removal** — the escape hatch is **not** scheduled for
   removal. `proof_paths = ["lib"]` is a permanent, supported configuration; the
   warning exists to inform, not to force. This makes the change non-breaking.
3. **`proof` vs `proofs`** — the new directory is `proofs/`. The existing
   top-level `proof/` holds the Agda `cure-core.agda-lib` tree, which is a
   different artifact class (mechanised Agda development, not Cure source). The
   two are distinguishable by content and are never globbed together.

## 10. Implementation status

Implemented in this change:

- `Cure.Project`: `proof_paths` struct field + TOML parsing, `proof_roots/1`,
  `compile_roots/1`, `source_files/1`, `source_files_at/1`,
  `legacy_proof_files/1`, `legacy_proof_warning/1`, `migrate_proofs/2`,
  `ensure_proof_paths/1`, and a project-aware `dependency_source_paths/1`.
- `Cure.Project.Proof.collect/1`: project-aware discovery over
  `compile_roots/1` + legacy proofs, with the full root list passed as
  `source_roots` (this also fixes the pre-existing `source_paths` bug).
- `Cure.Project.Publisher`: `proofs/**/*.cure` added to the manifest.
- `Cure.Audit.Source`: `proofs` added to the probe list.
- `Cure.LSP.Server`: `proofs` added to workspace roots; `compile_roots/1` used
  for project roots.
- `Cure.CLI`: `project_cure_files/0,1` replaces six inline globs; `--proofs`
  flag wired to the codemod.
- `Cure.Fix`, `Cure.ExportTypes`, `Cure.Doctor`, `Cure.Story.Outline`: routed
  through `Cure.Project.source_files_at/1`.
- `cure.verify` Mix task: emits the consolidated legacy-location notice.
- Tests: `test/cure/project/proof_paths_test.exs`.

Deferred (§5.2): relocating the 13 stdlib proof modules in this repo, which also
requires touching `Cure.Stdlib.Packages` and both bundling tasks.
