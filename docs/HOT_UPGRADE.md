# Typed Hot Code Upgrades (`appup` / `relup`)

Erlang/OTP allows a running BEAM node to upgrade live processes in place
without dropping connections or restarting supervision trees. The catch in
untyped BEAM languages is that a mismatch between an actor's in-memory state
from release `v1` and the code loaded by release `v2` is only discovered at
runtime — typically as a `function_clause` crash inside a live process.

Cure solves this by combining OTP's standard `.appup` / `relup` release
machinery with Cure's static type system and Z3 SMT solver. Running
`cure release --upgrade-from <old_vsn>` diffs the new release against the
previous release, verifies every stateful process migration before emitting
upgrade scripts, generates topologically ordered `.appup` files, and compiles
a standard OTP `relup` via `:systools.make_relup/4`.

---

## Quick Start

### 1. Build the initial release (`0.1.0`)

Make sure your project declares an `app` container (see [`APP.md`](APP.md)) and
a `[release]` table in `Cure.toml`:

```toml
[project]
name = "demo"
version = "0.1.0"
edition = "2026"
source_paths = ["lib"]

[application]
name = "demo"
vsn = "0.1.0"

[release]
name = "demo"
vsn = "0.1.0"
include_erts = false
```

Build version `0.1.0`:

```bash
cure release
# or: mix cure.release
```

This creates `_build/cure/rel/demo/` with `releases/0.1.0/demo.rel` and
`lib/demo-0.1.0/ebin/`.

### 2. Modify your code and bump the version (`0.2.0`)

Update `version`, `[application].vsn`, and `[release].vsn` in `Cure.toml` to
`"0.2.0"`, make your code changes (adding/removing/editing modules, actors,
FSMs, or supervisors), and build the upgrade:

```bash
cure release --upgrade-from 0.1.0
# or: mix cure.release --upgrade-from 0.1.0
```

Cure preserves `0.1.0` in place, builds `0.2.0` alongside it, verifies every
stateful migration, writes `lib/demo-0.2.0/ebin/demo.appup`, and compiles
`releases/0.2.0/relup`:

```text
_build/cure/rel/demo/
  lib/
    demo-0.1.0/ebin/          # preserved from the previous release
    demo-0.2.0/ebin/
      *.beam
      *.cureinterface
      demo.app
      demo.appup              # generated OTP appup (upgrade + downgrade)
  releases/
    0.1.0/
      demo.rel
      start.boot
      sys.config
      vm.args
    0.2.0/
      demo.rel
      relup                   # compiled by :systools.make_relup/4
      start.boot
      start.script
      sys.config
      vm.args
  bin/demo
```

### 3. Dry-run verification in CI

To check that all state migrations type-check and satisfy Z3 invariants without
writing `.appup` or `relup`:

```bash
cure release --upgrade-from 0.1.0 --dry-run --strict-smt
```

---

## CLI & Mix Reference

Both `cure release` and `mix cure.release` accept the same upgrade flags:

| Flag | Default | Description |
| :--- | :--- | :--- |
| `--upgrade-from VSN_OR_PATH` | `nil` | Previous release version under the same release dir (e.g. `"0.1.0"`), a path to another release directory, or a direct path to a `.rel` file. |
| `--dry-run` | `false` | Diff and verify all migrations without writing `.appup` or `relup`. |
| `--strict-smt` | `false` | Fail closed with `E125` if an SMT invariant on a new `State` type cannot be proven (e.g., Z3 unavailable or expression outside the linear fragment). |
| `--tar` | `false` | Also build an OTP release archive (`releases/<vsn>/<name>.tar.gz`) via `:systools.make_tar/2` for deployment with `:release_handler`. |
| `--with-proof` | `false` | Emit a `.cureproof` release receipt alongside the release. |
| `--output DIR` | `_build/cure/rel/<name>` | Override the release output directory. |
| `--include-erts` | `false` | Bundle ERTS inside the release. |

> Note: When `--upgrade-from` is set, `--overwrite` is automatically disabled
> so the previous release's `releases/<old_vsn>/` and `lib/<app>-<old_vsn>/`
> directories remain intact for `:systools.make_relup/4` and rollback.

---

## Writing Safe State Migrations

### Pure code changes (state unchanged)

If an actor or FSM changes its message-handling logic without changing its
`State` type, no migration function is required. Cure verifies that
`old_state_type == new_state_type`, reports status `:state_unchanged`, and
emits `{load_module, Mod}` in the `.appup`.

### State schema changes (`code_change` / `migrate`)

When a stateful module (`:actor` or `:fsm`) changes its `State` type between
releases, Cure requires an explicit migration:

- A custom `code_change` callback (not the default identity `%[:ok, state]`),
  **or**
- A typed `migrate(old: OldState) -> NewState` function.

```cure skip
mod Demo.Counter
  use Std.Actor

  # v0.1.0 had: state Int
  # v0.2.0 upgrades to a tuple carrying a version tag:
  type State = Tuple(Int, Atom)

  fn migrate(old: Int) -> Tuple(Int, Atom) = %[old, :migrated]

  fn code_change(old_vsn: Atom, state: Int, extra: Atom) -> Tuple(Atom, Tuple(Int, Atom)) =
    %[:ok, migrate(state)]
```

Cure verifies two static properties before generating `.appup` / `relup`:

1. **Presence (`E124`)** — a non-default `code_change` or `migrate` must exist.
2. **Input-type compatibility (`E124`)** — the `state` parameter of `migrate/1`
   or `code_change/3` must match the previous release's `State` type (or be
   polymorphic / `BeamTerm`). A migration whose parameter is accidentally typed
   as the *new* `State` type is rejected.

### Refinement-preserving migrations (SMT-verified)

When the new `State` type carries refinement predicates — such as
`{x: Int | x > 0}` (`Std.Refine.Positive`) or
`{p: Int | p >= 0 and p <= 100}` (`Std.Refine.Percentage`) — Cure automatically
constructs an SMT-LIB2 verification obligation and queries Z3:

- **Example (proven)**: upgrading `NonNegative` (`x >= 0`) to `Positive`
  (`x > 0`) with `migrate(old) = old + 1`. Z3 checks
  `old >= 0 ∧ new = old + 1 ∧ ¬(new > 0)` → `unsat` (proven for all integers).
- **Example (proven clamping)**: upgrading unconstrained `Int` to `Percentage`
  (`0 <= p <= 100`) with `if old < 0 then 0 else if old > 100 then 100 else old`.
  Z3 checks satisfiability of the negation → `unsat` (proven).
- **Example (rejected with `E125`)**: upgrading `NonNegative` (`x >= 0`) to
  `Positive` (`x > 0`) with `migrate(old) = old - 1`. Z3 returns `sat` with
  counterexample `((old_state 0) (new_state (- 1)))`, and the release build
  aborts with `E125`.

---

## Deploying & Applying Upgrades Live

### Option A: Standard OTP `:release_handler`

Because Cure emits standard OTP `.appup`, `relup`, and optional `.tar.gz`
artifacts, a running release node can be upgraded using OTP's built-in
`:release_handler`:

```erlang
%% On the running node (started with bin/<name>):
{ok, "0.2.0"} = release_handler:unpack_release("demo"),
{ok, "0.1.0", _} = release_handler:install_release("0.2.0"),
ok = release_handler:make_permanent("0.2.0").
```

Downgrading back to `0.1.0` uses the generated downgrade instructions in the
same `relup`:

```erlang
{ok, "0.2.0", _} = release_handler:install_release("0.1.0").
```

### Option B: Live in-VM reload (`Cure.Release.Upgrade.apply_appup_live/3`)

For embedded nodes, interactive sessions, or automated integration tests,
`Cure.Release.Upgrade.apply_appup_live/3` executes an `.appup` instruction list
directly in the current BEAM VM:

```elixir
alias Cure.Release.{Appup, Upgrade}

{:ok, _rel_dir, result} = Cure.Release.upgrade(project, "0.1.0")
{_path, {_new_vsn, [{_old_vsn, up_instrs}], _down}} = result.appups[:demo]

:ok =
  Upgrade.apply_appup_live(
    up_instrs,
    "_build/cure/rel/demo/lib/demo-0.2.0/ebin",
    old_vsn: ~c"0.1.0"
  )
```

Pass `pids: [pid1, pid2]` (or `pids: %{Mod => [pid]}`) to target specific
processes; when omitted, `apply_appup_live/3` discovers live processes
automatically via `:erlang.processes/0` and `:proc_lib.initial_call/1`.

---

## Implementation Architecture

The hot-upgrade subsystem lives under `lib/cure/release/` and executes as a
six-stage pipeline:

```text
  old release (.rel, .app, .beam, .cureinterface) ──┐
                                                    ├──► Cure.Release.Snapshot
  new release (.rel, .app, .beam, .cureinterface) ──┘           │
                                                                ▼
                                                        Cure.Release.Diff
                                                                │
                                                                ▼
                                                Cure.Release.MigrationVerifier
                                                  ├─ E124: unmigrated / type mismatch
                                                  └─ E125: Z3 SMT invariant check
                                                                │
                                                                ▼
                                                        Cure.Release.Appup
                                                  (topo-sorted <app>.appup)
                                                                │
                                                                ▼
                                                        Cure.Release.Relup
                                                  (:systools.make_relup/4)
                                                                │
                                                                ▼
                                              releases/<new_vsn>/relup (+ .tar.gz)
```

### Stage 1: `Cure.Release.Snapshot` (`lib/cure/release/snapshot.ex`)

Reads a release on disk from its `.rel` file (`load/2`, `load_from_rel/1`) and
builds a `%Cure.Release.Snapshot{}` containing per-application `%AppInfo{}` and
per-module `%ModuleInfo{}` structs:

- **BEAM introspection**: uses `:beam_lib.chunks(path, [:exports, :attributes])`
  and `:beam_lib.md5/1` (falling back to `:crypto.hash(:md5, bytes)`). Extracts
  `:behaviour`/`:behavior` attributes and Cure's `:cure_artifact` provenance
  chunk (`module`, `source_path`, `interface_hash`, `source_hash`).
- **Semantic interface introspection**: reads every `*.cureinterface` file via
  `Cure.Compiler.ModulePipeline.Interface.read/1`, extracting:
  - `State` type definition from `canonical_declarations[:defs]`
  - `code_change` and `migrate` signatures/bodies (`peel_pi_types/1`),
    detecting whether `code_change` is merely the default `%[:ok, state]`
  - `direct_edges` for inter-module dependency ordering
  - `exported_sigs` for public API diffing
- **Optional upgrade metadata**: reads `.cure_upgrade_meta` (schema v1 ETF) if
  present in `ebin/`, allowing lifted-module metadata and full Core function
  bodies to supplement `.cureinterface` files.
- **Module classification**: classifies each module as `:supervisor`, `:fsm`,
  `:actor`, `:application`, or `:module` from OTP behaviours, callback exports
  (`callback_mode/0`, `init/1`, `handle_cast/2`, `handle_call/3`, `start/2`,
  `stop/1`), and interface definitions.
- **Refinement extraction**: unpacks Cure's canonical refinement encoding
  `{:data, :"Std.Sigma#Sigma", [_, _, base, {:lam, _, _, {:data, :"Std.Proof.IntMath#IsTrue", [], [pred]}}], []}`
  (including refinements nested inside tuple elements and record fields).

### Stage 2: `Cure.Release.Diff` (`lib/cure/release/diff.ex`)

Compares `old_snap` and `new_snap`:

- Partitions applications into `added_apps`, `removed_apps`, `upgraded_apps`,
  and `unchanged_apps`.
- For each upgraded application, partitions modules into `added_modules`,
  `removed_modules`, `modified_modules`, and `unchanged_modules`.
- A module is marked modified if any of `state_type`, `interface_hash`,
  `beam_md5`, `source_hash`, `code_change`, or `migrate` changed.
- Records `state_changed?`, `has_custom_code_change?`, `has_migrate?`,
  `dependencies`, and `api_changes` on each `%ModuleChange{}`.

### Stage 3: `Cure.Release.MigrationVerifier` (`lib/cure/release/migration_verifier.ex`)

Runs over every modified `:actor` and `:fsm` module:

1. **Presence & type compatibility (`E124`)**: verifies a non-default
   `code_change` or `migrate` exists and that its state parameter type is
   compatible with `old_state_type` (unwrapping refinement wrappers to their
   base type, and permitting polymorphic `{:var, _}` / `BeamTerm` / `Dynamic`
   boundaries).
2. **SMT invariant verification (`E125`)**:
   - Translates old-state refinements into `(assert ...)` assumptions on
     `old_state`, translates the migration expression into
     `(assert (= new_state <expr>))`, and asserts the negation of each new-state
     refinement `(assert (not <pred>))`.
   - Supported Core fragment: integer literals, arithmetic (`+`, `-`, `*`,
     `div`, `mod`, unary `-`), integer comparisons (`<`, `<=`, `>`, `>=`, `=`,
     `distinct`), boolean connectives (`and`, `or`, `not`), `ite` / boolean
     `case` expressions, and tuple/record projections.
   - Runs Z3 (`Cure.SMT.Process`) in an isolated monitored worker process with
     `Process.flag(:trap_exit, true)` and a bounded timeout (`smt_timeout`,
     default `5000` ms) so solver exits or timeouts never crash the release
     builder.
   - On `:sat`, queries `(get-value (old_state new_state))` to attach a concrete
     counterexample to the `E125` diagnostic.

### Stage 4: `Cure.Release.Appup` (`lib/cure/release/appup.ex`)

Builds `{NewVsn, [{OldVsn, UpInstrs}], [{OldVsn, DownInstrs}]}`:

- Runs a Kahn topological sort over modified modules using `dependencies`
  filtered to the set of modified modules in the same application (with
  deterministic lexicographical cycle breaking). Downgrade reverses the order.
- Instruction selection:

| Module change | Upgrade instruction | Downgrade instruction |
| :--- | :--- | :--- |
| Added module | `{add_module, Mod}` | `{delete_module, Mod}` |
| Removed module | `{delete_module, Mod}` | `{add_module, Mod}` |
| Modified `:supervisor` | `{update, Mod, :supervisor}` | `{update, Mod, :supervisor}` |
| Modified `:actor`/`:fsm` with state change or custom migration | `{update, Mod, {:advanced, Extra}[, DepMods]}` | `{update, Mod, {:advanced, {:down, NewVsn}}[, DepMods]}` |
| Modified `:actor`/`:fsm` (stateless change) or plain `:module` | `{load_module, Mod[, DepMods]}` | `{load_module, Mod[, DepMods]}` |

- Writes `<app>.appup` and validates it immediately with `:file.consult/1`.

### Stage 5: `Cure.Release.Relup` (`lib/cure/release/relup.ex`)

Ensures `:sasl` is started, collects all `lib/*/ebin` directories from both the
old and new releases, and invokes `:systools.make_relup/4` with both `UpFrom`
and `DownTo` pointing at the previous `.rel` file. Verifies the resulting
`releases/<new_vsn>/relup` via `:file.consult/1`, and formats any `:systools`
errors into `E126`.

### Stage 6: Live Execution (`Cure.Release.Upgrade.apply_appup_live/3`)

For `{:update, mod, ...}` instructions, executes the canonical OTP hot-code
sequence:

1. `:sys.suspend/1` on every target process.
2. `:code.soft_purge/1` + `:code.load_binary/3` from `new_ebin_dir`.
3. `:sys.change_code/4` with `old_vsn` and `extra`.
4. `:sys.resume/1` in an `after` block so processes are never left suspended if
   an error occurs.

---

## Diagnostics

| Code | Key | Meaning |
| :--- | :--- | :--- |
| **`E124`** | `:unmigrated_state` | A stateful `:actor` or `:fsm` changed its `State` type between releases without a compatible `code_change` or `migrate` handler. |
| **`E125`** | `:migration_violates_invariant` | Z3 found a counterexample showing the state migration can violate a refinement invariant of the new `State` type (or failed closed under `--strict-smt`). |
| **`E126`** | `:upgrade_relup_failed` | Upgrade generation failed (e.g., previous release not found, identical old/new versions, malformed `.rel`, or `:systools.make_relup/4` error). |

Run `cure explain E124`, `cure explain E125`, or `cure explain E126` from the
CLI for quick reference.
