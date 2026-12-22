# Typed Hot Code Upgrades (`appup` / `relup`)

Cure brings static type safety and SMT invariant verification to Erlang/OTP's
hot code upgrade machinery. Running `cure release --upgrade-from <old_vsn>`
diffs the newly built release against the previous release, verifies every
stateful process migration, emits OTP `.appup` files, and compiles a real OTP
`relup` via `:systools.make_relup/4`.

## Usage

First, build your initial release (`0.1.0`):

```sh
cure release
# or: mix cure.release
```

After editing your code and bumping the version in `Cure.toml` (for example to
`0.2.0`), build an upgrade from `0.1.0`:

```sh
cure release --upgrade-from 0.1.0
# or: mix cure.release --upgrade-from 0.1.0
```

Both versions coexist under `_build/cure/rel/<name>/`:

```text
_build/cure/rel/<name>/
  lib/<app>-0.1.0/ebin/
  lib/<app>-0.2.0/ebin/
    *.beam
    *.cureinterface
    <app>.app
    <app>.appup          # generated OTP appup (up + down instructions)
  releases/
    0.1.0/<name>.rel
    0.2.0/<name>.rel
    0.2.0/relup          # compiled by :systools.make_relup/4
    0.2.0/start.boot
    0.2.0/sys.config
    0.2.0/vm.args
  bin/<name>
```

### Options

| Flag | Description |
| :--- | :--- |
| `--upgrade-from VSN_OR_PATH` | Previous release version (e.g. `0.1.0`), release directory, or direct `.rel` path. |
| `--dry-run` | Diff and verify all state migrations without writing `.appup` or `relup`. |
| `--strict-smt` | Fail closed if a refinement invariant on the new `State` cannot be proven by Z3. |
| `--tar` | Also emit an OTP release archive (`<name>.tar.gz`) via `:systools.make_tar/2`. |
| `--with-proof` | Emit a `.cureproof` release receipt alongside the release. |

## How Typed Verification Works

1. **Snapshot (`Cure.Release.Snapshot`)** — reads both releases' `.rel`, `.app`,
   `.beam` chunks (`:exports`, `:attributes`, `:md5`), and `.cureinterface`
   semantic interfaces, classifying each module as `:actor`, `:fsm`,
   `:supervisor`, `:application`, or `:module`.
2. **Semantic Diff (`Cure.Release.Diff`)** — identifies added, removed, and
   modified applications and modules, comparing canonical `State` types,
   refinement predicates, `code_change` / `migrate` definitions, and
   inter-module dependencies.
3. **Migration Verification (`Cure.Release.MigrationVerifier`)**:
   - **Unchanged `State`**: pure logic updates emit `{load_module, Mod}` with no
     state migration required.
   - **Changed `State` without migration (`E124`)**: if an `:actor` or `:fsm`
     changes its `State` type between releases without providing a custom
     `code_change` or `migrate` function whose input type matches the previous
     `State`, the upgrade is rejected with **`E124` (`:unmigrated_state`)**.
   - **SMT Invariant Preservation (`E125`)**: when the new `State` type carries
     refinement predicates (such as `{x: Int | x > 0}` or
     `{p: Int | p >= 0 and p <= 100}`), Cure translates the old-state
     assumptions, the migration expression, and the negated new-state invariant
     into SMT-LIB2 and queries Z3 (`Cure.SMT.Process`):
     - `unsat` — formally proven to preserve the invariant for all old states.
     - `sat` — rejected with **`E125` (`:migration_violates_invariant`)** and
       the concrete counterexample from Z3.
4. **OTP `.appup` & `relup` (`Cure.Release.Appup`, `Cure.Release.Relup`)** —
   topologically orders module instructions by dependency (`DepMods`), emits
   bidirectional upgrade and downgrade instructions (`add_module`,
   `delete_module`, `load_module`, `{update, Mod, :supervisor}`,
   `{update, Mod, {:advanced, Extra}}`), and compiles `releases/<vsn>/relup`
   via `:systools.make_relup/4`.

## Diagnostics

- **`E124`** — *Unmigrated State in Hot Code Upgrade*: a stateful module changed
  its `State` type without a compatible `code_change` or `migrate` handler.
- **`E125`** — *State Migration Violates Invariant*: Z3 produced a
  counterexample showing the migration can violate a refinement invariant of the
  new `State` type.
- **`E126`** — *Hot Code Upgrade Relup Generation Failed*: the previous release
  could not be located, versions matched, or `:systools.make_relup/4` rejected
  the upgrade.

## Live In-VM Upgrade Helper

`Cure.Release.Upgrade.apply_appup_live/3` can execute a generated `.appup`
instruction list directly against live BEAM processes using
`:sys.suspend/1`, `:code.load_binary/3`, `:sys.change_code/4`, and
`:sys.resume/1`, upgrading running actors in place with zero downtime.
