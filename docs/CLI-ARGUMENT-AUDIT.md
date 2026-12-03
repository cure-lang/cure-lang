# `cure` CLI argument audit — cure-lang/cure-lang#93

Every argument the `cure` escript accepts, exercised against the current tree
(Cure 0.37.2), with the defects found and the fixes applied. Regression tests
live in `test/cure/cli/argument_audit_test.exs`.

Legend: **OK** — behaved as documented; **FIXED** — was broken, now fixed;
**NOTED** — behaviour is correct but worth knowing.

---

## Global argument parsing

| Item | Status | Notes |
|---|---|---|
| Flags are global, not per-subcommand | OK | `cure --strict check x.cure` ≡ `cure check x.cure --strict`. |
| Undeclared flag is a hard error | OK | `cure --bogus` → `E099 Invalid command options: --bogus`, exit 1. |
| `-o` = `--output-dir` | OK | `cure compile examples/hello.cure -o /tmp/ebin` writes there. |
| `-v` = `--verbose` | OK | |
| `-h` = `--help` | OK | |
| `-f` = `--filter` | OK | Shared by `cure test` and `cure draw`. |
| `-t` = `--template` | OK | `cure new q -t fsm` scaffolds the FSM project. |
| Bare `cure` / `cure help` print usage | OK | Exit 0. |
| Unknown command suggests a near miss | OK | `cure rn` → `Did you mean 'run'?`, exit 1. |

## Compile / analyse

| Argument | Status | Notes |
|---|---|---|
| `cure compile <file\|dir>…` | OK | Multiple paths; no path → usage error, exit 1. |
| `cure check <file>` | OK | Exactly one positional; extras → usage error. |
| `cure verify [path]` | **FIXED** | Died with `** (UndefinedFunctionError) function Mix.shell/0 is undefined` — the escript does not bundle `:mix`. Now routes through `Cure.CLI.Output`. |
| `--strict` on `verify` | **FIXED** | Same root cause; the flag never got a chance to act. |
| `cure stdlib` | OK | Compiles 84 modules; no positional. |
| `cure audit trust <Module>` | OK | Prints the axiom ledger. |
| `--format text\|json` | **FIXED** | `--format bogus` was forwarded verbatim and silently rendered as text. Now `E099 Invalid --format "bogus": expected text or json.`, exit 1. |
| `--target <name>` | **FIXED** | `--target gleam` produced a report that measured nothing (`Targets.unavailable/1` answers "nothing unavailable" for unknown names) while looking authoritative. Now validated against `Cure.Audit.Targets.known/0`. |
| `--strict` on `audit trust` | OK | Exits 1 on a strict failure. |
| `cure draw <path.cure>` | OK | |
| `cure draw lifted\|all <path>` | OK | Two-word form. |
| `--filter lifted\|all` (`-f`) | **FIXED** | `--filter bogus` fell through to `:all` and silently drew everything. Now `E099 Invalid --filter "bogus": expected lifted or all.`, exit 1. |
| `cure export-types [path]` | **FIXED** | Two defects: (a) `Mix.shell/0` crash, same as `verify`; (b) `Cure.ExportTypes.parse_enum/2` crashed with a `FunctionClauseError` on any enum variant whose payload is a type *application* (e.g. `CallContract(List(Syntax), Syntax)` in `lib/std/actor.cure`) — the parser gives `{:function_call, …}`, not `{:param, …}`. |
| `--target` (default `protobuf`) | OK | Unknown target → usage error. |
| `--out FILE` | OK | |
| `--verbose` | OK | |

## Formatting / migration

| Argument | Status | Notes |
|---|---|---|
| `cure fmt [path\|dir]` | OK | Default corpus `lib/**` + `test/**`. |
| `--aggressive` / `--ast` | OK | |
| `--safe` | OK | |
| `--check` | OK | Reports and exits 1 when files need formatting. |
| `--dry-run` | OK | Colour unified diff, exit 1 when pending. |
| `--algebra` | NOTED | Accepted for symmetry; the algebra formatter is already the default, so it is a no-op. |
| `cure migrate [path\|dir]` | OK | |
| `--edition YYYY` | OK | `--edition bogus` → `E098 … not supported`. |
| `--check` / `--print` / `--strict` | OK | |

## Testing / benchmarking

| Argument | Status | Notes |
|---|---|---|
| `cure test` | OK | No positionals; `--filter counts` selects by function-name substring. |
| `-f/--filter PATTERN` | OK | Compiles every test file first, then filters — correct, but the compile step dominates the runtime. |
| `--cover` | OK | Writes `_build/cure/cover/index.html`. |
| `--doctests` | OK | |
| `cure bench [path]` | OK | Defaults to `bench/**` + `test/**/*_bench.cure`. |

## Project lifecycle

| Argument | Status | Notes |
|---|---|---|
| `cure new <name>` | OK | |
| `--lib` (default) | OK | |
| `--app` | **FIXED** | The scaffolded project did not compile. `lib/app.cure` and `lib/root_sup.cure` were written **without a `mod` block**, so `cure test` failed with `E123 SOURCE DECLARES NO MODULE IDENTITY` and `cure release` failed with `module_identity_missing`; the `sup` template also emitted a bare `children` with no value, which is not a production the macro accepts (`E094`). Both files now carry their own `mod` identity and `children []`, and `app.cure` uses the macro's real surface: `app <Name>.App` (the dotted module name) followed by a bare `root <Name>.Root`. |
| `--fsm` | OK | `lib/fsm.cure` type-checks. |
| `--template NAME` | **FIXED** | `--template nope` was `String.to_atom/1`-ed unchecked: it minted an atom from user input, scaffolded the `:lib` files, and announced `Template: **nope**`. Now validated against `lib\|app\|fsm`. |
| `cure init <name>` | OK | Same as `new --lib`. |
| `cure deps` | OK | |
| `cure deps update` / `cure deps tree` | OK | `deps bogus` → `E099 Unknown deps subcommand: bogus. Known: update, tree.` |
| `cure release` | **FIXED** | Two stacked defects. (a) `Cure.Release.copy_application/4` called `File.ls!/1` on a path from `:code.lib_dir/1`, which inside the escript resolves *archive-relative* (`<repo>/cure/elixir`), so it raised `** (File.Error) could not list directory ".../cure/elixir/ebin": not a directory`. `locate_application/3` now prefers `:code.which/1` and `copy_ebin/4` reports an unreadable ebin as `:release_app_missing`. (b) With that fixed, the release still failed: `Cure.Project.detect_app/2` is a lex+parse pre-pass, so a source-level `app <Name>` is still a `{:computed_use, …}` node, never the `{:lift_module, …}` it matched — it returned `{:ok, nil}` for every scaffolded `--app` project, no `<name>.app` was written, and the release could not locate its own app. `find_application_modules/2` now also recognises the unexpanded `app` node and recovers the name from its `:macro_input` literal. (c) `locate_application/3` bailed out with `:not_loaded` before ever trying to resolve an ebin: inside the escript the bundled OTP/Elixir libraries are on the code path but their `.app` resources are not loaded, so `Application.spec(:elixir)` answered `nil` and `:elixir` — a `@default_apps` entry required by the generated `.rel` — was skipped. `load_app_spec/1` now attempts `Application.load/1` first (a no-op when already loaded), matching what `collect_app/2` already does. (d) Even then `:elixir` was reported as `{:ebin_not_found, :elixir, ["<repo>/cure/elixir/ebin"]}`: inside the escript *both* `:code.which/1` and `:code.lib_dir/1` resolve archive-relative, so no real directory exists to copy from even though the beams are perfectly loadable. `materialise_app_ebin/1` now writes an app's modules out of `:code.get_object_code/1` (plus a synthesised `.app` resource) into a staging directory, which `copy_application/4` then copies like any other ebin. (e) With all apps copied, `:systools.make_script/2` still failed with `[error_reading: {:cure, {:not_found, ~c"cure.app"}}]`: `copy_verified_stdlib/2` replaces the `cure` app's ebin with a flat stdlib copy that carries only `.beam`/`.cureinterface` files, wiping the `cure.app` resource `copy_application/4` had just placed there. The resource is now preserved across the flat copy. (f) The generated release then failed to **boot**. Three separate causes, each found by booting: the runner passed only `-boot_var RELEASE_LIB` while the boot script uses `$ROOT`, and `-boot_var` only rewrites paths *inside* the boot script while `primLoad` loads modules before those path instructions apply — so `elixir` was `undef`; the runner now passes `-pa` for every `lib/*/ebin`. `sys.config` was `[].`, so `logger`'s `start/2` died on `Application.fetch_env!` for `:handle_otp_reports` (then `:translators`, then `:truncate`) — it now carries `logger`'s own defaults from `logger.app`. `copy_verified_stdlib/2` flat-replaced `cure-<vsn>/ebin`, discarding both `cure.app` and every `Elixir.Cure.*` module including `Cure.Application` (the app's `mod`), so the release died with `function Cure.Application.start/2 is undefined`; the stdlib beams are now merged in file-by-file and the runtime modules copied alongside. |
| `--include-erts` / `--overwrite` | OK | |
| `cure publish` | OK | |
| `--hex` / `--handle` / `--token` / `--dry-run` | OK | |
| `cure search <query>` / `cure info <name[:ver]>` | OK | Registry unreachable → `E098`, exit 1. |
| `--registry URL` | OK | |
| `cure keys generate <handle>` / `cure keys list` | OK | Any other `keys` shape → keys-specific usage error. |

## Watch / REPL / servers

| Argument | Status | Notes |
|---|---|---|
| `cure watch [path]` | OK | Defaults to `.`. |
| `--action compile\|check\|test` | OK | `--action nope` → `E099 Unknown --action: nope. Use compile, check, or test.` |
| `--poll-ms N` / `--debounce N` | OK | |
| `cure repl` | OK | |
| `--history FILE` / `--no-history` | OK | |
| `--theme dark\|light\|mono\|auto` | OK | `--theme neon` → `E099 unknown --theme "neon"`. |
| `--mode emacs\|vi` | OK | |
| `--error-device stdio\|stderr` | OK | |
| `cure lsp` / `cure mcp` | OK | No positionals. |

## Observability

| Argument | Status | Notes |
|---|---|---|
| `cure trace <Module.fun/arity>` | OK | |
| `--duration N` | **FIXED** | A non-positive value reached `:timer.sleep/1` unchanged and crashed with `** (ErlangError) Erlang error: :timeout_value`. Now `E099 Invalid --duration -5: expected a positive number of seconds.`, exit 1. |
| `cure replay <path.journal>` | OK | |
| `--module M` / `--step` | OK | |
| `cure john` | OK | |
| `cure doctor` | OK | Exits 1 when a check fails. |
| `cure story` | **FIXED** | `Mix.shell/0` crash, same as `verify`. |
| `--out FILE` / `--diagrams` / `-v` | **FIXED** | Same root cause. |
| `cure snap <save\|load\|list>` | **FIXED** | `Mix.shell/0` crash on **every** subcommand, including the bare usage message. |
| `--out FILE` | **FIXED** | Same root cause. |

## Diagnostics / maintenance

| Argument | Status | Notes |
|---|---|---|
| `cure explain [<Eddd>]` | OK | Bare form lists all codes; unknown code → `E099`, exit 1. |
| `cure why [<Eddd>]` | OK | Alias for `explain`. |
| `cure fix` | OK | |
| `--dry-run` | OK | Lists pending fixes and exits 1. |
| `cure version` | OK | `Cure 0.37.2`, exit 0; no positional. |

---

## Root cause shared by four commands

`verify`, `snap`, `story` and `export-types` are implemented as
`Mix.Tasks.Cure.*` modules and are also reachable from the escript, which is
built with `escript: [main_module: Cure.CLI]` and does **not** bundle the `:mix`
application. They printed through `Mix.shell().info/1` / `Mix.shell().error/1`,
so each one died with

```
** (UndefinedFunctionError) function Mix.shell/0 is undefined
   (module Mix is not available)
```

before emitting a single line.

The fix is `Cure.CLI.Output` (`lib/cure/cli/output.ex`), a Mix-free facade that
delegates to `Mix.shell/0` when `Code.ensure_loaded?(Mix)` succeeds (a real
`mix cure.verify` run keeps Mix's colouring and `Shell.Process` behaviour) and
otherwise writes to `:stdio` / `:stderr`. It also owns the
`Cure.Diagnostic.Sink` rendering and the `usage_error/1` exit, so the four tasks
no longer each carry a private copy of the same three lines.

## Files changed

| File | Change |
|---|---|
| `lib/cure/cli/output.ex` | **New.** Mix-free output facade. |
| `lib/mix/tasks/cure.verify.ex` | Route output through `Cure.CLI.Output`. |
| `lib/mix/tasks/cure.snap.ex` | Route output through `Cure.CLI.Output`. |
| `lib/mix/tasks/cure.story.ex` | Route output through `Cure.CLI.Output`. |
| `lib/mix/tasks/cure.export_types.ex` | Route output through `Cure.CLI.Output`. |
| `lib/cure/export_types.ex` | `parse_enum/2` accepts type-application payloads. |
| `lib/cure/project.ex` | `--app` template emits compilable `mod`-wrapped files. |
| `lib/cure/cli.ex` | Validate `trace --duration`, `draw --filter`, `audit trust --format`/`--target`, `new --template`; document `--format`, `--duration`, `--template` in `cure help`. |
| `lib/cure/release.ex` | Resolve a real ebin via `:code.which/1`; report an unreadable ebin as `:release_app_missing` instead of raising. |
| `test/cure/cli/argument_audit_test.exs` | **New.** Regression tests for every fix above. |
