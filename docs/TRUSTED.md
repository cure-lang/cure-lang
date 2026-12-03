# The trusted layer (`Cure.Trusted`)

The Cure standard library (`Std.*`) is kernel-checked: every claim it makes is
re-checked by the trusted dependent core, and the proof-shaped parts are proved
rather than asserted. That is the right default, and it is why `Std.*` has no
file I/O — a file read cannot be proved total, and pretending otherwise would
put an unproved assumption inside the very layer that exists to have none.

Real programs still need to read files. `Cure.Trusted` is the answer: a
**second-level standard library** that is deliberately *not* proved, but *is*
annotated, audited, and total at its surface.

```
Std.*        kernel-checked, proof-carrying where claimed
Trusted.*    trusted, annotated, audited — never proof-carrying
```

## Why a second level rather than an exception in `Std`

The alternative — putting `@extern(:file, :read_file, 1)` somewhere under
`Std.*` — would make one namespace mean two different things. A reader could
no longer assume that `Std.X` is checked, and the audit that reports a module's
unproved assumptions would have to special-case its own standard library.

A separate namespace keeps the invariant intact: **`Std.*` is proved,
`Trusted.*` is trusted, and the name says which.**

## The trust contract

A module may live in `lib/trusted/` only if it satisfies four rules. Three are
mechanical; the fourth is the gate that keeps them from eroding.

### T1 — the public surface is total

No public `Trusted.*` function returns a bare `Tuple`, `Binary`, or any type
whose inhabitant set the compiler cannot enumerate. Every fallible operation
returns `Result(T, E)` or `Option(T)`.

This is the rule that matters most, because it is the one the ecosystem
currently gets wrong. The idiom this library replaces is:

```cure
@extern(:file, :read_file, 1)
fn raw_read_file(path: List(Char)) -> Tuple

@extern(:erlang, :element, 2)
fn elem(n: Int, t: Tuple) -> Binary

fn read_file(path: String) -> String =
  let chars = binary_to_chars(elem(2, raw_read_file(characters(path))))
  Std.String.from_characters(chars)
```

`read_file/1` cannot fail in its type, so it fails at runtime instead: a
missing file raises `badarg` from `:erlang.element/2`, and nothing at the call
site suggests it might. The trusted layer writes the same operation with the
failure in the type:

```cure
fn read(path: String) -> Result(String, FileError)
```

Partial projections are still allowed — they are how FFI works — but only as
`local` functions, and only after a shape check that makes the projection
total. `Trusted.File`'s `decode_read/1` is the pattern:

```cure
local fn decode_read(raw: Tuple) -> Result(Binary, FileError) =
  pickup
    raw_tuple_size(raw) != 2   -> Error(IoError(:bad_reply))
    raw_element(1, raw) == :ok -> Ok(raw_element(2, raw))
    else                       -> Error(posix(raw_element(2, raw)))
```

The `tuple_size` guard is what makes `raw_element(2, …)` safe. Without it the
whole function is a lie.

### T2 — every boundary type is declared, not asserted

`@extern` signatures are claims the kernel cannot verify: the compiler trusts
them, and the only defence against a wrong one is a human who checked the OTP
documentation. `Trusted` makes that check visible and reviewable by requiring a
`## Trust:` doc block on every extern that a public function reaches:

```cure
## Trust: `:file.read_file/1` answers `{ok, Binary} | {error, Reason}`,
## Reason a POSIX atom. OTP `kernel` reference, `file` module.
## We rely on: (a) the 2-tuple shape, (b) Reason being an atom.
@extern(:file, :read_file, 1)
local fn raw_read_file(path: List(Char)) -> Tuple
```

The block must name the module and function it is about, and must say *which
part* of the documented contract the wrapper depends on. "It returns a tuple"
is not a contract; "`{ok, Binary} | {error, atom}`" is.

### T3 — no proof claims

`Trusted` modules may not contain `proof` containers, `Equivalent(...)`
returns, or `@reducible` proof terms. This is the honest inverse of `Std`:
`Std` must prove what it claims, `Trusted` must not claim what it cannot prove.
A `Trusted` module that wants to state a law states it in prose, or does not
state it.

### T4 — the axiom set is a reviewable diff

`cure audit trust Trusted.<Module>` prints every `@extern` MFA reachable from
the module, bucketed, with the `## Trust:` annotations inline. The report is
deterministic — sorted, no timestamps, no absolute paths — so it can be
snapshotted.

Each module's snapshot lives beside it as `lib/trusted/<module>.trust`, and CI
runs `cure audit trust --check`, which fails on any diff. Adding an FFI call to
the trusted layer therefore always requires a reviewed snapshot change: the
trust boundary cannot grow silently, and a reviewer sees exactly which new
external function the library now depends on.

## What the layer looks like

```
lib/trusted/
  error.cure        Trusted.Error   — the shared FileError type
  file.cure         Trusted.File    — read, write, list, remove, mkdir_p
  probe.cure        Trusted.Probe   — namespace wiring probe
```

`Trusted.File`'s surface:

| Function | Signature |
|---|---|
| `read` | `(String) -> Result(String, FileError)` |
| `read_binary` | `(String) -> Result(Binary, FileError)` |
| `write` | `(String, String) -> Result(Unit, FileError)` — atomic |
| `append` | `(String, String) -> Result(Unit, FileError)` |
| `exists?` | `(String) -> Bool` |
| `directory?` | `(String) -> Bool` |
| `size` | `(String) -> Result(Int, FileError)` |
| `list` | `(String) -> Result(List(String), FileError)` |
| `remove` | `(String) -> Result(Unit, FileError)` |
| `mkdir_p` | `(String) -> Result(Unit, FileError)` |

`read` decodes strictly: a file that is not valid UTF-8 answers
`Error(IoError(:invalid_utf8))` rather than silently substituting replacement
characters. `read_binary` is the escape hatch for data that is not text.

## Using it

```cure
mod Day1
  use Std.Io
  use Trusted.File

  fn solve_file(path: String) -> Int =
    match read(path)
      Ok(raw)  -> solve(raw)
      Error(_) -> 0

  fn main() -> Atom =
    let _: Unit = Std.Io.print_int(solve_file("day1.input"))
    let _: Unit = Std.Io.println("")
    :ok
```

The caller is forced to handle `Error`, which is the point. There is no
`unwrap` in this library: a caller that genuinely wants to crash on a missing
file can write that decision itself, in its own code, where it is visible.

## Packaging

`Trusted.*` sources live in `lib/trusted/` and are bundled to `priv/trusted/`
by `mix cure.bundle_stdlib`, mirroring `lib/std/` → `priv/std/`. They are
swept as part of the **foundation** stage — `Trusted` has no proof stage to
run, so a separate sweep would pay a second cold cost for nothing — and land in
the same `kind: :stdlib` artifact set as `Std.*`. That is what lets
`Cure.Trusted.*.beam` ride along with the stdlib in every release without extra
plumbing.

Resolution follows the same candidate chain as the foundational stdlib:
checkout, bundled `priv/trusted`, `CURE_HOME`, launcher home, legacy cwd. So
`use Trusted.File` works from a development checkout, a bundled release, and
an escript alike.

## Preloading

`:trusted` is a real preload group:

```toml
# .cure.repl.toml
[stdlib]
preload = ["core", "collections", "trusted"]
```

`:all` includes it. Selecting a `Std` group does not drag it in, so a caller
that wants a fully kernel-checked surface can have one.

## What this layer is not

- **Not proved.** Nothing in `Trusted` is re-checked by the kernel beyond
  ordinary type checking. The audit says so on every run.
- **Not a place to put hard problems.** If an operation can be written in
  `Std` with a proof, it belongs in `Std`. `Trusted` exists for the operations
  that genuinely cannot be — file I/O, the clock, entropy, the environment.
- **Not stable by accident.** The `.trust` snapshots make every new external
  dependency a reviewed change, so the layer grows deliberately or not at all.
