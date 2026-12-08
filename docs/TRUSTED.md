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

The audit checks normalized Core result types, including inferred types and
local, parameterized, or imported aliases. Renaming a carrier with a type alias
does not hide it from the rule. An audit that cannot elaborate or normalize its
target fails rather than skipping the semantic check.

**One narrow exception.** A function may return a bare `Binary` when its body is
*exactly one call* to an extern declared at `Binary`, with no projection in
between. `Trusted.Random.bytes/1` is the case: `:crypto.strong_rand_bytes/1`
either returns exactly the requested bytes or raises, so there is no failure to
put in a `Result`, and a `Binary` can genuinely *be* the value (entropy, a hash,
an encoded payload).

The exception is deliberately limited to `Binary`. A `Tuple` can never be a
terminal value — it is always a foreign reply whose shape the caller must
project — so a public `Tuple` return hands out an undecoded reply no matter how
it was produced. A block-bodied function is likewise rejected: only a
pass-through qualifies.

This is the rule that matters most, because it is the one the ecosystem
currently gets wrong. The idiom this library replaces is:

```text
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

```text
fn read(path: String) -> Result(String, FileError)
```

Partial projections are still allowed — they are how FFI works — but only as
`local` functions, and only after a shape check that makes the projection
total. `Trusted.File`'s `decode_read/1` is the pattern:

```text
local fn decode_read(raw: Tuple) -> Result(Binary, FileError) =
  pickup
    raw_tuple_size(raw) != 2   -> Error(IoError(:bad_reply))
    raw_element(1, raw) == :ok -> Ok(raw_element(2, raw))
    else                       -> Error(classify(raw_element(2, raw)))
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

The block must name the actual module, function, and arity it is about, and must
say *which part* of the documented contract the wrapper depends on. It must be
attached lexical documentation on that extern; a marker in a string, an example
fence, or another declaration's documentation does not count. "It returns a
tuple" is not a contract; "`{ok, Binary} | {error, atom}`" is.

The requirement covers reachable boundaries declared in `Trusted.*` and other
non-`Std` providers, including an extern hidden behind an imported wrapper.
Foundational `Std.*` externs remain visible in the semantic axiom ledger but
are not retroactively required to carry trusted-layer annotations.

### T3 — no proof claims

`Trusted` modules may not contain `proof` containers, `Equivalent(...)`
returns, or `@reducible` proof terms. This is the honest inverse of `Std`:
`Std` must prove what it claims, `Trusted` must not claim what it cannot prove.
A `Trusted` module that wants to state a law states it in prose, or does not
state it.

This check also uses normalized Core types, so aliases and macro-generated
definitions cannot hide an equality result. Compiler-generated defining
equations remain kernel-checked compiler facts, not authored trusted axioms.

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

The check is read-only: it never creates or updates a baseline. Missing
baselines, unreadable or empty source trees, failed semantic audits, and changed
contracts are failures rather than empty successful reports. Baselines must be
regenerated deliberately with `Cure.Audit.Trusted.snapshot/1` and their diffs
reviewed. A trusted host-runtime helper also publishes its contract and a
compile-time source digest, so changing the implementation behind an extern
changes the reviewed snapshot even when the extern's signature is unchanged.

## What the layer looks like

```
lib/trusted/
  beam.cure         Trusted.Beam    — BEAM VM memory queries (`MemoryKind`, `memory`, `memory_total`)
  error.cure        Trusted.Error   — the shared FileError type
  file.cure         Trusted.File    — read, read_or, read_lines, write, list, remove, mkdir_p
  env.cure          Trusted.Env     — environment variables
  random.cure       Trusted.Random  — OS entropy
  time.cure         Trusted.Time    — monotonic clock, sleep, and `measure_us`/`measure_ms`
  probe.cure        Trusted.Probe   — namespace wiring probe
```

### What is deliberately *not* here

**`Trusted.Process` does not exist, and should not.** An attempt to add it was
rejected by the compiler:

```
-- UNINDEXED PROCESS TYPE WAS RETIRED [E093]
`Pid` belonged to Cure's unrestricted process algebra. The formal OTP surface
uses indexed process handles and distinct reference types.
```

That rejection is correct. `Std.Otp.Raw` is documented as *"the only trust
boundary for concurrency"*: it is sealed, every operation returns `Effect(T)`,
and its pids are indexed (`Pid(m)`, `RawServerPid(m, q, r)`) so a message sent
to the wrong process is a type error. A `Trusted.Process` exposing bare `Pid`
would be a second, strictly worse trust boundary over the same BIFs — it would
re-introduce the untyped surface the indexed algebra exists to remove.

The rule this illustrates: **a `Trusted` module is justified when it fills a
gap, not when it duplicates a better API.** `Trusted.File` and `Trusted.Env`
fill gaps (`Std.*` has no file or environment access at all). `Trusted.Time`
fills a narrower one (`Std.Time` models calendar time but exposes neither a
monotonic reading nor `sleep`). `Trusted.Process` would have filled nothing.


`Trusted.File`'s complete surface:

| Function | Signature |
|---|---|
| `read` | `(String) -> Result(String, FileError)` |
| `read_or` | `(String, String) -> String` — fallback on any `FileError` |
| `read_lines` | `(String) -> Result(List(String), FileError)` |
| `read_binary` | `(String) -> Result(Binary, FileError)` |
| `write` | `(String, String) -> Result(Unit, FileError)` — atomic |
| `write_binary` | `(String, Binary) -> Result(Unit, FileError)` — atomic |
| `append` | `(String, String) -> Result(Unit, FileError)` |
| `remove` | `(String) -> Result(Unit, FileError)` |
| `mkdir_p` | `(String) -> Result(Unit, FileError)` |
| `exists?` | `(String) -> Bool` |
| `directory?` | `(String) -> Bool` |
| `size` | `(String) -> Result(Int, FileError)` |
| `list` | `(String) -> Result(List(String), FileError)` |

`Trusted.Beam` exposes `:erlang.memory/1` through a closed ADT (`type MemoryKind = Total | Processes | ProcessesUsed | System | Atom | Binary | Ets`) with `memory(kind: MemoryKind) -> Int` and `memory_total() -> Int`, so callers cannot pass an arbitrary atom and trigger `badarg`. `Trusted.Time` additionally exports `rec Timed(a) { elapsed: Int, value: a }` with `measure_us(Unit -> a) -> Timed(a)` and `measure_ms(Unit -> a) -> Timed(a)`.

`read` decodes strictly: a file that is not valid UTF-8 answers
`Error(InvalidUtf8())` rather than silently substituting replacement
characters. `read_binary` is the escape hatch for data that is not text.

`write` and `write_binary` provide **atomic visibility**: they exclusively
create a uniquely named sibling staging file, write and close its owned
descriptor, then rename it into place. An existing staging file, symlink, or
hard link is never opened for writing or deleted; name collisions are retried
with a bounded budget. Failure cleanup removes only a staging file that this
operation successfully created, including when the final rename fails.

The sibling location keeps the rename on the same filesystem. Concurrent
successful writers publish complete files; the last rename wins. This is not a
power-loss durability guarantee: there is no filesystem or directory `fsync`.
Replacing a file also does not promise to preserve its original permissions,
ownership, or other metadata. The directory itself must be trusted against
adversarial renaming of entries while an operation is in progress.

`append` is deliberately **not** atomic: it is a single `:file.write/2` on a
device opened in `:append` mode, which the kernel serialises per write. Making
it atomic would require reading and rewriting the whole file, changing the
operation's cost class for no benefit — a caller that needs all-or-nothing uses
`write`.

`remove` answers `Error(NotFound())` for a missing file rather than succeeding
silently: "delete what is not there" is a caller mistake, and hiding it makes a
cleanup routine that never ran look like one that did.

`mkdir_p` answers `Ok(())` for an existing directory. The post-condition is
"the directory exists", and a caller that cannot tell "created" from "already
there" cannot make the operation idempotent. Its recursion is bounded by two
properties, both asserted in `parent_of/1`'s documentation: the parent of a path
is **strictly shorter** than the path, and `.` / `/` are terminal. An absolute
path stays absolute (`/tmp/a/b` → `/tmp/a`), so `mkdir_p` never creates the
wrong tree.

`exists?` and `directory?` are total by construction: the `:file` info reply is
discriminated before any projection, so a missing path answers `false` rather
than raising. `size` and `list` answer `Error(...)` for the same reason.

### A trap worth knowing: `#file_info{}` is nested

`:file.read_file_info/1` answers `{ok, #file_info{}}` — the record is the
*payload*, not the reply. Reading the file type therefore takes **two**
projections:

```text
element(2, reply)   # the #file_info{} record
element(3, record)  # its `type` field
```

Indexing the reply at 3 directly raises `badarg`, because the reply is a
2-tuple. The same applies to `size`, which is position 2 of the *record*. Both
are written as two named steps in `Trusted.File` (`raw_info_record/2` then
`info_type/1` or `raw_size_field/2`) rather than one nested call, so the
projection order is visible at the call site.

### A second trap: `:os.getenv/0` returns flat strings

`:os.getenv/0` answers `["NAME=value", ...]` — a list of **charlists**, not a
list of `{name, value}` tuples. Splitting on the first `=` is the only correct
read; a value may itself contain `=`, so a split on the last one truncates it.
`:os.getenv/1`, by contrast, answers the value alone (or the atom `false`), so
the two arities have genuinely different shapes despite the shared name.

`Trusted.Env.names/0` splits on the first separator (`name_of_entry/1`), and its
`## Trust:` block records the flat-string contract explicitly — which is how the
mistake of documenting it as `{name, value}` pairs was caught.

### Environment text and invalid names

Environment values are **OTP-decoded text**, not access to the original native
byte sequence. OTP may apply a fallback conversion to invalid native bytes
before Cure sees them. Neither `get/1` nor `get_checked/1` claims to detect
invalid UTF-8 in that original byte sequence; strict byte validation remains a
property of `Trusted.File.read/1`, not of the environment API.

Each read captures one `:os.getenv/1` result and decodes that same value. A
concurrent update or deletion can change the next read, but cannot turn the
current result into a malformed `String`. Unset and empty values remain
distinct: `None()` versus `Some("")`.

Empty names and names containing `=` or NUL are rejected before the OTP call.
`get_checked/1` returns `Error(IoError(:badarg))`; the convenience APIs return
`None()` from `get/1` and `false` from `has?/1`. The checked API retains its
existing `Result(Option(String), FileError)` signature.

### On `local`

The trusted layer writes its raw boundary at `local fn` to say *this is not the
public surface*, and `cure audit trust` enforces that no public function
returns a bare `Tuple` or `Binary`. Note that `local fn` is a **source-level**
visibility marker: the current emitter still exports the function from the
BEAM (the same is true of `Std.Io`'s `raw_put_chars/1`). So `local` is a
contract on *callers written in Cure*, not a runtime access barrier. The
totality guarantee is enforced by the audit and by the fact that every public
wrapper decodes before it projects — not by the export list.

## Using it

```cure
mod Day1
  use Std.Io
  use Std.String
  use Std.Result
  use Trusted.File

  ## Total: a missing or unreadable input answers `0`, and the type says so.
  fn solve_file(path: String) -> Int =
    match read(path)
      Ok(raw)  -> Std.String.length(raw)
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
with their `.trust` baselines by `mix cure.bundle_stdlib`, mirroring
`lib/std/` → `priv/std/`. Bundling compares contents rather than trusting
timestamps, so source and contract edits cannot be skipped within one
filesystem timestamp tick. They are
swept as part of the **foundation** stage — `Trusted` has no proof stage to
run, so a separate sweep would pay a second cold cost for nothing — and land in
the same `kind: :stdlib` artifact set as `Std.*`. That is what lets
`Cure.Trusted.*.beam` ride along with the stdlib in every release without extra
plumbing.

Resolution follows the same candidate chain as the foundational stdlib:
checkout, bundled `priv/trusted`, `CURE_HOME`, launcher home, legacy cwd. So
`use Trusted.File` works from a development checkout, a bundled release, and
an escript alike.

An explicit `:trusted_source_dir` application setting overrides trusted-source
discovery; otherwise a configured `:stdlib_source_dir` also selects its sibling
`trusted` tree when present. `CURE_LIB` selects the corresponding installed
source trees. Audit lookup uses the same namespace-specific candidate order as
the compiler and matches declared module identities, not filenames. Duplicate
identities within the winning source tree fail rather than choosing an
arbitrary file. The default trust check audits the active trusted installation,
not whichever directory happens to be the current working directory.

The supported layout is flat: each trusted source and its baseline live
directly in the trusted directory. Nested `.cure` files are rejected by the
gate rather than silently omitted.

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
