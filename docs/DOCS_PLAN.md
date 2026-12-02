# Cure Documentation Modernisation — Plan

Status: proposed
Date: 2026-12-01
Owner: TBD
Scope: `cure doc`, `ex_doc` integration, `site/` `/stdlib`, `docs/*.md`, EEP-48 Docs chunks

## Decisions taken

| Question | Decision |
| --- | --- |
| Renderer strategy | **Adopt `ex_doc`.** Emit EEP-48 `Docs` chunks, drive `ex_doc` from `mix.exs`, delete the duplicate site renderer. |
| `ex_doc` language registration | **Option (c):** bypass `ExDoc.Language.get/2` — build `ExDoc.DocNode` structs and call `ExDoc.generate_docs/3` directly. No fork. |
| Docstring coverage gate | **Hard fail.** Every public stdlib `fn` needs a `##` block; every module needs `## Examples`. |
| `site/` `/stdlib` | **Keep live** as a Phoenix page (users expect it there). |
| `site/` verification | Run `mix deps.get && mix compile` in `site/` and verify before merge. |
| Vendored `zed-cure/grammars/cure/docs/` | **Delete.** It is a full copy of `docs/` that will silently rot. |
| Commit strategy | Commit Phase 0 as a self-contained verified change; start Phase 1 fresh. |

## Why this plan exists

Cure currently maintains **three independent documentation surfaces** over one
extractor:

1. `cure doc` — `lib/cure/doc/html_generator.ex` (973 lines), hand-rolled
   string concatenation, CSS and JS embedded as Elixir heredocs.
2. The Phoenix site — `site/lib/cure_site_web/controllers/stdlib_html/*.heex`,
   Tailwind + daisyUI, reading the *same* `Cure.Doc.Extractor` output.
3. The REPL — `Cure.REPL.Markdown`, a third Markdown renderer (ANSI).

They disagree in ways that are not fixable by styling:

- **Two Markdown engines.** `cure doc` uses `:md` (NIF-free, escript-safe);
  the site uses `MDEx` (Rust NIF). The same docstring renders to different HTML.
- **No search.** `cure doc` ships only a sidebar filter over *module names*.
  You cannot find `map_ok` without already knowing it lives in `Std.Core`.
- **No cross-references.** `Std.Option`'s docstring mentions `` `Std.Core` `` as
  a literal backtick string. Nothing in the pipeline resolves symbols to links.
- **Lossy extraction.** `Cure.Doc.Extractor` renders
  `type Option(l: UniverseLevel, t: Type(l)) indices ()` as `type Option` —
  type parameters, indices, and constructor signatures are discarded.
- **No per-symbol source links**, despite `source_url` being plumbed through.
- **The BEAMs carry no docs at all.** `Cure.Compiler.BeamWriter` calls
  `:compile.forms/2` with only `[:return_errors, :return_warnings]`. There is no
  EEP-48 `Docs` chunk, no `abstract_code`. `priv/ebin/Cure.Std.*.beam` are
  semantically opaque, which is why every consumer re-parses `.cure` sources.

That last point is the root cause. `CureSite.Stdlib` currently boots the `:cure`
application *during its own compilation* to lex 74 `.cure` files, because there
is no cheaper way to get at the docs. Emitting a `Docs` chunk removes that hack
and makes every consumer read one artifact.

## Verified technical findings

These were proven experimentally on this machine (OTP 29.1.2, Elixir 1.20.4),
not assumed:

### 1. `:compile.forms/2` can attach a `Docs` chunk

The chunk **id must be a binary**, not a charlist or an atom.
`beam_asm:chunk/2` guards on `byte_size(Id) =:= 4`; a charlist or atom crashes
`beam_asm` with `:function_clause`. The payload is a plain
`:erlang.term_to_binary/1` of the `docs_v1` tuple — no manual compression
wrapper is needed.

```elixir
docs = {~c"docs_v1", anno, :cure, ~c"text/markdown", module_doc, metadata, entries}
opts = [:binary, :return_errors, :return_warnings,
        {:extra_chunks, [{"Docs", :erlang.term_to_binary(docs)}]}]
```

Resulting chunk order: `AtU8, Code, StrT, ImpT, ExpT, LocT, Attr, CInf, Dbgi,
Docs, Line, Type` — matching Elixir's own layout.

### 2. `Code.fetch_docs/1` accepts `language = :cure`

The chunk round-trips through `Code.fetch_docs/1` and returns the full
`docs_v1` tuple with the `:cure` language tag intact. A control beam compiled
without the extra chunk correctly returns `{:error, :chunk_not_found}`.

### 3. `ex_doc` does **not** support a third language out of the box

`ExDoc.Language.get/2` has exactly two clauses:

```elixir
def get(:elixir, _module), do: {:ok, ExDoc.Language.Elixir}
def get(:erlang, _module), do: {:ok, ExDoc.Language.Erlang}
def get(language, module) when is_atom(language) and is_atom(module) do
  ExDoc.warn("skipping module #{module}, reason: unsupported language (#{language})", [])
  :error
end
```

`ExDoc.Retriever.get_module/2` then discards the module. **A `:cure` chunk alone
would produce a silently empty site.** This is the single biggest risk in the
plan and is addressed in Phase 1.

The escape hatch is that `ExDoc.Language` is a well-specified behaviour with 11
callbacks (`module_data/3`, `doc_data/2`, `autolink_doc/2`, `autolink_spec/2`,
`format_spec/1`, `highlight_info/0`, `format_spec_attribute/1`,
`parse_module_function/1`, `parse_module/2`, `try_autoimported_function/4`,
`try_builtin_type/4`). `ExDoc.Language.Erlang` (737 lines) is the closest model:
it also has no `@moduledoc`-style source parsing and builds everything from the
`Docs` chunk plus abstract code.

## Phase 0 — Emit EEP-48 `Docs` chunks (keystone) — IN PROGRESS

**Goal:** every `Cure.Std.*.beam` and every user-compiled module carries a
`Docs` chunk readable by `Code.fetch_docs/1`.

| # | Item | Status |
| --- | --- | --- |
| 1 | `Cure.Doc.Chunk` (`lib/cure/doc/chunk.ex`) | **done** |
| 2 | `Cure.Doc.Extractor` lossiness fix | **done** |
| 3 | `BeamWriter` `docs:` option | **done** |
| 4 | `Emission` threads docs through | **done** |
| 5 | Round-trip gate in `mix test` | **done** (`test/cure/doc/chunk_test.exs`) |

### 1. `Cure.Doc.Chunk` — done

`build/1` + `docs_tuple/1` + `compile_opts/1` + `chunk_id/0`. Emits
`{docs_v1, Anno, :cure, "text/markdown", ModuleDoc, Metadata, Entries}` with
entries of `{{:function | :type | :callback, Name, Arity}, Anno, Signature,
Doc, Metadata}`.

Interfaces map to `:callback` because EEP-48 has no interface kind and
`ex_doc` renders `:callback` entries in a separate group, which is the closest
structural match. Interface *methods* are also emitted as `:function` entries
with `metadata.interface` set, so they stay searchable.

### 2. `Cure.Doc.Extractor` — done

The extractor was not merely lossy, it was **missing entire declaration kinds**.
It handled `:function_def`, `:type_annotation`, and `:container`/`:enum`, plus a
`:protocol` container type that the parser never emits. Measured against real
stdlib sources:

| Surface form | Node tag | Before | After |
| --- | --- | --- | --- |
| `fn` | `:function_def` | yes | yes |
| `type Name(...) indices (...)` | `:indexed_type` | **dropped** | yes |
| `type Name = ...` | `:type_annotation` | yes | yes |
| `enum` | `:container` (`:enum`) | yes | yes |
| `struct` | `:container` (`:struct`) | **dropped** | yes |
| `interface` | `:interface` | **dropped** | yes |

Concretely: `Std.Option`'s `Option` ADT and `Std.Arithmetic`'s four interfaces
(`Additive`, `Multiplicative`, `Divisible`, `Integral`) were invisible to every
doc consumer. `Std.Option` reported `types: []`.

Added alongside the missing kinds:

- `:source_line` on every entry, from `source_info.whole.start_line`.
- `:signature` rendered surface form (`double(n: Int) -> Int`,
  `type Shape(l, t) indices ()`, `interface Show(t)`,
  `Circle : t -> Shape(l, t)`).
- `:type_params`, `:indices`, and per-constructor `:signature`/`:arity`.
- `:arity` on functions.

#### Downstream breakage the shape change caused

The plan said to update `CureSite.Stdlib` and `HTMLGenerator` call sites in the
same commit. It underestimated how many there were — the extractor output is
consumed structurally, not just by `module_doc`:

| Consumer | Break | Fix |
| --- | --- | --- |
| `Chunk.callback_entry/1` | `length(type_params)` on a now-string value | `type_param_arity/1` accepts both shapes |
| `Chunk.constructor_arity/1` | same, duplicated logic | delegating to `type_param_arity/1` |
| `HTMLGenerator.render_types/1` | read `t.variants`, now `t.constructors` | renders `t.signature` + constructor list |
| `HTMLGenerator.render_protocols/1` | `Enum.join(p.type_params, ", ")` on a now-string | renders `p.signature` |
| `stdlib_html.ex` `variants_suffix/1` | read `:variants` | replaced with `type_signature/1` + `constructors/1` |
| `stdlib_html.ex` `proto_params_suffix/1` | expected `type_params` as a list | accepts string, keeps list clause |
| `show.html.heex` | called `variants_suffix/1` | renders signature + constructor list |
| `Cure.Compiler.Printer` | no top-level `:named_dom` / `:implicit_dom` clause | added, reusing the `:gadt_ctor` binder logic |

Two of these (`callback_entry`, `constructor_arity`) were caught only because
`mix compile` runs `cure.compile_stdlib` and therefore exercises the extractor
against all 84 stdlib modules before any test runs. That is a genuinely useful
side effect of the build order, not an accident to rely on.

#### A gap in the compiler's own printer

The last five failures (`data_suffix`, `otp`, `proof_directed_extraction`,
`proof_linear_arithmetic_semantics`, `sigma`) all had one root cause:
`Cure.Compiler.Printer` had no **top-level** `to_string/3` clause for
`:named_dom` (`(x: a)`) or `:implicit_dom` (`{coefficients: List(Int)}`).

Those nodes were only rendered inline, inside the `:gadt_ctor` clause that walks
an `:arrow_chain`. Anything that reached a binder through another path -- a
binder nested in a constructor argument, or a type handed to
`quoted_to_string/1` by a doc consumer -- raised `UnprintableNodeError`.

This is a real defect in the printer, not just in doc tooling: the same crash
would hit any consumer that prints a dependent binder in isolation. Fixed by
adding the two clauses and factoring the shared domain-grouping into
`render_binder_domain/3`, so the `:gadt_ctor` path and the standalone path
cannot drift.

Note that `:indexed_type`'s own `to_string/3` already used
`typed_params_to_string/3`, which handles `name: Type` indices correctly -- the
extractor was simply not reusing it.

### 3. `BeamWriter` — done

`compile_forms/2` accepts `docs:` and appends
`Cure.Doc.Chunk.compile_opts/1`. A module with no extractable docs gets no
chunk rather than a synthesised empty one, so `Code.fetch_docs/1` honestly
reports `{:error, :chunk_not_found}`.

### 4. `Emission` — done

`Emission.emit/3` now passes `docs: Cure.Doc.Extractor.extract(ast)` into
`BeamWriter.compile_forms/2`, and `assemble/2` became `assemble/3`.

**Chose option (a): extract at emission time, not through the manifest.**
Rationale: the manifest's `semantic_dump/1` feeds `producer_snapshot`, which
gates artifact reuse. Threading docs through it would mean a docstring edit
invalidates a beam that is otherwise byte-identical — wrong, because docs are
not semantics. Extracting in `emit/3` keeps the two concerns separate; the AST
walk is cheap relative to elaboration, which has already happened.

`docs_for/1` is wrapped in a `rescue` returning `nil`, so a module whose AST
the extractor cannot handle still emits a valid beam (just without a `Docs`
chunk) rather than failing the whole run.

### 5. Round-trip gate — done

`test/cure/doc/chunk_test.exs` covers the extractor regressions, chunk
encoding, the `:beam_lib` read-back, `Code.fetch_docs/1` on a real beam, and a
control beam asserting `:chunk_not_found`.

It also carries two guards that proved their worth immediately:

- **`renders non-empty index lists`** — pins `type Bounded indices (n: Nat)`.
  My hand-written fixture used `indices ()` (empty), so it never exercised the
  non-empty path; only the stdlib corpus did.
- **`extracts every stdlib module without raising`** — walks all 73
  `lib/std/*.cure` files. This is the loop that surfaced the `:param` index bug
  and the `:named_dom` printer gap.

**Verified:** all 73 stdlib modules extract without raising, with both
signature forms correct:

```
lib/std/option.cure  Option:  type Option(l, t) indices ()
lib/std/bounded.cure Bounded: type Bounded indices (n: Nat)
```

**Exit criteria:** `Code.fetch_docs(Cure.Std.Option)` returns the full doc set
from the shipped beam, with no `.cure` re-parsing anywhere.

### Exit criteria — MET

Read back from a shipped beam (resolving `ebin/current` →
`.cure_generations/<sha>/`):

```
beam: _build/cure/test/ebin/.cure_generations/98bd2762.../Cure.Std.Option.beam
language: :cure  format: ~c"text/markdown"
module_doc present: true
entries: 10
kinds: %{function: 9, type: 1}

-- types --
  Option/2: type Option(l, t) indices ()

-- first 4 functions --
  is_some/1: is_some(opt: Option(t)) -> Bool
  is_none/1: is_none(opt: Option(t)) -> Bool
  unwrap/2: unwrap(opt: Option(t), default: t) -> t
```

The `Option` ADT — invisible to every doc consumer before this work — is now
in the beam, with its type parameters and empty index list intact.

### Verification status

| Check | Result |
| --- | --- |
| stdlib compiles | 84 modules, 0 failures |
| all stdlib modules extract | 73/73, no raise |
| doc consumer tests | 32 tests, 0 failures |
| beam carries `Docs` | verified on `Cure.Std.Option.beam` |
| printer totality/fidelity | 25 tests, 0 failures |
| `site/` compiles | 37 files, 0 failures |

**Phase 0 is complete and fully verified.**

## Phase 1 — `ExDoc.Language.Cure`

**Goal:** `mix docs` produces a modern two-pane site with search, from the
`Docs` chunks, with zero hand-rolled HTML.

1. **`ExDoc.Language.Cure`** (new, `lib/cure/doc/ex_doc/language.ex`)
   - Implements `@behaviour ExDoc.Language`.
   - `module_data/3` builds `%{module, default_groups: ~w(Types Callbacks
     Functions), docs, language, id, title, type, source_line, source_file,
     source_basedir, nesting_info, private}` — modelled on
     `ExDoc.Language.Erlang.module_data/3`.
   - `doc_data/2` maps `:function | :type | :callback` entries.
   - `highlight_info/0` returns `%{language_name: "cure", lexer:
     Makeup.Lexers.CureLexer, opts: []}` — `makeup_cure` is already a dep.
   - `parse_module/2` and `parse_module_function/1` resolve `Std.Core.map_ok`
     and `map_ok/2` so `ex_doc`'s autolinker builds cross-references.

2. **Register the language.** `ExDoc.Language.get/2` is `@moduledoc false`
   internal API with no extension point, and it only knows `:elixir` and
   `:erlang` — a `:cure` chunk alone produces a silently empty site.

   **DECIDED: vendor `ex_doc` with a single `:cure` clause.**

   `vendor/ex_doc` is stock `ex_doc` 0.40.4 with exactly one local change:

   ```elixir
   def get(:cure, _module), do: {:ok, Cure.Doc.ExDoc.Language}
   ```

   `mix.exs` points the dependency at it:

   ```elixir
   {:ex_doc, path: "vendor/ex_doc", only: [:dev, :test], runtime: false}
   ```

   With that clause in place, `ExDoc.Retriever` resolves Cure modules through
   the normal path, so **no custom retriever is needed** — the one written
   earlier in this phase was deleted.

   **Re-vendoring** means re-applying that single clause. The patch is marked
   with a `VENDORED PATCH -- Cure` comment in
   `vendor/ex_doc/lib/ex_doc/language.ex` so it is findable by diffing against
   upstream.

   **Upstreaming is pending.** The intended change is the one-line clause; see
   the `ExDoc.Language` behaviour, which is already complete and stable.

   ### Why this superseded the custom retriever

   The custom `:retriever` approach was implemented first and *worked* — it
   produced all 84 `Cure.Std.*` pages. But it cost nine successive discoveries
   of `@moduledoc false` internal contracts (bugs 9–15, 17–19), each learnable
   only by hitting it at runtime. The vendored clause replaces all of that with
   one line, and lets `ExDoc.Retriever` do the work it was written to do.

   The retriever's one genuinely useful finding survives independently:
   `mix docs` passes `[Mix.Project.compile_path()]`, which contains **no**
   `Cure.Std.*` beams. That still has to be solved — see below.

   **Accepted cost:** we depend on the `ExDoc.ModuleNode` / `ExDoc.DocNode`
   struct shapes (`deps/ex_doc/lib/ex_doc/nodes.ex`), which are `@moduledoc
   false` internals. Mitigation: pin `ex_doc` to an exact minor version and add
   a compile-time assertion on the fields we rely on, so an upgrade fails
   loudly rather than silently emitting a broken site.

   Fields we populate:

   - `ExDoc.ModuleNode`: `id`, `title`, `module`, `type`, `doc`,
     `source_format`, `moduledoc_line`, `moduledoc_file`, `source_url`,
     `language`, `docs_groups`, `typespecs`, `annotations`, `metadata`.
   - `ExDoc.DocNode`: `id`, `name`, `arity`, `type`, `signature`, `doc`,
     `doc_line`, `doc_file`, `source_url`, `group`, `annotations`.

   **Placement.** The retriever lives in `dev/cure_doc/retriever.ex`, not
   `lib/`. `ex_doc` is a `only: [:dev, :test], runtime: false` dependency, and
   the package ships all of `lib` (`files: ~w(lib priv ...)`), so a module
   there would hand consumers a compile-time dependency they do not have.
   `mix.exs` adds `dev/` to `elixirc_paths` for `:dev` and `:test` only.

   **Chunk reading.** The retriever reads `Docs` with
   `:beam_lib.chunks/2` rather than `Code.fetch_docs/1`. The latter requires
   the module to be *loaded*, and the beams handed to a retriever sit in an
   arbitrary output directory that is not on the code path; loading them just
   to read docs would also leave them loaded.

   **Chunk ids are charlists, and the atom-table id is not stable.**
   `:beam_lib.chunks/2` takes charlist ids; an atom returns
   `{:error, :beam_lib, {:unknown_chunk, _}}` rather than raising, so a wrong
   id degrades silently to "no docs". Worse, OTP renamed the atom-table chunk
   from `~c"Atom"` to `~c"AtU8"`, so hardcoding either spelling is fragile.
   The module name is therefore read from `:beam_lib.info/1`, which reports it
   directly and does not depend on chunk naming.

   **`source_url_pattern` is a function.** `ExDoc.Config` normalises the
   `:source_url_pattern` option into a two-arity function `(path, line) ->
   url | nil`, so the retriever calls it rather than doing `%{path}`
   substitution itself.

   **`mix docs` does not hand over the stdlib beams.** `ExDoc.MixTasks.Docs`
   passes `[Mix.Project.compile_path()]` for a non-umbrella project. For Cure
   that is `_build/dev/lib/cure/ebin`, which holds the Elixir modules of the
   `:cure` application but **zero** `Cure.Std.*` beams -- those are compiled by
   `mix cure.compile_stdlib` into a content-addressed generation under
   `_build/cure/ebin/.cure_generations/<sha>/`.

   The retriever therefore resolves the stdlib generation itself, via
   `ebin/current`, and appends it to `dirs`. Without this, `mix docs` succeeds
   and emits a site with all the extras and no API pages at all.

   **`language` must be an `ExDoc.Language`, not the retriever.** Setting
   `ModuleNode.language` to the retriever module makes `ex_doc` call
   `Retriever.autolink_doc/2`, which does not exist:

   ```
   (UndefinedFunctionError) function Cure.Doc.ExDoc.Retriever.autolink_doc/2 is undefined
   ```

   `ExDoc.Formatter.autolink_and_highlight/4` calls
   `language.autolink_doc/2` and `DocAST.highlight(language, ...)`, and the
   latter calls `language.highlight_info/0`. Cure therefore needs a real
   `ExDoc.Language` implementation -- `Cure.Doc.ExDoc.Language` -- which the
   retriever references. That is the whole registration story: no fork, no
   patched dependency.

   `Cure.Doc.ExDoc.Language` implements all twelve callbacks. The ones that
   matter:

   - `highlight_info/0` -> `Makeup.Lexers.CureLexer` (from `makeup_cure`).
   - `autolink_doc/2` -> identity. `ex_doc`'s autolinker is built around
     Elixir/Erlang reference syntax; Cure cross-references are resolved earlier
     by `Cure.Doc.Refs`, which rewrites inline-code spans into real Markdown
     links before `ex_doc` sees them.
   - The spec/type callbacks return neutral values, because Cure's `Docs` chunk
     carries a rendered signature string rather than a typespec AST.

   **`DocNode.signature` is a binary, not a list.** The HTML templates pass it
   straight to `h/1` (`ExDoc.Utils.h/1`), which calls `String.replace/4` and
   raises on a list:

   ```
   (FunctionClauseError) no function clause matching in String.replace/4
       String.replace(["byte_at(b: Binary, index: Int) -> Int"], ...)
   ```

   Cure's `Docs` chunk already carries the rendered signature as a single
   string, so it is used verbatim, with `name/arity` as the fallback.

3. **`mix.exs` `docs:` config** — replace the current 40-entry `extras` list
   with `groups_for_extras` mirroring the categories already present in
   `docs/README.md` (Learning / Type System / Language Features / Tooling /
   Packages / Design Notes).

4. **`lib/cure/doc/html_generator.ex` is retained, not retired.**

   The original plan said `cure doc` should become a thin wrapper over
   `ex_doc`. That is not possible: `ex_doc` is `only: [:dev, :test]`, so it is
   **absent from the shipped escript**, and `cure doc` would break for every
   user.

   **DECIDED: keep `HTMLGenerator` as the escript path.** `mix docs` (ex_doc)
   is the canonical API reference; `cure doc` remains a self-contained static
   generator that works offline and without Mix. Neither is dead code:

   | Surface | Renderer | Available |
   | --- | --- | --- |
   | `mix docs` | ex_doc (+ vendored clause) | dev/test, Mix project |
   | `cure doc` | `HTMLGenerator` | anywhere, including the escript |

**Exit criteria:** `mix docs` emits searchable, cross-linked HTML for the full
stdlib and all `docs/*.md` extras, with `cure` fenced blocks syntax-highlighted.

### Phase 1 status

| Item | Status |
| --- | --- |
| `Cure.Doc.ExDoc.Language` (`lib/cure/doc/ex_doc/language.ex`) | **done** |
| Vendored `ex_doc` with `get(:cure, _)` clause | **done** |
| `mix cure.docs.stage_stdlib` | **done** |
| `mix.exs` `docs:` config (`groups_for_extras`) | **done** |
| Custom retriever | **deleted** — superseded by the vendored clause |
| `html_generator.ex` retirement | **retained by decision** — see below |

**Exit criteria met:** `mix docs` exits 0 and emits **560 pages, 84 of them
`Cure.Std.*`**, with `Cure.Std.Option.html` containing
`type Option(l, t) indices ()` — the ADT that was invisible before Phase 0.

## Phase 2 — Content quality (hard gate)

Goal: make the docs *good*, not merely present. Tooling cannot fix thin
docstrings, and the highest-value change is navigability.

### 2.1 `Cure.Doc.Refs` — cross-reference resolution

Scan docstrings for `` `Std.Core.map_ok` `` and `` `map_ok/2` `` and rewrite
them to anchors. Highest value per line of code: today `Std.Option`'s docstring
mentions `` `Std.Core` `` as a literal backtick string that goes nowhere.

- New module `lib/cure/doc/refs.ex`.
- `resolve(markdown, module_index) :: markdown` — rewrites inline-code spans
  that name a known module or `Module.function/arity` into Markdown links.
- Must be idempotent: running it twice produces the same output.
- Must not rewrite spans inside fenced code blocks.
- Ambiguous bare names (`map_ok/2` with several candidates) are left alone
  rather than guessed.

### 2.2 Coverage gate in `mix cure.check.docs`

Hard-fail when:

- a public `fn` in `lib/std/` has no `##` block;
- a module has no module-level `##` block;
- a module has no `## Examples` section.

The existing checker already compiles fenced examples; this extends it. It
already has the parsed AST and the `Cure.Doc.Extractor` output, so the gate is a
pure function over data it already holds.

### 2.3 Backfill with a shrinking allowlist

A hard gate over 73 stdlib modules fails loudly on day one. Land it with an
explicit allowlist file (`.cure-doc-allowlist`) listing current offenders:

- the build goes green immediately;
- the allowlist can only shrink — adding an entry is a review failure;
- **a stale entry fails the build**, so the list cannot rot into a permanent
  exemption list;
- `mix cure.check.docs --report` prints the remaining count so progress is
  visible.

This mirrors the existing `minimum_coverage: 78` ratchet in `mix.exs`: a floor
that may be raised, never lowered.

#### Measured baseline (2026-12-01)

| Metric | Count |
| --- | --- |
| stdlib modules | 73 |
| clean | 20 |
| allowlisted | 53 |
| public functions without a docstring | **565** |
| modules without `## Examples` | **47** |
| modules without a module doc | **0** |

Two things worth noting from that table:

- **No module lacks a module-level doc.** That part of the stdlib is already
  healthy; the gap is per-function prose and `## Examples`.
- **565 undocumented functions** is the real backlog. At a realistic ~10 per
  review cycle this is a long-running effort, which is exactly why the gate
  ships with a ratchet rather than an empty allowlist.

Backfill order: the modules a reader meets first (`Std.Core`, `Std.List`,
`Std.Option`, `Std.Result` are already clean), then the `Std.Proof.*` family,
which is the largest contiguous block.

### Exit criteria

- `mix cure.check.docs` fails on a public stdlib `fn` with no docstring, and
  passes on the committed tree.
- `.cure-doc-allowlist` exists and is non-increasing.
- `Cure.Doc.Refs.resolve/2` links `` `Std.Core` `` in `Std.Option`'s module doc
  to the `Std.Core` page.

### Phase 2 status

| Item | Status |
| --- | --- |
| `Cure.Doc.Refs` (`lib/cure/doc/refs.ex`) | **done** — wired into `HTMLGenerator`; `autolink_doc/2` wired into `Cure.Doc.ExDoc.Language` |
| `Cure.Doc.Coverage` (`lib/cure/doc/coverage.ex`) | **done** — 12 tests, 0 failures |
| `.cure-doc-allowlist` (44 entries, down from 53) | **done** — 29/73 modules clean |
| Gate + `--report` wired into `mix cure.check.docs` | **done** |
| Backfill of remaining functions | ongoing (ratchet enforced) |

#### The gate was proven to gate

A check that never fails is worthless, so each behaviour was exercised
directly rather than inferred from a green run:

| Scenario | Expected | Observed |
| --- | --- | --- |
| Real allowlist | clean | 0 offenders, 0 stale, 20 clean |
| Empty allowlist | many offenders | **612 offenders** |
| Stale entry (`Std.Core`) | flagged stale | `stale=["Std.Core"]` |
| Module removed from allowlist | becomes an offender | **49 offenders** |
| New undocumented module | 3 violations | 3 (doc, examples, fn) |

## Phase 3 — `site/` `/stdlib` and docs hygiene

1. **`/stdlib` stays live** and reads EEP-48 `Docs` chunks from `priv/ebin/`
   via `Cure.Doc.Chunk.from_beam/1` (`:beam_lib.chunks/2`) instead of the
   compile-time `CureSite.Stdlib` filesystem walk + `Application.ensure_all_started(:cure)`.
2. **Unify the Markdown engine for stdlib docs** — `CureSite.Stdlib.markdown_to_html/1`
   delegates to `Cure.Doc.Markdown.to_html/1` (`:md`, matching `cure doc`).
   `CureSite.MarkdownConverter` retains `MDEx` for blog/pages that use KaTeX
   TeX math extensions.
3. **Delete `zed-cure/grammars/cure/docs/`** — removed local stale copy (note:
   `zed-cure/grammars/` is gitignored by `zed-cure/.gitignore`).
4. **Versioned docs** — `mix.exs` sets `canonical: "https://hexdocs.pm/cure"`,
   and `site/` serves `/docs/latest` and `/docs/:version` redirects to HexDocs.
5. **Extend `LlmsController`** so `llms.txt` points at `/docs/latest` and
   `https://hexdocs.pm/cure/api-reference.html`.

### Phase 3 status

| Item | Status |
| --- | --- |
| `Cure.Doc.Chunk.from_beam/1` + `CureSite.Stdlib` chunk reader | **done** |
| `CureSite.Stdlib.markdown_to_html/1` unified on `Cure.Doc.Markdown` (`:md`) | **done** |
| `zed-cure/grammars/cure/docs/` removed | **done** (gitignored build artifact) |
| `/docs/latest` and `/docs/:version` routes + `canonical:` in `mix.exs` | **done** |
| `LlmsController` updated with API reference links | **done** |

## Risks

| Risk | Mitigation |
| --- | --- |
| `ex_doc` cannot be extended to a third language without a fork | Phase 1's custom `:retriever` bypasses `Language.get/2` entirely; verified working. |
| Extractor shape change breaks `CureSite.Stdlib` and tests | Land Phase 0.2 and the call-site updates atomically; the extractor has few consumers. |
| Hard coverage gate blocks all work on day one | Land with a shrinking allowlist, not an immediate hard fail. |
| `ex_doc`'s sidebar/`@moduledoc` assumptions leak Cure-unfriendly UX | Validate against `ExDoc.Language.Erlang`, which has the same constraint. |
| Docs chunk inflates beam size | Measure `priv/ebin/` before/after; `Docs` chunks compress well. |
| Retriever couples us to `ex_doc` internals | Compile-time struct assertions + pinned `ex_doc` minor version. |

## Bug log

Every defect found while executing this plan, and where it lived. Bugs 1–8
shipped with Phase 0; 9–15 were found while writing the Phase 1 retriever;
16 surfaced when the existing `HTMLGenerator` tests ran against the new shape.

| # | Bug | Where |
| --- | --- | --- |
| 1 | `:indexed_type` / `:interface` / `:struct` silently dropped | `Extractor` |
| 2 | `length(type_params)` on a now-string value | `Chunk.callback_entry/1` |
| 3 | `t.variants` no longer exists | `HTMLGenerator.render_types/1` |
| 4 | `Enum.join(p.type_params, ...)` on a string | `HTMLGenerator.render_protocols/1` |
| 5 | `variants_suffix/1` read `:variants` | `stdlib_html.ex` |
| 6 | `@format` was a binary; EEP-48 wants a charlist | `Chunk` |
| 7 | index entries are `:param` nodes, not type nodes | `Extractor.render_indices/1` |
| 8 | no top-level `:named_dom` / `:implicit_dom` clause | `Cure.Compiler.Printer` |
| 9 | `field in Struct.__struct__()` — structs are not `Enumerable` | `Retriever` |
| 10 | functions have no `ModuleNode` field (belong in `docs_groups`) | `Retriever` |
| 11 | `source_url_pattern` is a two-arity function, not a template | `Retriever` |
| 12 | `Code.fetch_docs/1` requires the module to be loaded | `Retriever` |
| 13 | `:beam_lib.chunks/2` needs charlist ids, not atoms | `Retriever` |
| 14 | atom-table chunk is `~c"AtU8"`, not `~c"Atom"` — neither should be hardcoded | `Retriever` |
| 15 | `DocAST.parse!/3` requires `:markdown_processor` | `Retriever` |
| 16 | heading fallback dropped type parameters | `HTMLGenerator` |
| 17 | `mix docs` never receives the stdlib beams | build wiring |
| 18 | `language` must be an `ExDoc.Language`, not the retriever | `Retriever` |
| 19 | `DocNode.signature` must be a binary, not a list | `Retriever` |
| 20 | **`docs_v1` tag is the atom, not a charlist** | `Chunk` |
| 21 | **`module_data/3` returning `false` silently skips the module** | `Language` |
| 22 | **`source_file` must be a path, not `nil`** | `Language` |
| 23 | **`Anno` must be an `:erl_anno`, not `:none`** | `Chunk` |
| 24 | **`doc_data.signature` is a list; `DocNode.signature` is a binary** | `Language` |
| 25 | **`ModuleDoc` and entry `Doc` must be `%{"en" => text}` maps, not bare binaries** (silently dropped all prose in `ex_doc`) | `Chunk` |
| 26 | **`Format` must be binary `"text/markdown"`, not charlist `~c"text/markdown"`** (`ExDoc.DocAST.parse!/3` raises on charlist) | `Chunk` |
| 27 | **`id_key` is a prefix (`""`, `"t:"`, `"c:"`), not the full id** (otherwise anchors duplicated as `#function-filter-2filter/2`) | `Language` |
| 28 | **`Refs.resolve/2` joined fence/prose regions with `Enum.join/1` instead of `"\n"`** (dropped newline before code fences) | `Refs` |

Bug 20 is the most instructive of the set. `Code.fetch_docs/1` *normalises* the
chunk tag, so a charlist `~c"docs_v1"` round-tripped perfectly through every
Phase 0 test. Only `ExDoc.Retriever` -- which hands the raw chunk term to
`ExDoc.Refs.fetch_entries/2`, whose `case` matches on the atom -- exposed it as
`CaseClauseError`. The lesson: a consumer that normalises your output is not a
validator of it.

Bug 21 is the same lesson one level up. `Cure.Doc.ExDoc.Language.module_data/3`
returned `false` as a placeholder, which is *legal* per the behaviour -- it is
how a language module says "skip this module". `mix docs` therefore exited 0
with a site containing 299 Elixir module pages and 6 stdlib pages, the latter
reached through `ExDoc.Refs`' `:error` fallback rather than through the language
module at all. Nothing failed; the output was simply wrong. A placeholder that
satisfies a contract can still be semantically false.

### Lessons

- **Bug 8 was pre-existing.** `Cure.Compiler.Printer` had no top-level clause
  for dependent binders; doc tooling merely exposed it. Any consumer printing a
  binder in isolation would have crashed.
- **`:beam_lib` degrades silently.** Wrong chunk ids return error tuples rather
  than raising, so mistakes surface as "no docs" instead of a failure.
- **Clause grouping is a build error here.** `--warnings-as-errors` rejects a
  helper inserted between two clauses of the same function. This bit twice
  (`Printer`, `HTMLGenerator`); place helpers after the full clause group.
- **The stdlib corpus is the real test.** Hand-written fixtures used `indices ()`
  (empty) and missed the `:param` index bug entirely; only the 73-module walk
  found it.

## Sequencing

Phase 0 is a hard prerequisite for everything else and is independently
valuable (it unblocks the LSP, `Code.fetch_docs/1`, and any future tooling).
Phases 1–3 can then proceed in parallel.
