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
   internal API with no extension point. Options, in order of preference:
   - **(a)** Upstream a one-line clause to `ex_doc`:
     `def get(:cure, _), do: {:ok, ExDoc.Language.Cure}`. Cleanest; needs a PR.
   - **(b)** Vendor a patched `ex_doc` via a `path:`/`github:` dep. Works today,
     costs an upgrade burden.
   - **(c)** Bypass `ExDoc.Language.get/2` by generating the `ExDoc.Retriever`
     node list ourselves and calling `ExDoc.generate_docs/3` directly with
     pre-built nodes. No fork, but couples us to `ExDoc.DocNode` struct shape.
   - **DECIDED: (c).** Build `ExDoc.DocNode` structs ourselves and call
     `ExDoc.generate_docs/3` directly. No fork, works today.

     **Accepted cost:** we depend on `ExDoc.DocNode`'s struct shape, which is
     not a public contract. Mitigation: pin `ex_doc` to an exact minor version
     and add a compile-time assertion that the struct has the fields we rely
     on, so an `ex_doc` upgrade fails loudly rather than silently emitting a
     broken site.

3. **`mix.exs` `docs:` config** — replace the current 40-entry `extras` list
   with `groups_for_extras` mirroring the categories already present in
   `docs/README.md` (Learning / Type System / Language Features / Tooling /
   Packages / Design Notes).

4. **Retire `lib/cure/doc/html_generator.ex`.** `cure doc` becomes a thin
   wrapper that shells into `ex_doc` with the Cure config.

**Exit criteria:** `mix docs` emits searchable, cross-linked HTML for the full
stdlib and all `docs/*.md` extras, with `cure` fenced blocks syntax-highlighted.

## Phase 2 — Content quality (hard gate)

1. **`Cure.Doc.Refs`** — scan docstrings for `` `Std.Core.map_ok` `` and
   `` `map_ok/2` ``, rewrite to anchors. Highest value per line of code.
2. **Coverage gate in `mix cure.check.docs`** — hard-fail when:
   - a public `fn` in `lib/std/` has no `##` block;
   - a module has no module-level `##` block;
   - a module has no `## Examples` section.
   The existing checker already compiles fenced examples; this extends it.
3. **Backfill.** Expect a large initial failure count. Land the gate with an
   explicit allowlist file (`.cure-doc-allowlist`) that shrinks monotonically,
   so the build goes green immediately and cannot regress.

## Phase 3 — `site/` `/stdlib` and docs hygiene

1. **`/stdlib` stays live** but stops re-parsing `.cure` sources: it reads the
   `Docs` chunks from `priv/ebin/` via `Code.fetch_docs/1` instead of the
   compile-time `CureSite.Stdlib` filesystem walk + `Application.ensure_all_started(:cure)`.
2. **Unify the Markdown engine** — the site switches from `MDEx` to `:md`
   (`Cure.Doc.Markdown`) so both surfaces emit identical HTML.
3. **Delete `zed-cure/grammars/cure/docs/`** — a full vendored copy of `docs/`.
   Replace with a link to the canonical site.
4. **Versioned docs** — `ex_doc --canonical` plus `/docs/latest` and
   `/docs/<version>` on the site.
5. **Extend `LlmsController`** so `llms.txt` points at the new API reference.

## Risks

| Risk | Mitigation |
| --- | --- |
| `ex_doc` cannot be extended to a third language without a fork | Phase 1 option (c) bypasses `Language.get/2` entirely; prove it before committing to (a). |
| Extractor shape change breaks `CureSite.Stdlib` and tests | Land Phase 0.2 and the call-site updates atomically; the extractor has few consumers. |
| Hard coverage gate blocks all work on day one | Land with a shrinking allowlist, not an immediate hard fail. |
| `ex_doc`'s sidebar/`@moduledoc` assumptions leak Cure-unfriendly UX | Validate against `ExDoc.Language.Erlang`, which has the same constraint. |
| Docs chunk inflates beam size | Measure `priv/ebin/` before/after; `Docs` chunks compress well. |

## Sequencing

Phase 0 is a hard prerequisite for everything else and is independently
valuable (it unblocks the LSP, `Code.fetch_docs/1`, and any future tooling).
Phases 1–3 can then proceed in parallel.
