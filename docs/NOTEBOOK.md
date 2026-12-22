# Cure notebooks (`cure notebook run`)

A Cure notebook is an ordinary Markdown file whose `cure` fenced code
blocks are executable. The document stays readable as a page; the fences
are cells that run top-to-bottom against one stateful session.

```bash
cure notebook run examples/tour.cure.md
```

## Document format

Any fence whose info string starts with the complete word `cure` is a
**cell**. Everything else — prose, non-Cure fences, headings, tables —
is inert and passes through untouched. This is the same extraction rule
`cure doc` uses when it checks documentation, so a `.cure.md` page is
both a readable document and a runnable program.

```markdown
# A tour

Some prose explaining the next cell.

```cure
fn add(a: Int, b: Int) -> Int = a + b
```

Now call it:

```cure
add(2, 3)
```
```

## Cell tags

A cell may carry tags in its info string, whitespace- or
comma-separated after `cure`:

| Tag | Meaning |
|-----|---------|
| `silent` | Evaluate the cell but print nothing. For setup cells whose value is noise. |
| `skip` | Do not evaluate the cell at all. For cells that only illustrate syntax. |
| `E###` | The cell must fail with exactly that diagnostic code (e.g. `E091`). |

Attribute tokens (`path=demo.cure`) are metadata, not tags, and are
ignored by the runner.

### Expected failures

A cell tagged with an `E###` code inverts the expectation: it must fail
with that code. A cell that compiles, or that fails with a different
code, is reported as an error. The run continues past an expected
failure, so a notebook can document error cases and still reach the
cells below them.

```markdown
```cure E091
nope()
```
```

This is the same tag convention `Cure.Doc.Snippets` uses for doc fences,
so a fence means the same thing in a documentation page and in a
notebook.

## Evaluation model

Cells are evaluated **in document order**, top-to-bottom, against one
`Cure.REPL` session. Declarations (`fn`, `type`, `rec`, `interface`,
`implementation`, `proof`) accumulate in the session exactly as they do
interactively, so a later cell can call a function an earlier cell
defined. Expressions are evaluated and their value printed.

A cell that fails to compile or raises stops the run: the diagnostic is
printed and no further cells are evaluated. A notebook is a program, and
a broken cell invalidates everything below it.

## Output

Output is written to stdout in document order. Each cell is preceded by
a header naming its index and source line, so a long notebook's output
stays attributable to the cell that produced it:

```
── cell 1 (line 4) ──
defined add/2

── cell 2 (line 8) ──
=> 5
```

The process exits non-zero if any cell failed.

## Selective re-evaluation

`Cure.Notebook.Graph` derives a dependency graph statically: cell *j*
depends on cell *i* when *j* references a name *i* defines. This lets a
runner re-evaluate only the cells an edit actually invalidated, instead
of replaying the whole document.

```bash
# Re-run only the cells an edit to cell 1 invalidated
cure notebook run examples/tour.cure.md --edited 1

# Re-run on every save
cure notebook run examples/tour.cure.md --watch
```

`cure notebook run --edited N` restricts the run to cell N plus every
cell that transitively depends on it. Cells outside that set are still
*submitted* — they build the session the listed cells run against — but
their output is suppressed.

## Caching with `.cnb` (`cure notebook build`)

`cure notebook build` runs the notebook and writes a compiled-artifact
cache beside it (`tour.cure.md` -> `tour.cnb`):

```bash
cure notebook build examples/tour.cure.md
```

The `.cnb` file stores each cell's content hash (covering both its code
and its tags), its last result, and the dependency graph. A subsequent
`cure notebook run` loads the `.cnb` automatically, re-evaluates only
the cells that became stale since the last run, and updates the cache.
Pass `--no-cache` to ignore an existing `.cnb` and force a clean run.

### What counts as a dependency

The reference scan is syntactic: it walks the parsed AST for variable
names and for the `:name` metadata that carries a call's callee and a
definition's name. It does not resolve scopes, so a local binding that
shadows a cell-defined name still registers as a reference.

That over-approximation is deliberate. A spurious edge costs one
unnecessary re-evaluation; a missed edge would leave a stale result on
screen.

### Limits

Edges are only drawn from a definer to cells *below* it. A cell that
references a name defined further down has no reachable definition, so
no edge is drawn in that direction — the reference resolves to nothing
and the cell fails on its own.

## Programmatic API

```elixir
# Run a notebook, returning one result map per cell
Cure.Notebook.run(markdown, path: "tour.cure.md")

# Run a notebook file
{:ok, results} = Cure.Notebook.run_file("tour.cure.md")

# Build the dependency graph
graph = Cure.Notebook.Graph.build(markdown)
Cure.Notebook.Graph.dependents(graph, 1)      #=> [2]
Cure.Notebook.Graph.invalidated(graph, 1)     #=> [1, 2]

# Re-evaluate only what an edit invalidated
{:ok, merged} = Cure.Notebook.rerun(previous_results, edited_markdown, edited: 1)

# Render a run as a plain-text report
Cure.Notebook.format(results)

# Did every cell succeed?
Cure.Notebook.success?(results)
```

## Relationship to the REPL

The runner drives `Cure.REPL`'s own submission pipeline through the
`__new_state__/1` and `__submit__/2` hooks, so a notebook cell and an
interactive REPL submission go through *identical* code paths —
classification, session merging, elaboration, compilation, and
diagnostic rendering. Nothing about evaluation is reimplemented here.

A notebook session is a REPL session with an in-memory-only history, so
running a notebook never reads or writes `~/.cure_history`.

## Browser notebook

The Cure site ships a browser notebook at `/notebook/:id`.

  * Each cell is an editable Cure code block. **Add cell** appends one,
    **remove** deletes one, **Run** evaluates the notebook.
  * Editing a cell and pressing **Run** re-evaluates only the cells the
    edit invalidated — `Cure.Notebook.Graph` decides which — and carries
    the rest of the results over from the previous run.
  * The notebook id comes from the URL, so a link is shareable and a
    reload or a second tab sees the same cells and results.

### Session lifecycle

The notebook's state lives in a `CureSiteWeb.Notebook` process, not in
the LiveView. A supervised `GenServer` per notebook means the session
survives reconnects, and a crash is contained by the supervisor rather
than taking the LiveView down with it.

Evaluation runs in a separate process with a hard kill timer (the same
technique `CureSiteWeb.Eval` uses). A cell that never terminates is
killed and reported rather than allowed to hang the session — running it
in the `GenServer` would block every subsequent `cells/1` /
`set_cells/2` call.

Evaluation delegates to `Cure.Notebook`, so a browser cell and a
`cure notebook run` cell take identical code paths. Cells round-trip
through the same fence-tag convention: the browser's per-cell *skip*
flag becomes the `skip` tag.
