# A Cure Notebook Tour

A Cure notebook is ordinary Markdown whose `cure` fenced code blocks
execute top-to-bottom against a single stateful session.

Run it from the repository root:

```bash
cure notebook run examples/tour.cure.md
```

## 1. Definitions and expressions

Functions defined in one cell remain in scope for every cell below it:

```cure
fn add(a: Int, b: Int) -> Int = a + b
```

Now call `add/2`:

```cure
add(2, 3)
```

## 2. Silent setup cells

A `silent` cell is evaluated for its session effects, without printing
anything to stdout:

```cure silent
fn double(x: Int) -> Int = x * 2
```

The definition is available in subsequent cells:

```cure
double(21)
```

## 3. Skipped illustrative cells

A `skip` cell is left untouched by the runner — useful for pseudo-code or
snippets that only illustrate syntax:

```cure skip
this_is_not_evaluated()
```

## 4. Documenting expected errors

Tagging a cell with a diagnostic code (`E###`) asserts that the cell
fails with that exact code and lets the notebook continue:

```cure E091
unknown_symbol()
```

Cells below an expected failure still run normally:

```cure
add(10, 32)
```
