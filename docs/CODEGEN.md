# Cure Code Generation (`Std.CodeGen`)

Cure provides a first-class, AST-backed code generation layer built directly on
top of `Std.Syntax` and `Cure.Compiler.Printer`. Every generator builds
structured `Std.Syntax.Syntax` values that can be rendered to formatted,
parse-verified Cure source code or spliced directly into compile-time macros.

## Architecture

```
Std.CodeGen (Cure)
  │  builds Std.Syntax.Syntax trees
  ▼
:cure_std_codegen (Elixir runtime bridge, lib/cure/stdlib/cure_std_codegen.ex)
  │  1. Cure.Compiler.MacroSyntax.from_runtime/1 -> from_syntax/1 -> lower_internal_tree/1
  │  2. Codegen AST normalization (trivia, doc comments, @extern, stacked decorators,
  │     function clauses, parameter shapes, impl target types)
  ▼
Cure.Compiler.Printer.quoted_to_string/2
  │  precedence-aware, trivia-aware source emission
  ▼
Cure.Compiler.Formatter / Lexer + Parser (optional format & round-trip verification)
```

## Runtime Bridge (`:cure_std_codegen`)

`lib/cure/stdlib/cure_std_codegen.ex` exposes the shared runtime bridge used by
`Std.CodeGen` (and reusable by future `Std.ASTGen`):

- `lower_for_print/1` — lowers a Cure runtime `Std.Syntax.Syntax` tree into a
  `Printer`-ready MetaAST, normalizing:
  - `KV(:doc, SStr(text))` into `:leading` `{:doc_comment, text, 0, 0}` trivia.
  - `KV(:leading_comments, SList([...]))`, `KV(:trailing_comment, SStr(text))`,
    and `KV(:leading_blank, SBool(true))` into `:leading` / `:trailing` trivia.
  - `KV(:extern_mod, ...)`, `KV(:extern_fun, ...)`, `KV(:extern_arity, ...)`
    into `:extern => {mod, fun, arity}`.
  - `KV(:decorators, SList([...]))` into stacked decorators rendered above a
    declaration (including alongside `@extern`).
  - `Node(:param, [KV(:name, ...), ...], [])` into the `{:param, meta, name}`
    leaf shape expected by `Printer`.
  - `:clauses` (`:fn_clause` nodes) and `:trait` (`:for` type ASTs).
- `render/2` — renders `Syntax` to a Cure `String` with configurable indent width (`1..8`).
- `render_formatted/2` — renders and formats via `Cure.Compiler.Formatter.format/1`
  or `format_algebra/1`.
- `render_verified/2` — renders, optionally formats, and verifies the emitted
  source lexes and parses cleanly.
- `parse_source/1` & `parse_expr/1` — parses Cure source or expression snippets
  back into runtime `Std.Syntax.Syntax` trees.
- `is_reserved_word/1` — delegates to `Cure.Compiler.Lexer.reserved_word?/1`.
