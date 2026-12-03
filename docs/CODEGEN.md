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

## Core API (`Std.CodeGen`)

`lib/std/codegen.cure` (`@group(:core)`) provides structured constructors
returning `Std.Syntax.Syntax`:

- **Rendering & Parsing**: `render/1`, `render_with_indent/2`,
  `render_formatted/1`, `render_formatted_with/2`, `render_verified/1`,
  `render_verified_with/2`, `parse_source/1`, `parse_expr/1`.
- **Modules & Top-Level**: `gen_program/1`, `gen_mod/2`, `gen_proof/2`,
  `gen_use/1`, `gen_use_items/2`, `gen_use_as/2`, `gen_field/2`, `gen_rec/2`,
  `gen_rec_generic/3`, `gen_type/2`, `gen_type_generic/3`, `gen_variant/1`,
  `gen_variant_payload/2`, `gen_typealias/2`, `gen_interface/3`, `gen_impl/3`.
- **Functions**: `gen_param/2`, `gen_fn/4`, `gen_local_fn/4`, `gen_fn_sig/3`,
  `gen_fn_clause/2`, `gen_guarded_fn_clause/3`, `gen_fn_clauses/4`,
  `gen_extern/4`.
- **Comments & Decorators**: `gen_comment/1`, `gen_doc/1`, `gen_section/1`,
  `gen_banner/1`, `gen_decorator/2`.
- **Expressions & Types**: `gen_int/1`, `gen_float/1`, `gen_bool/1`,
  `gen_string/1`, `gen_char/1`, `gen_atom/1`, `gen_unit/0`, `gen_var/1`,
  `gen_list/1`, `gen_cons/2`, `gen_tuple/1`, `gen_pair/2`, `gen_map/1`,
  `gen_record_lit/2`, `gen_let/2`, `gen_typed_let/3`, `gen_block/1`,
  `gen_if/3`, `gen_match/2`, `gen_arm/2`, `gen_guarded_arm/3`, `gen_pickup/1`,
  `gen_pickup_clause/2`, `gen_pickup_else/1`, `gen_call/2`, `gen_qual_call/3`,
  `gen_binop/3`, `gen_unop/2`, `gen_pipe_step/3`, `gen_field_access/2`,
  `gen_lambda/2`, `gen_type_ref/1`, `gen_type_app/2`, `gen_fn_type/2`,
  `gen_tuple_type/1`.

## Fluent Builders, `ToSyntax`, Hygiene, and Multi-File Emission

- **Pipe-friendly modifiers**: `with_doc/2`, `with_comment/2`,
  `with_trailing_comment/2`, `with_blank_before/1`, `with_decorator/3`,
  `with_guard/2`, `as_local/1`, `add_use/2`, `add_decl/2`, `add_decls/2`,
  `gen_pipe/2`.
- **Value-to-Code lifting (`ToSyntax(t)`)**: `to_syntax/1` implemented for
  `Int`, `Float`, `Bool`, `String`, `Char`, `Atom`, and `Syntax`, plus
  combinators `list_to_syntax/2`, `option_to_syntax/2`, and
  `result_to_syntax/3`.
- **Identifier hygiene & case conversion**: `is_reserved_word/1`,
  `safe_ident/1`, `to_snake_case/1`, `to_pascal_case/1`.
- **Multi-file emission**: `GeneratedFile`, `RenderedFile`, `generated_file/2`,
  and `render_all/1` (atomically renders and parse-verifies every file).

```cure
use Std.CodeGen

gen_mod("MyApp.Api", [])
  |> with_doc("Auto-generated API client.")
  |> with_decorator("group", [gen_atom(:network)])
  |> add_use("Std.String")
  |> add_decl(gen_section("Types"))
  |> add_decl(gen_rec("User", [
    gen_field("id", gen_type_ref("Int")),
    gen_field("name", gen_type_ref("String"))
  ]))
  |> add_decl(
    gen_fn("greet", [gen_param("u", gen_type_ref("User"))], gen_type_ref("String"),
      gen_qual_call("Std.String", "concat", [gen_string("Hello, "), gen_field_access(gen_var("u"), "name")]))
    |> with_doc("Greet a user by name.")
  )
  |> render_verified()
```

## Verification & Testing

- **Runtime bridge tests**: `test/cure/stdlib/cure_std_codegen_test.exs`
- **Std.CodeGen API & Phase 3 tests**: `test/cure/stdlib/codegen_test.exs`
- **End-to-end Cure-to-Cure codegen & fixpoint tests**: `test/cure/stdlib/codegen_e2e_test.exs`
  - Compiles a Cure generator module (`Demo.CodeGenDriver`) using `Std.CodeGen`,
    executes it to emit `Demo.GeneratedApi`, compiles and loads the generated
    module on the BEAM, and invokes its generated functions.
  - Verifies round-trip fixpoint: `render_verified -> parse_source -> render_verified`.
- **Reusability for `Std.ASTGen`**: The shared `:cure_std_codegen` bridge
  (`lower_for_print/1`, `parse_source/1`, `parse_expr/1`) operates directly on
  `Std.Syntax.Syntax`, so a future `Std.ASTGen` module can compose seamlessly
  with `Std.CodeGen` without duplicating runtime lowering or printer logic.
