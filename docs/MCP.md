# Cure MCP Server (`cure mcp`)

Cure ships a built-in Model Context Protocol (MCP) server speaking JSON-RPC 2.0
over newline-delimited stdio (`Cure.MCP.Server`).

## Starting the Server

```bash
cure mcp
```

Or from a Mix checkout:

```bash
mix cure.mcp
```

## Client Configuration Example

```json
{
  "mcpServers": {
    "cure": {
      "command": "cure",
      "args": ["mcp"]
    }
  }
}
```

## Available Tools

| Tool | Description |
|---|---|
| `compile_cure` | Compile Cure source to BEAM bytecode and list module exports or structured diagnostics |
| `parse_cure` | Lex and parse Cure source and return an AST summary |
| `type_check_cure` | Type-check Cure source through the dependent kernel and report errors/warnings |
| `validate_syntax` | Fast syntax-only validation (lex + parse) |
| `get_proof_state` | Inspect kernel-checked open proof goals, targets, and local hypotheses (optionally at a 0-based `line`/`character`) |
| `try_tactic` | Substitute a candidate tactic or proof expression at a hole (e.g. `?goal`) and kernel-check the result, including `simp?` traces |
| `get_syntax_help` | Syntax reference for `functions`, `types`, `fsm`, `interfaces`, `pattern_matching`, `modules`, `records` |
| `get_stdlib_docs` | Return source documentation for any `Std.*` or `Trusted.*` module |
