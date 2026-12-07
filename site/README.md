# Cure Website & Interactive Playground (`site/`)

Phoenix LiveView web application hosting the Cure language documentation site
and browser-based interactive Cure REPL (`:cure_site`).

## Local Development

```bash
cd site
mix deps.get
mix phx.server
```

Then visit `http://localhost:4000`.

The embedded REPL loads the standard library sources and compiled BEAMs bundled
under the parent `:cure` application's `priv/std/` and `priv/ebin/` directories.
Run `mix compile` in the repository root first so those artifacts are up to date.
