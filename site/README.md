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

## Standard library documentation

`mix assets.build`, `mix assets.deploy`, and `mix precommit` regenerate the
standalone ExDoc bundle under `priv/static/stdlib/` before using it. To rebuild
only the documentation, run `mix docs.build` from this directory.

Install the parent project's development dependencies with
`MIX_ENV=dev mix deps.get` from the repository root before building the site.
The documentation build runs in that environment because ExDoc is not a
production dependency.

For production, run `MIX_ENV=prod mix assets.deploy` before
`MIX_ENV=prod mix release`. This generates the documentation HTML, CSS,
JavaScript, search data, and fonts before `phx.digest` compresses them and the
release packages them. Building only the Phoenix CSS/JavaScript or copying only
ExDoc's HTML leaves `/stdlib` without its required assets.
