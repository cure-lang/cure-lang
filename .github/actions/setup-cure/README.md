# `setup-cure` GitHub Action

Composite GitHub Action that sets up the Cure toolchain on Linux and macOS runners:

1. Installs Z3 (optional, enabled by default).
2. Sets up Erlang/OTP and Elixir via [`erlef/setup-beam`](https://github.com/erlef/setup-beam).
3. Installs the `cure` escript onto `PATH`:
   - Restores from `actions/cache` when already cached for the runner OS, OTP/Elixir versions, and resolved commit SHA.
   - Downloads and SHA-256-verifies the prebuilt escript from GitHub Releases when `cure-ref` resolves to a release tag (including `latest` and bare semver like `0.38.0`).
   - Falls back to cloning and building from source via `mix escript.build` for branches, commit SHAs, untagged commits, or if a prebuilt escript is incompatible with the requested OTP version.

## Usage

### Pin a release tag (downloads prebuilt escript)

```yaml
- uses: cure-lang/cure-lang/.github/actions/setup-cure@v0.38.0
```

### Track the latest release

```yaml
- uses: cure-lang/cure-lang/.github/actions/setup-cure@main
  with:
    cure-ref: latest
```

### Build from a branch or commit SHA

```yaml
- uses: cure-lang/cure-lang/.github/actions/setup-cure@main
  with:
    cure-ref: main
    otp-version: "29"
    elixir-version: "1.20"
```

## Inputs

| Input | Default | Description |
| --- | --- | --- |
| `cure-ref` | `github.action_ref` (or `main`) | `latest`, a release tag (`v0.38.0` or `0.38.0`), a branch name, or a commit SHA. |
| `elixir-version` | `"1.20"` | Elixir version passed to `erlef/setup-beam`. |
| `otp-version` | `"29"` | Erlang/OTP version passed to `erlef/setup-beam`. |
| `install-z3` | `"true"` | Set to `"false"` to skip installing `z3`. |

## Outputs

| Output | Description |
| --- | --- |
| `cure-ref` | Resolved release tag or git ref (e.g. `v0.38.0`). |
| `cure-sha` | Resolved commit SHA of `cure-lang/cure-lang`. |
| `cure-version` | Version string reported by `cure version`. |
| `install-method` | How `cure` was installed: `cache`, `release`, or `source`. |
