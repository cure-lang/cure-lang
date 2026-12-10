# Using Cure Libraries in `mix.exs`-Driven Projects

This guide is a step-by-step manual for consuming Cure libraries — and
authoring Cure modules — inside a standard Elixir/Mix project (`mix.exs`).

Because Cure projects are described by `Cure.toml` and emit BEAM modules under
a content-addressed artifact layout, integrating them cleanly into Mix requires
a small bridge: a Mix compiler task (and a one-line runtime stdlib preload).
This document walks through:

1. How Cure and Mix differ on the BEAM (and what the bridge solves).
2. Building a tiny reusable Elixir helper library (`mix_cure`) that wraps the
   Cure compiler for Mix.
3. Step-by-step setup for consuming Cure libraries in any `mix.exs` project:
   - dual-manifest Cure + Mix libraries,
   - pure `Cure.toml`-only libraries (local path or Git),
   - project-local `.cure` modules.
4. Runtime stdlib preloading (development, tests, and `mix release`).
5. Calling Cure from Elixir (and Elixir from Cure), including the exact BEAM
   data-type mapping.
6. Configuring `mix test`, Dialyzer, and OTP releases.
7. Packaging your own Cure library so downstream Mix projects can consume it
   with zero boilerplate.
8. Troubleshooting common integration issues.

---

## 1. Why a Thin Bridge Is Needed

Both Cure and Elixir target the BEAM, so compiled Cure code runs natively
inside any Elixir VM with zero serialization overhead. Four packaging
differences stand between a raw Cure library and `mix compile`:

| Concern | Cure (`Cure.toml`) | Mix (`mix.exs`) | Bridge responsibility |
|---|---|---|---|
| **Manifest & build tool** | `Cure.toml` (`build_tools: ["cure"]` on Hex) | `mix.exs` (`compilers: [...]`) | Provide a `Mix.Tasks.Compile.Cure` compiler task. |
| **Compiler lifecycle** | The `:cure` OTP application owns compiler ETS tables and `Cure.Pipeline.Events.Registry`. | Compilers run before the host app starts. | Start `:cure` (`Application.ensure_all_started(:cure)`) inside the Mix compiler. |
| **BEAM output layout** | Content-addressed generations under `<dir>/.cure_generations/<id>/` with a `BuildManifest`. | Flat `*.beam` files directly in `_build/<env>/lib/<app>/ebin/`. | Sweep with `Cure.Compiler.Artifacts.sweep/1` (or `Cure.Project.compile_project/2`), then stage verified BEAMs flat into `Mix.Project.compile_path()` via `copy_verified_flat/2` or `merge_verified_flat/3`. |
| **Standard library at runtime** | Bundled inside `:cure`'s `priv/ebin/` (not top-level `ebin/`) to avoid code-path shadowing. | Only `ebin/` directories are on the default code path. | Call `Cure.Stdlib.Preload.preload(kind: :all)` at boot (dev, test, and `mix release`). |

---

## 2. The Helper Library: `mix_cure`

The standalone helper library [`mix_cure`](https://github.com/cure-lang/mix_cure)
packages this bridge as a reusable Mix dependency (`{:mix_cure, "~> 0.1"}`).
It has a single runtime dependency (`:cure`) and consists of two modules:

### Directory layout

```text
mix_cure/
  mix.exs
  lib/
    mix/
      tasks/
        compile.cure.ex
    mix_cure.ex
```

### 2.1 `mix_cure/mix.exs`

```elixir
defmodule MixCure.MixProject do
  use Mix.Project

  def project do
    [
      app: :mix_cure,
      version: "0.1.0",
      elixir: "~> 1.18",
      start_permanent: Mix.env() == :prod,
      deps: deps()
    ]
  end

  def application do
    [
      extra_applications: [:logger]
    ]
  end

  defp deps do
    [
      {:cure, "~> 0.40"}
    ]
  end
end
```

### 2.2 `mix_cure/lib/mix/tasks/compile.cure.ex`

This task implements the standard `Mix.Task.Compiler` behaviour. It:

1. Starts the `:cure` OTP application so the compiler's ETS caches and event
   registry are available.
2. Preloads the Cure standard library so `use Std.*` imports resolve.
3. Compiles:
   - any pure `Cure.toml` dependencies listed under `cure_deps:` in `mix.exs`
     via `Cure.Project.load/1` + `Cure.Project.compile_project/2` (collecting
     their transitive dependency artifact sets and source roots so local `.cure`
     files can `use` modules from `cure_deps`);
   - any local `.cure` source roots listed under `cure_paths:` (defaulting to
     `["lib"]`, or `["lib", "proofs"]` if `proofs/` exists) via
     `Cure.Compiler.Artifacts.sweep/1` (respecting `:cure_edition` or a root
     `Cure.toml` when present).
4. Stages all verified artifact sets flat into `Mix.Project.compile_path()`
   (`_build/<env>/lib/<app>/ebin/`) using
   `Cure.Compiler.Artifacts.copy_verified_flat/2` or
   `Cure.Compiler.Artifacts.merge_verified_flat/3`, which verifies every BEAM's
   content hash and rejects duplicate module ownership.
5. Returns standard `Mix.Task.Compiler.Diagnostic` structs so editors, CI, and
   `--warnings-as-errors` work as expected.

```elixir
defmodule Mix.Tasks.Compile.Cure do
  @moduledoc """
  Compiles Cure (`.cure`) source trees and `Cure.toml` dependencies into the
  current Mix project's `ebin` directory.

  Options read from `Mix.Project.config/0`:

    * `:cure_paths` -- directories containing `.cure` sources (default: `["lib"]`
      plus `"proofs"` when present).
    * `:cure_deps` -- directories containing external `Cure.toml` libraries
      (e.g. Git/path deps declared with `app: false, compile: false`).
    * `:cure_edition` -- optional Cure edition string (e.g. `"2026"`) when no
      `Cure.toml` exists at the project root.
    * `:cure_build_dir` -- scratch directory for Cure's content-addressed
      generations (default: `Path.join(Mix.Project.build_path(), "cure_mix")`).
  """

  use Mix.Task.Compiler

  alias Cure.Compiler.{Artifacts, BuildManifest}
  alias Cure.Diagnostic.{Host, Sink}
  alias Cure.Stdlib.Preload
  alias Mix.Task.Compiler.Diagnostic

  @recursive true

  @impl Mix.Task.Compiler
  def run(argv) do
    {opts, _, _} = OptionParser.parse(argv, switches: [force: :boolean])
    force? = Keyword.get(opts, :force, false)

    compile_project(
      Mix.Project.config(),
      Mix.Project.compile_path(),
      force: force?,
      project_dir: File.cwd!()
    )
  end

  @impl Mix.Task.Compiler
  def manifests do
    [Path.join(Mix.Project.compile_path(), BuildManifest.filename())]
  end

  @impl Mix.Task.Compiler
  def clean do
    clean_project(Mix.Project.config(), Mix.Project.compile_path())
  end

  @spec compile_project(keyword(), Path.t(), keyword()) ::
          {:ok | :noop | :error, [Diagnostic.t()]}
  def compile_project(config, compile_path, opts \\ []) do
    force? = Keyword.get(opts, :force, false)
    project_dir = Keyword.get(opts, :project_dir, File.cwd!())
    cure_paths = resolve_cure_paths(config, project_dir)
    cure_deps = Keyword.get(config, :cure_deps, [])

    local_files =
      cure_paths
      |> Enum.flat_map(&Path.wildcard(Path.join(&1, "**/*.cure")))
      |> Enum.uniq()
      |> Enum.sort()

    if local_files == [] and cure_deps == [] do
      {:noop, []}
    else
      compile_all(config, compile_path, project_dir, cure_paths, local_files, cure_deps, force?)
    end
  end

  @spec clean_project(keyword(), Path.t()) :: :ok
  def clean_project(config, compile_path) do
    build_dir = cure_build_dir(config)

    compile_path
    |> Path.join("Cure.*.beam")
    |> Path.wildcard()
    |> Enum.each(&File.rm/1)

    File.rm(Path.join(compile_path, BuildManifest.filename()))
    File.rm_rf(build_dir)
    :ok
  end

  # See https://github.com/cure-lang/mix_cure for the full implementation of
  # `compile_all/7`, `compile_cure_deps/2`, `compile_local_sources/6`, and
  # `stage_into_compile_path/2`.
end
```

### 2.3 `mix_cure/lib/mix_cure.ex`

A tiny runtime helper module for preloading the Cure standard library and
invoking Cure modules cleanly from Elixir:

```elixir
defmodule MixCure do
  alias Cure.Stdlib.Preload

  @spec ensure_stdlib(keyword()) :: :ok | {:error, term()}
  def ensure_stdlib(opts \\ [kind: :all]) when is_list(opts) do
    opts = Keyword.put_new(opts, :kind, :all)
    Preload.preload(opts)
  end

  @spec ensure_stdlib!(keyword()) :: :ok
  def ensure_stdlib!(opts \\ [kind: :all]) when is_list(opts) do
    case ensure_stdlib(opts) do
      :ok -> :ok
      {:error, reason} -> raise "MixCure failed to load Cure stdlib: #{inspect(reason)}"
    end
  end

  @spec module(String.t() | atom()) :: module()
  def module(name) when is_atom(name), do: name |> Atom.to_string() |> module()
  def module("Cure." <> _ = full_name), do: String.to_atom(full_name)
  def module(name) when is_binary(name), do: String.to_atom("Cure." <> name)

  @spec call(String.t() | atom(), atom(), list()) :: term()
  def call(mod, fun, args) when is_atom(fun) and is_list(args) do
    apply(module(mod), fun, args)
  end

  @spec loaded?(String.t() | atom()) :: boolean()
  def loaded?(mod) do
    case :code.is_loaded(module(mod)) do
      {:file, _} -> true
      false -> false
    end
  end
end
```

---

## 3. Step-by-Step: Using Cure Libraries in Your Mix Project

Follow these steps in any Elixir project managed by `mix.exs`.

### Step 1: Add `:mix_cure` to `deps/0`

In your project's `mix.exs`:

```elixir
defp deps do
  [
    {:mix_cure, "~> 0.1"}
    # `:cure` is pulled in transitively by `:mix_cure`; pin it explicitly if
    # you need a specific Cure release or local checkout:
    # {:cure, "~> 0.40"}
  ]
end
```

Run `mix deps.get` to fetch the dependencies.

### Step 2: Register the `:cure` compiler in `project/0`

Add `:cure` **before** `Mix.compilers()` in `mix.exs`:

```elixir
def project do
  [
    app: :my_app,
    version: "0.1.0",
    elixir: "~> 1.18",
    compilers: [:cure] ++ Mix.compilers(),
    deps: deps()
  ]
end
```

Why `:cure` goes first:
1. It runs **before** `:elixir`, so Elixir modules (and compile-time macros or
   struct/behaviour checks) can reference compiled `:"Cure.*"` modules.
2. It runs **before** `:app`, so `Mix.Tasks.Compile.App` scans `ebin/` *after*
   the Cure `.beam` files have been staged there and automatically includes
   every Cure module in `_build/<env>/lib/my_app/ebin/my_app.app` (and
   therefore in `mix release`).

### Step 3: Pull in Cure libraries (choose the pattern that fits)

Depending on how the Cure library you want to use is distributed, pick one of
the three patterns below. You can freely combine all three in the same project.

#### Pattern A: A Cure library that ships a `mix.exs` alongside `Cure.toml`

If the Cure library includes a dual `mix.exs` (see [Section 7](#7-authoring-a-mix-friendly-cure-library)),
add it like any ordinary Elixir dependency:

```elixir
defp deps do
  [
    {:cure, "~> 0.40"},
    {:mix_cure, "~> 0.1"},
    {:acme_money, git: "https://github.com/acme/acme_money.git", tag: "v1.0.0"}
  ]
end
```

Mix fetches it, runs `:acme_money`'s own `:cure` compiler, places its
`Cure.*.beam` files in `_build/<env>/lib/acme_money/ebin/`, and puts that
`ebin/` on your code path automatically.

#### Pattern B: A pure `Cure.toml` library (no `mix.exs`) from Git or a local path

If the library only has `Cure.toml` (for example a Cure-native repository),
fetch it with Mix using `app: false, compile: false` and register its directory
in `cure_deps:`:

```elixir
def project do
  [
    app: :my_app,
    version: "0.1.0",
    elixir: "~> 1.18",
    compilers: [:cure] ++ Mix.compilers(),
    cure_deps: [
      "deps/acme_money"
      # or a local sibling directory: "../acme_money"
    ],
    deps: deps()
  ]
end

defp deps do
  [
    {:cure, "~> 0.40"},
    {:mix_cure, "~> 0.1"},
    {:acme_money,
     git: "https://github.com/acme/acme_money.git",
     tag: "v1.0.0",
     app: false,
     compile: false}
  ]
end
```

If that Cure library itself declares transitive `[dependencies]` in its
`Cure.toml`, resolve them once with `cure deps` inside `deps/acme_money` (or
add a Mix alias that runs `Cure.Project.resolve_deps/1`). During `mix compile`,
`Mix.Tasks.Compile.Cure` compiles `deps/acme_money` via
`Cure.Project.compile_project/2` and merges its verified BEAMs into your
application's `ebin/`.

#### Pattern C: Project-local `.cure` files inside your Elixir app

Drop `.cure` files directly under `lib/` (or a dedicated directory configured
via `cure_paths: ["cure_lib"]`), for example `lib/acme/math.cure`:

```cure
mod Acme.Math
  use Std.Option

  fn safe_div(a: Int, b: Int) -> Option(Int) =
    pickup
      b == 0 -> None()
      else -> Some(a / b)
```

`mix compile` will compile `lib/acme/math.cure` to `Cure.Acme.Math.beam` in
`_build/<env>/lib/my_app/ebin/`.

### Step 4: Preload the Cure standard library at runtime

Compiled Cure functions that call `Std.List`, `Std.String`, `Std.Option`, etc.
emit direct BEAM remote calls such as `:"Cure.Std.List".map/2`. Because `:cure`
ships its compiled stdlib under `priv/ebin/` (not `ebin/`), load it once when
your OTP application starts:

```elixir
defmodule MyApp.Application do
  use Application

  @impl true
  def start(_type, _args) do
    # Verify and load all Cure.Std.* BEAMs before serving traffic.
    MixCure.ensure_stdlib!()

    children = [
      # your supervisors and workers
    ]

    Supervisor.start_link(children, strategy: :one_for_one, name: MyApp.Supervisor)
  end
end
```

You can also preload only the stdlib groups you need (for example
`MixCure.ensure_stdlib!(kind: [:core, :collections, :text, :option])`) —
`Cure.Stdlib.Preload` automatically expands the dependency closure of the
selected groups.

> **Note:** If you only need Cure in a script or IEx without an OTP
> `Application` module, call `Cure.Stdlib.Preload.preload(kind: :all)` before
> invoking any Cure function.

### Step 5: Compile and verify

```bash
mix deps.get
mix compile
iex -S mix
```

In IEx:

```elixir
iex(1)> :"Cure.Acme.Math".safe_div(10, 2)
{:some, 5}

iex(2)> :"Cure.Acme.Math".safe_div(10, 0)
:none
```

---

## 4. Calling Cure from Elixir (and Elixir from Cure)

### 4.1 Module naming

A Cure module declared as `mod Foo.Bar.Baz` is always emitted as the **plain
Erlang atom** `:"Cure.Foo.Bar.Baz"` — **not** the Elixir alias `Cure.Foo.Bar.Baz`
(which Elixir expands to `:"Elixir.Cure.Foo.Bar.Baz"`).

Always quote the atom when calling directly from Elixir:

```elixir
# Correct:
:"Cure.Acme.Math".safe_div(10, 2)

# Wrong — looks up :"Elixir.Cure.Acme.Math" and raises UndefinedFunctionError:
Cure.Acme.Math.safe_div(10, 2)
```

### 4.2 Writing an idiomatic Elixir facade (recommended)

For libraries used across a larger Elixir codebase, wrap the raw `:"Cure.*"`
calls in a thin Elixir module with `@spec`s and Elixir-friendly return shapes:

```elixir
defmodule MyApp.Math do
  @cure_mod :"Cure.Acme.Math"

  @spec safe_div(integer(), integer()) :: {:ok, integer()} | :error
  def safe_div(a, b) when is_integer(a) and is_integer(b) do
    case @cure_mod.safe_div(a, b) do
      {:some, value} -> {:ok, value}
      :none -> :error
    end
  end
end
```

### 4.3 Runtime data-type mapping on the BEAM

Every Cure value erases to a standard BEAM term:

| Cure type / constructor | BEAM / Elixir runtime value | Example |
|---|---|---|
| `Int` | `integer()` | `42` |
| `Float` | `float()` | `3.14` |
| `Bool` | `boolean()` | `true`, `false` |
| `String` | UTF-8 `binary()` | `"hello"` |
| `Atom` | `atom()` | `:ok` |
| `List(T)` | `list()` | `[1, 2, 3]` |
| `Map(K, V)` | `map()` | `%{"a" => 1}` |
| Tuple `%[a, b]` | `tuple()` | `{a, b}` |
| `Option(T)`: `Some(v)` / `None()` | `{:some, v}` / `:none` | `{:some, 5}`, `:none` |
| `Result(T, E)`: `Ok(v)` / `Error(e)` | `{:ok, v}` / `{:error, e}` | `{:ok, 1}`, `{:error, :bad}` |
| Nullary ADT constructor `Red` | Bare PascalCase atom | `:Red` |
| Payload ADT constructor `Circle(r)` | Tagged tuple of non-erased fields | `{:Circle, 5}` |
| Record `rec Point { x: Int, y: Int }` | Tagged tuple in field declaration order | `{:Point, 10, 20}` |
| Sigma pair | 2-tuple | `{a, b}` |
| Erased / proof parameter (quantity `0`) | **Omitted completely** | Absent from function arity and tuple slots |

> **Important on erased arguments:** If a Cure function takes a type-level or
> proof parameter (quantity `0`, such as a length index `n` or an equality
> proof `Eq`), that parameter does not exist at runtime. Check the compiled
> BEAM exports (`:"Cure.MyMod".__info__(:exports)` or
> `:code.ensure_loaded/1` + `function_exported?/3`) if you are unsure of the
> erased arity.

### 4.4 Calling back into Elixir from Cure (`@extern`)

Your Cure code can call any Elixir module in the same Mix project using
`@extern` with the `Elixir.` prefix (see [`docs/FFI.md`](FFI.md)):

```cure
mod Acme.Bridge
  @extern(Elixir.MyApp.Config, :fetch_int, 1)
  fn fetch_int(key: Atom) -> Int
```

Because `:cure` compiles before `:elixir`, Cure only needs the `@extern` type
signature at compile time — the BEAM resolves `Elixir.MyApp.Config.fetch_int/1`
at runtime.

---

## 5. Testing, Dialyzer, and OTP Releases

### 5.1 `mix test`

If your test suite calls Cure modules directly (or runs with `--no-start`),
ensure the Cure stdlib is loaded in `test/test_helper.exs`:

```elixir
ExUnit.start()
MixCure.ensure_stdlib!()
```

Then test Cure modules from standard ExUnit tests:

```elixir
defmodule MyApp.MathTest do
  use ExUnit.Case, async: true

  test "safe_div divides non-zero denominators" do
    assert :"Cure.Acme.Math".safe_div(10, 2) == {:some, 5}
    assert :"Cure.Acme.Math".safe_div(10, 0) == :none
  end
end
```

### 5.2 Dialyzer (`dialyxir`)

Cure emits BEAM bytecode directly without Erlang `debug_info` chunks. If your
Mix project runs Dialyzer, exclude `Cure.*.beam` files from Dialyzer analysis
in `mix.exs` so Dialyzer does not fail trying to extract Core Erlang debug info
from them:

```elixir
dialyzer: [
  exclude_files: ["/Cure\\..*\\.beam"]
]
```

Elixir modules (whose BEAM files live under `Elixir.*.beam`) remain fully
checked by Dialyzer.

### 5.3 OTP Releases (`mix release`)

`mix release` works out of the box once Steps 1–4 are in place:

1. Because `:cure` runs before `:app` in `compilers:`, all staged
   `Cure.*.beam` files are listed in your `.app` file and packaged into the
   release's `lib/<app>-<vsn>/ebin/`.
2. The `:cure` dependency ships both `priv/std/` (sources) and `priv/ebin/`
   (precompiled verified stdlib BEAMs) in its `priv/` directory, which
   `mix release` copies into the release automatically.
3. At release boot, `MixCure.ensure_stdlib!()` resolves `:code.priv_dir(:cure)`
   via `Cure.Stdlib.Paths.beam_dirs/0`, verifies the bundled stdlib generation,
   and loads the `Cure.Std.*` modules into the VM without touching the global
   code path.

Verify your release locally:

```bash
MIX_ENV=prod mix release
_build/prod/rel/my_app/bin/my_app eval 'IO.inspect(:"Cure.Acme.Math".safe_div(10, 2))'
```

---

## 6. Quick Alternative Without `mix_cure` (Manual Alias)

If you only want to try a single Cure library in a Mix project without creating
the `mix_cure` helper yet, you can wire Cure's built-in `mix cure.compile` task
into a `mix.exs` alias:

```elixir
defp deps do
  [
    {:cure, "~> 0.40"}
  ]
end

defp aliases do
  [
    "cure.build": [
      "cure.compile cure_lib --output-dir _build/cure/project/ebin",
      &stage_cure_beams/1
    ],
    compile: ["cure.build", "compile"]
  ]
end

defp stage_cure_beams(_args) do
  {:ok, _} = Application.ensure_all_started(:cure)
  {:ok, _} = Cure.Compiler.Artifacts.copy_verified_flat(
    "_build/cure/project/ebin",
    Mix.Project.compile_path()
  )
end
```

This is fine for experiments; move to `Mix.Tasks.Compile.Cure` from
[`mix_cure`](https://github.com/cure-lang/mix_cure) once you want `mix clean`,
multi-library `cure_deps`, umbrella support, or proper compiler diagnostics.

---

## 7. Authoring a Mix-Friendly Cure Library

If you are **publishing** a Cure library and want Elixir/Mix users to consume
it with a single line in `deps/0`, ship a minimal `mix.exs` right beside your
`Cure.toml`:

```text
acme_money/
  Cure.toml          # for Cure CLI users (`cure build`, `cure test`, Cure registry)
  mix.exs            # for Elixir/Mix users (`mix deps.get`, `mix compile`)
  lib/
    acme/
      money.cure
  proofs/
    money_proof.cure
```

```elixir
defmodule AcmeMoney.MixProject do
  use Mix.Project

  def project do
    [
      app: :acme_money,
      version: "0.1.0",
      elixir: "~> 1.18",
      compilers: [:cure] ++ Mix.compilers(),
      cure_paths: ["lib", "proofs"],
      deps: [
        {:mix_cure, "~> 0.1"}
      ],
      package: [
        files: ~w(lib proofs Cure.toml mix.exs README.md LICENSE),
        licenses: ["MIT"]
      ]
    ]
  end

  def application do
    [extra_applications: [:logger]]
  end
end
```

With this layout:
- Cure-only users continue to use `Cure.toml` and the `cure` CLI untouched.
- Elixir/Mix users simply add `{:acme_money, ...}` to their `mix.exs`, call
  `MixCure.ensure_stdlib!()` in their `Application.start/2`, and invoke
  `:"Cure.Acme.Money"` directly (or via an optional Elixir facade module you
  include under `lib/acme_money.ex`).

---

## 8. Troubleshooting

| Symptom | Cause | Fix |
|---|---|---|
| `UndefinedFunctionError: function :"Cure.Std.List".map/2 is undefined` | Cure stdlib BEAMs were not preloaded into the VM. | Call `MixCure.ensure_stdlib!()` (or `Cure.Stdlib.Preload.preload(kind: :all)`) in `Application.start/2` and `test/test_helper.exs`. |
| `UndefinedFunctionError: function Cure.Acme.Math.safe_div/2 is undefined` | Used Elixir alias `Cure.Acme.Math` (`:"Elixir.Cure.Acme.Math"`) instead of the plain atom. | Quote the module atom: `:"Cure.Acme.Math".safe_div/2`. |
| `ArgumentError: unknown registry: Cure.Pipeline.Events.Registry` | `Cure.Compiler` or `Artifacts.sweep/1` was called before `:cure` started. | Call `Application.ensure_all_started(:cure)` before invoking the compiler. |
| Dialyzer fails with `Could not get Core Erlang code` on `Cure.*.beam` | Cure-emitted BEAMs do not include Erlang `debug_info` chunks. | Add `exclude_files: ["/Cure\\..*\\.beam"]` to `dialyzer:` in `mix.exs`. |
| `mix release` starts, then fails to find stdlib BEAMs | `:cure`'s `priv/ebin` was not built before packaging (e.g., fresh path dep checkout). | Run `mix compile` inside the `:cure` checkout (which runs `cure.bundle_stdlib` and `cure.bundle_stdlib_beams`), or use a Hex release of `:cure` which ships `priv/` pre-bundled. |
| Stale `.beam` after renaming/deleting a `.cure` module | Old `Cure.*.beam` still present in `_build/<env>/lib/<app>/ebin/`. | Run `mix clean` (which invokes `Mix.Tasks.Compile.Cure`'s `clean/0` callback) and recompile. |

---

## Related

- [`docs/FFI.md`](FFI.md) — calling Elixir and Erlang functions from Cure via `@extern`.
- [`docs/PUBLISHING.md`](PUBLISHING.md) — publishing Cure packages and cross-publishing Hex tarballs (`cure publish --hex`).
- [`docs/APP.md`](APP.md) — building standalone OTP applications and releases purely with `Cure.toml`.
- [`docs/GETTING_STARTED.md`](GETTING_STARTED.md) — installing the Cure toolchain and understanding `Cure.toml`.
