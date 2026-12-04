defmodule Cure.Stdlib.Paths do
  @moduledoc """
  Resolve well-known locations for the Cure standard library.

  The stdlib lives in `lib/std/*.cure` (sources) and
  `_build/cure/ebin/Cure.Std.*.beam` (compiled modules) inside the Cure
  repository, but host applications that depend on `:cure` (for example
  `:cure_site`) cannot rely on either of those paths:

    * their working directory is their own project root, not Cure's;
    * production releases strip the `lib/` source tree and keep only
      compiled beams plus the `priv/` directory;
    * `_build/cure/ebin` is a build-time artefact and never ships
      with an OTP release.

  This module provides resolution functions used by
  the dependent module-interface loader, `Cure.REPL.Docs` (for
  `:doc` rendering), and `Cure.Stdlib.Preload` (for loading the BEAMs
  that back qualified calls like `Std.List.map`). Both sources and
  BEAMs fall through the same pattern of candidates:

  ## Source directories (`source_dirs/0`, `source_dir/0`)

    1. `Application.get_env(:cure, :stdlib_source_dir)` -- explicit
       override configured by the host (useful for tests or unusual
       layouts).
    2. `<priv_dir>/std` where `<priv_dir>` is `:code.priv_dir(:cure)`
       -- the canonical bundled location. Populated at compile time
       by `Mix.Tasks.Cure.BundleStdlib`; available verbatim in
       releases because `priv/` is part of every OTP application.
    3. `$CURE_HOME/priv/std`, then `$CURE_HOME/lib/std` -- locations
       derived from the optional `CURE_HOME` environment variable.
       This is what powers the
       `export CURE_HOME=/path/to/cure && alias cure=$CURE_HOME/cure`
       workflow: the escript can be invoked from any directory and
       still resolve the stdlib without depending on the current
       working directory.
    4. `lib/std` relative to the current working directory -- the
       legacy fallback, kept so Cure's own tests and scripts keep
       working when run straight from the repository checkout.

  ## The trusted layer (`trusted_source_dirs/0`)

  `Trusted.*` modules (`lib/trusted/*.cure`, bundled to `priv/trusted/`)
  are the *second-level* standard library: deliberately **not** proved,
  but annotated and audited. They are resolved through their own
  candidate chain -- configured override, `CURE_LIB`, checkout, bundled
  `priv/trusted`, `CURE_HOME`, launcher home, legacy cwd -- so `use Trusted.File`
  works from a development checkout, a bundled release, and an escript alike.
  `all_source_dirs/0` unions all three trees for whole-library tooling;
  `use` resolution consults each namespace's own directories.
  ## BEAM directories (`beam_dirs/0`, `beam_dir/0`)

    1. `Application.get_env(:cure, :stdlib_beam_dir)` -- explicit
       override (tests, alternative deployment layouts).
    2. The `_build/cure/ebin` belonging to the checkout that contains this
       module -- the current development generation, including when Cure is a
       path dependency of a nested project.
    3. `<priv_dir>/ebin` -- the canonical bundled location, populated
       by `Mix.Tasks.Cure.BundleStdlibBeams`. Rides along with OTP
       releases the same way `priv/std` does.
    4. `$CURE_HOME/priv/ebin`, then `$CURE_HOME/_build/cure/ebin` --
       locations derived from the `CURE_HOME` environment variable.
       The `priv/ebin` form matches a fully-bundled checkout (the
       output of `mix compile`); the `_build` form matches a fresh
       development checkout that has only ever run
       `mix cure.compile_stdlib`.
    5. `_build/cure/ebin` relative to the current working directory
       -- the legacy `mix cure.compile_stdlib` output, kept so
       checkouts that never produced a `priv/ebin/` bundle still work
       in development.

  Only directories that actually exist on disk are returned.
  """

  @legacy_cwd_source Path.join(["lib", "std"])
  @legacy_cwd_regex_source Path.join(["lib", "std_deps", "regex"])
  @legacy_cwd_trusted_source Path.join(["lib", "trusted"])
  @legacy_cwd_beam Path.join(["_build", "cure", "ebin"])
  @checkout_source Path.expand("../../std", __DIR__)
  @checkout_regex_source Path.expand("../../std_deps/regex", __DIR__)
  @checkout_trusted_source Path.expand("../../trusted", __DIR__)
  @checkout_beam Path.expand("../../../_build/cure/ebin", __DIR__)

  @cure_home_env_var "CURE_HOME"
  @cure_lib_env_var "CURE_LIB"
  @source_dir_cache_key {__MODULE__, :source_dir}
  @all_source_dirs_cache_key {__MODULE__, :all_source_dirs}
  @priv_dir_pt_key {__MODULE__, :priv_dir}
  @launcher_home_pt_key {__MODULE__, :launcher_home}

  @doc """
  Return every candidate stdlib source directory that currently exists,
  in search order. Callers that want a single canonical dir should use
  `source_dir/0`.
  """
  @spec source_dirs() :: [String.t()]
  def source_dirs do
    source_candidates()
    |> Enum.reject(&is_nil/1)
    |> Enum.uniq()
    |> Enum.filter(&File.dir?/1)
  end

  @doc false
  @spec configured_trusted_source_dir() :: String.t() | nil
  def configured_trusted_source_dir do
    case Application.get_env(:cure, :trusted_source_dir) do
      dir when is_binary(dir) ->
        dir

      _ ->
        case configured_source_dir() do
          nil -> nil
          dir -> Path.join(Path.dirname(dir), "trusted")
        end
    end
  end

  @doc "Return foundational, embedded package, and trusted source directories."
  @spec all_source_dirs() :: [String.t()]
  def all_source_dirs, do: cached_source_dirs(true)

  @doc "Return foundational and embedded package directories, excluding the trusted layer."
  @spec standard_source_dirs() :: [String.t()]
  def standard_source_dirs, do: cached_source_dirs(false)

  defp cached_source_dirs(include_trusted?) do
    cwd = current_cwd()
    key = {cwd, source_candidates(), embedded_source_candidates(), trusted_source_candidates()}
    cache_key = {@all_source_dirs_cache_key, include_trusted?}

    case Process.get(cache_key) do
      {^key, dirs} ->
        dirs

      _missing_or_changed ->
        trusted = if include_trusted?, do: trusted_source_dirs(), else: []
        dirs = Enum.uniq(source_dirs() ++ embedded_source_dirs() ++ trusted)
        Process.put(cache_key, {key, dirs})
        dirs
    end
  end

  defp cure_lib_namespace_source_dirs(namespace) do
    case cure_lib() do
      nil ->
        []

      dir ->
        [
          Path.expand(Path.join(dir, "../#{namespace}")),
          Path.expand(Path.join(dir, "../../lib/#{namespace}"))
        ]
    end
  end

  @doc """
  Return source directories for the trusted (unproved) standard library.

  `Trusted.*` modules live in `lib/trusted/*.cure` and are bundled to
  `priv/trusted/`. They are resolved through the same candidate chain as
  the foundational stdlib so `use Trusted.File` works from a checkout, a
  bundled release, a `CURE_HOME` install, and an escript alike. An explicit
  `:trusted_source_dir` override wins; otherwise the sibling `trusted` tree of
  a configured `:stdlib_source_dir` is considered before installation fallbacks.
  """
  @spec trusted_source_dirs() :: [String.t()]
  def trusted_source_dirs do
    trusted_source_candidates()
    |> Enum.reject(&is_nil/1)
    |> Enum.uniq()
    |> Enum.filter(&File.dir?/1)
  end

  defp trusted_source_candidates do
    [configured_trusted_source_dir()] ++
      cure_lib_namespace_source_dirs("trusted") ++
      [@checkout_trusted_source, bundled_trusted_source_dir()] ++
      cure_home_trusted_source_dirs() ++
      launcher_home_trusted_source_dirs() ++
      [@legacy_cwd_trusted_source]
  end

  @doc "Return source directories for embedded stdlib packages."
  @spec embedded_source_dirs() :: [String.t()]
  def embedded_source_dirs do
    embedded_source_candidates()
    |> Enum.reject(&is_nil/1)
    |> Enum.uniq()
    |> Enum.filter(&File.dir?/1)
  end

  defp embedded_source_candidates do
    [@checkout_regex_source, bundled_regex_source_dir()] ++
      cure_home_regex_source_dirs() ++
      launcher_home_regex_source_dirs() ++
      [@legacy_cwd_regex_source]
  end

  @doc """
  Return the first existing stdlib source directory, or `nil` when no
  candidate exists on disk. A `nil` result means neither Cure nor any
  of its consumers shipped the stdlib sources in a location we can
  discover -- callers should degrade gracefully (empty signature
  bundle, `:not_found` for `:doc`).
  """
  @spec source_dir() :: String.t() | nil
  def source_dir do
    # Module resolution asks this for every imported spelling. Re-probing every
    # candidate through Erlang's single file server turns parallel elaboration
    # into a queue and can push otherwise-fast tests past ExUnit's timeout. A
    # compiler process observes one filesystem snapshot; configuration and cwd
    # are part of the key, so a caller that changes resolution inputs gets a
    # fresh snapshot automatically. When the winning directory is absolute and
    # no relative candidate precedes it, cwd cannot affect the outcome, so a
    # cache hit skips `File.cwd/0` (which would still serialize on file_server_2).
    candidates = source_candidates()

    case Process.get(@source_dir_cache_key) do
      {^candidates, :cwd_independent, source_dir} ->
        source_dir

      {^candidates, {:cwd, cached_cwd}, source_dir} ->
        if current_cwd() == cached_cwd do
          source_dir
        else
          resolve_and_cache_source_dir(candidates)
        end

      _missing_or_changed ->
        resolve_and_cache_source_dir(candidates)
    end
  end

  defp resolve_and_cache_source_dir(candidates) do
    source_dir = List.first(source_dirs())

    cwd_tag =
      if cwd_independent_source_dir?(candidates, source_dir) do
        :cwd_independent
      else
        {:cwd, current_cwd()}
      end

    Process.put(@source_dir_cache_key, {candidates, cwd_tag, source_dir})
    source_dir
  end

  defp cwd_independent_source_dir?(candidates, source_dir) when is_binary(source_dir) do
    Path.type(source_dir) == :absolute and
      candidates
      |> Enum.reject(&is_nil/1)
      |> Enum.take_while(&(&1 != source_dir))
      |> Enum.all?(&(Path.type(&1) == :absolute))
  end

  defp cwd_independent_source_dir?(_candidates, _source_dir), do: false

  defp current_cwd do
    case File.cwd() do
      {:ok, dir} -> dir
      {:error, _} -> ""
    end
  end

  defp source_candidates do
    [configured_source_dir()] ++
      cure_lib_namespace_source_dirs("std") ++
      [@checkout_source] ++
      [bundled_source_dir()] ++
      cure_home_source_dirs() ++
      launcher_home_source_dirs() ++
      [@legacy_cwd_source]
  end

  @doc """
  Return every candidate stdlib BEAM directory that currently exists,
  in search order. Used by `Cure.Stdlib.Preload` to locate compiled
  `Cure.Std.*.beam` modules in both development checkouts and
  packaged OTP releases. Callers that want a single canonical dir
  should use `beam_dir/0`.
  """
  @spec beam_dirs() :: [String.t()]
  def beam_dirs do
    ([configured_beam_dir()] ++
       cure_lib_beam_dirs() ++
       [bundled_beam_dir()] ++
       launcher_home_beam_dirs() ++
       cure_home_beam_dirs() ++
       [@checkout_beam] ++
       [@legacy_cwd_beam])
    |> Enum.reject(&is_nil/1)
    |> Enum.map(&Cure.Compiler.Artifacts.Writer.resolve/1)
    |> Enum.uniq()
    |> Enum.filter(&File.dir?/1)
  end

  @doc """
  Return the first existing stdlib BEAM directory, or `nil` when no
  candidate is present on disk. A `nil` result means the stdlib
  BEAMs were never bundled and no compile-time fallback exists; the
  REPL will still function for type inference (sources handle that),
  but any `Std.*.y` call will raise `:undef` until BEAMs are made
  available or the source-JIT fallback in `Cure.Stdlib.Preload`
  recovers them.
  """
  @spec beam_dir() :: String.t() | nil
  def beam_dir, do: List.first(beam_dirs())

  @doc """
  Return the stdlib artifact publication directory for a Mix environment.

  Test VMs share one publication root. Its children are immutable,
  content-addressed generations and publication is lock-serialized, so
  concurrent suites can reuse identical interfaces without replacing files
  another VM has loaded. Development and production builds retain the
  historical canonical output.
  """
  @spec build_beam_dir(atom(), term()) :: String.t()
  def build_beam_dir(:test, _identity), do: Path.join(["_build", "cure", "test", "ebin"])

  def build_beam_dir(_environment, _identity), do: @legacy_cwd_beam

  @doc """
  Default destination for `Mix.Tasks.Cure.BundleStdlib` and its
  consumers. Exposed as a function (rather than a module attribute)
  so tests can stub it without pulling in Mix machinery.
  """
  @spec bundle_destination() :: String.t()
  def bundle_destination, do: Path.join(["priv", "std"])

  @doc """
  Default destination for `Mix.Tasks.Cure.BundleStdlibBeams` and its
  consumers. Mirrors `bundle_destination/0` but points at the
  compiled-BEAM staging directory.
  """
  @spec beam_bundle_destination() :: String.t()
  def beam_bundle_destination, do: Path.join(["priv", "ebin"])

  # ---------------------------------------------------------------------------

  @doc false
  @spec configured_source_dir() :: String.t() | nil
  def configured_source_dir do
    case Application.get_env(:cure, :stdlib_source_dir) do
      dir when is_binary(dir) -> dir
      _ -> nil
    end
  end

  # Back-compat alias for external callers that used the pre-`beam`
  # naming. Deprecated but left in place to avoid churning every
  # caller in the same changeset.
  @doc false
  @deprecated "Use configured_source_dir/0"
  @spec configured_dir() :: String.t() | nil
  def configured_dir, do: configured_source_dir()

  @doc false
  @spec bundled_source_dir() :: String.t() | nil
  def bundled_source_dir do
    case cure_priv_dir() do
      nil -> nil
      priv -> Path.join(priv, "std")
    end
  end

  @doc false
  @spec bundled_regex_source_dir() :: String.t() | nil
  def bundled_regex_source_dir do
    case cure_priv_dir() do
      nil -> nil
      priv -> Path.join([priv, "std_deps", "regex"])
    end
  end

  @doc false
  @spec bundled_trusted_source_dir() :: String.t() | nil
  def bundled_trusted_source_dir do
    case cure_priv_dir() do
      nil -> nil
      priv -> Path.join(priv, "trusted")
    end
  end

  @doc false
  @deprecated "Use bundled_source_dir/0"
  @spec bundled_dir() :: String.t() | nil
  def bundled_dir, do: bundled_source_dir()

  @doc false
  @spec configured_beam_dir() :: String.t() | nil
  def configured_beam_dir do
    case Application.get_env(:cure, :stdlib_beam_dir) do
      dir when is_binary(dir) -> dir
      _ -> nil
    end
  end

  @doc false
  @spec bundled_beam_dir() :: String.t() | nil
  def bundled_beam_dir do
    case cure_priv_dir() do
      nil -> nil
      priv -> Path.join(priv, "ebin")
    end
  end

  defp cure_priv_dir do
    case :persistent_term.get(@priv_dir_pt_key, :missing) do
      priv when is_binary(priv) ->
        priv

      :missing ->
        case :code.priv_dir(:cure) do
          {:error, _} ->
            nil

          priv ->
            priv_str = to_string(priv)
            :persistent_term.put(@priv_dir_pt_key, priv_str)
            priv_str
        end
    end
  end

  @doc """
  Return the value of the `CURE_LIB` environment variable, normalised.

  `CURE_LIB` points directly at a directory containing compiled
  `Cure.Std.*.beam` files. Unlike `CURE_HOME` (which expects a Cure
  checkout root), `CURE_LIB` requires no subdirectory convention: the
  directory itself is placed on the BEAM search list.

  Trailing whitespace is stripped and an empty value is treated as
  unset (returning `nil`).
  """
  @spec cure_lib() :: String.t() | nil
  def cure_lib do
    case System.get_env(@cure_lib_env_var) do
      value when is_binary(value) ->
        case String.trim(value) do
          "" -> nil
          trimmed -> trimmed
        end

      _ ->
        nil
    end
  end

  @doc """
  Return the candidate stdlib BEAM directories derived from
  `CURE_LIB`. The directory itself is used directly (no subdirectory
  convention). Always returns a list (possibly empty).
  """
  @spec cure_lib_beam_dirs() :: [String.t()]
  def cure_lib_beam_dirs do
    case cure_lib() do
      nil -> []
      dir -> [dir]
    end
  end

  @doc """
  Return the candidate stdlib source directories derived from
  `CURE_LIB`. Always returns a list (possibly empty).

  `CURE_LIB` names a compiled `ebin` directory, and the sources are located
  relative to it. Two conventions are tried, because both occur in practice:

    * `../std` and `../trusted` — a bundled install where `ebin` and the source
      trees are siblings (`priv/ebin` next to `priv/std`).
    * `../../lib/std` and `../../lib/trusted` — a development checkout, where
      `CURE_LIB` is `_build/<env>/lib/cure/ebin` or `_build/cure/ebin` and the
      sources are the repo's `lib/` tree.

  `../trusted` (and `../../lib/trusted`) are included because `CURE_LIB` pins
  the whole Cure installation, and the trusted layer is part of it: a session
  that can resolve `Std.List` must be able to resolve `Trusted.File` from the
  same pin, or the two libraries would need two different configuration knobs.
  """
  @spec cure_lib_source_dirs() :: [String.t()]
  def cure_lib_source_dirs do
    case cure_lib() do
      nil ->
        []

      dir ->
        [
          Path.expand(Path.join(dir, "../std")),
          Path.expand(Path.join(dir, "../trusted")),
          Path.expand(Path.join(dir, "../../lib/std")),
          Path.expand(Path.join(dir, "../../lib/trusted"))
        ]
    end
  end

  @doc """
  Return the value of the `CURE_HOME` environment variable, normalised.

  Trailing whitespace is stripped and an empty value is treated as
  unset (returning `nil`). Use this to teach the `cure` escript where
  the canonical Cure checkout lives so it can locate the stdlib
  regardless of the caller's working directory.
  """
  @spec cure_home() :: String.t() | nil
  def cure_home do
    case System.get_env(@cure_home_env_var) do
      value when is_binary(value) ->
        case String.trim(value) do
          "" -> nil
          trimmed -> trimmed
        end

      _ ->
        nil
    end
  end

  @doc """
  Return the candidate stdlib BEAM directories derived from
  `CURE_HOME`, in priority order. Always returns a list (possibly
  empty); callers are expected to filter for existence themselves.
  """
  @spec cure_home_beam_dirs() :: [String.t()]
  def cure_home_beam_dirs do
    case cure_home() do
      nil ->
        []

      home ->
        [
          Path.join([home, "priv", "ebin"]),
          Path.join([home, "_build", "cure", "ebin"])
        ]
    end
  end

  @doc """
  Return the candidate stdlib source directories derived from
  `CURE_HOME`, in priority order. Always returns a list (possibly
  empty); callers are expected to filter for existence themselves.
  """
  @spec cure_home_source_dirs() :: [String.t()]
  def cure_home_source_dirs do
    case cure_home() do
      nil ->
        []

      home ->
        [
          Path.join([home, "priv", "std"]),
          Path.join([home, "lib", "std"])
        ]
    end
  end

  @doc false
  @spec cure_home_regex_source_dirs() :: [String.t()]
  def cure_home_regex_source_dirs do
    case cure_home() do
      nil -> []
      home -> [Path.join([home, "priv", "std_deps", "regex"]), Path.join([home, "lib", "std_deps", "regex"])]
    end
  end

  @doc false
  @spec cure_home_trusted_source_dirs() :: [String.t()]
  def cure_home_trusted_source_dirs do
    case cure_home() do
      nil -> []
      home -> [Path.join([home, "priv", "trusted"]), Path.join([home, "lib", "trusted"])]
    end
  end

  @doc false
  @spec launcher_home_beam_dirs() :: [String.t()]
  def launcher_home_beam_dirs, do: launcher_home_beam_dirs_for(default_launcher_home())

  @doc false
  @spec launcher_home_beam_dirs(charlist() | String.t()) :: [String.t()]
  def launcher_home_beam_dirs(script_name), do: launcher_home_beam_dirs_for(launcher_home(script_name))

  defp launcher_home_beam_dirs_for(nil), do: []

  defp launcher_home_beam_dirs_for(home),
    do: [Path.join([home, "priv", "ebin"]), Path.join([home, "_build", "cure", "ebin"])]

  @doc false
  @spec launcher_home_source_dirs() :: [String.t()]
  def launcher_home_source_dirs, do: launcher_home_source_dirs_for(default_launcher_home())

  @doc false
  @spec launcher_home_source_dirs(charlist() | String.t()) :: [String.t()]
  def launcher_home_source_dirs(script_name), do: launcher_home_source_dirs_for(launcher_home(script_name))

  defp launcher_home_source_dirs_for(nil), do: []

  defp launcher_home_source_dirs_for(home),
    do: [Path.join([home, "priv", "std"]), Path.join([home, "lib", "std"])]

  @doc false
  @spec launcher_home_regex_source_dirs() :: [String.t()]
  def launcher_home_regex_source_dirs, do: launcher_home_regex_source_dirs_for(default_launcher_home())

  @doc false
  @spec launcher_home_regex_source_dirs(charlist() | String.t()) :: [String.t()]
  def launcher_home_regex_source_dirs(script_name),
    do: launcher_home_regex_source_dirs_for(launcher_home(script_name))

  defp launcher_home_regex_source_dirs_for(nil), do: []

  defp launcher_home_regex_source_dirs_for(home),
    do: [Path.join([home, "priv", "std_deps", "regex"]), Path.join([home, "lib", "std_deps", "regex"])]

  @doc false
  @spec launcher_home_trusted_source_dirs() :: [String.t()]
  def launcher_home_trusted_source_dirs,
    do: launcher_home_trusted_source_dirs_for(default_launcher_home())

  @doc false
  @spec launcher_home_trusted_source_dirs(charlist() | String.t()) :: [String.t()]
  def launcher_home_trusted_source_dirs(script_name),
    do: launcher_home_trusted_source_dirs_for(launcher_home(script_name))

  defp launcher_home_trusted_source_dirs_for(nil), do: []

  defp launcher_home_trusted_source_dirs_for(home),
    do: [Path.join([home, "priv", "trusted"]), Path.join([home, "lib", "trusted"])]

  defp default_launcher_home do
    case :persistent_term.get(@launcher_home_pt_key, :missing) do
      :missing ->
        home = launcher_home(:escript.script_name())
        :persistent_term.put(@launcher_home_pt_key, home)
        home

      home ->
        home
    end
  end

  defp launcher_home(script_name) do
    script_name = to_string(script_name)

    if script_name == "" or String.starts_with?(script_name, "-") do
      nil
    else
      script_name |> Path.expand() |> Path.dirname()
    end
  end
end
