defmodule Cure.Release do
  @moduledoc """
  Build BEAM releases from a Cure project.

  A release is a self-contained directory layout that `erl` can boot
  without Mix or Elixir. `Cure.Release.build/2` assembles that layout
  from the compiled output of `Cure.Project.compile_project/2`:

      _build/cure/rel/<name>/
        lib/<app>-<vsn>/ebin/*.{beam,app}   # for every included app
        releases/<vsn>/<name>.rel
        releases/<vsn>/start.boot
        releases/<vsn>/start.script
        releases/<vsn>/sys.config
        releases/<vsn>/vm.args
        bin/<name>                          # Unix runner script

  The project's `[release]` table in `Cure.toml` controls the release
  name, version, extra applications, and optional overrides for
  `vm.args` / `sys.config`. ERTS is *not* bundled by default; pass
  `include_erts: true` or set `[release].include_erts = true` to
  include it.

  ## Hot code upgrades

  Pass `upgrade_from: "<old_vsn>"` (or a path to an earlier release / `.rel`
  file) to `build/2`, or call `Cure.Release.upgrade/3`, to diff the new release
  against the previous one, verify typed state migrations (including Z3 SMT
  invariant checks), emit `<app>.appup` files, and compile `releases/<vsn>/relup`
  via `:systools.make_relup/4`.
  """

  @default_vm_args """
  ## vm.args written by Cure.Release. Edit in place or override via
  ## [release].vm_args in Cure.toml.
  -name <%= name %>@127.0.0.1
  -setcookie <%= cookie %>

  ## Disable cookie printing
  +W w

  ## Enable kernel poll and a larger async-thread pool.
  +K true
  +A 64
  """

  @doc """
  Build the release described by the project.

  Returns `{:ok, release_dir}` on success or `{:error, reason}` on
  failure. `release_dir` is the absolute path of the top-level release
  directory (`_build/cure/rel/<name>`).

  ## Options

    * `:output_dir`   -- top-level directory for the release. Defaults
      to `"_build/cure/rel/<name>"` under the project root.
    * `:include_erts` -- whether to bundle ERTS with the release.
      Defaults to `[release].include_erts` (which itself defaults to
      `false`).
    * `:extra_apps`   -- list of atom app names to append to the
      release's top-level applications list.
    * `:overwrite`    -- when `true`, delete the output directory before
      writing. Defaults to `true` (automatically disabled when `:upgrade_from`
      is set so prior release versions in the same directory are preserved).
    * `:upgrade_from` -- previous release version (e.g. `"0.1.0"`) or path to
      an earlier release / `.rel` file to generate typed `.appup` and `relup`
      upgrade artifacts from.
    * `:dry_run`      -- when `true` with `:upgrade_from`, verify migrations
      without writing `.appup`/`relup`.
    * `:strict_smt`   -- when `true`, fail closed if an SMT invariant cannot
      be proven.
    * `:tar`          -- when `true` with `:upgrade_from`, also build a
      `.tar.gz` release archive via `:systools.make_tar/2`.
  """
  @spec build(Cure.Project.t(), keyword()) :: {:ok, String.t()} | {:error, term()}
  def build(%Cure.Project{} = project, opts \\ []) do
    case Keyword.get(opts, :upgrade_from) do
      nil ->
        build_fresh(project, opts)

      from ->
        with {:ok, release_dir, _upgrade_result} <- upgrade(project, from, opts) do
          {:ok, release_dir}
        end
    end
  end

  @doc """
  Build a new release and generate typed hot code upgrade artifacts (`.appup`
  and `relup`) from `upgrade_from` (a version string under the same release
  directory, a path to another release directory, or a direct `.rel` path).

  Returns `{:ok, release_dir, upgrade_result}` on success, or `{:error, reason}`
  (including `E124` unmigrated state, `E125` invariant violation, or `E126`
  relup generation failure).
  """
  @spec upgrade(Cure.Project.t(), String.t(), keyword()) ::
          {:ok, String.t(), Cure.Release.Upgrade.upgrade_result()} | {:error, term()}
  def upgrade(%Cure.Project{} = project, upgrade_from, opts \\ []) when is_binary(upgrade_from) do
    with {:ok, release} <- resolve_release(project, opts),
         release_dir <- release_dir(project, release, opts),
         {:ok, old_snap} <- Cure.Release.Snapshot.load(release_dir, upgrade_from),
         :ok <- validate_upgrade_versions(old_snap.vsn, release.vsn),
         # Preserve existing release versions & lib/<app>-<old_vsn> in place
         build_opts = Keyword.put(opts, :overwrite, false),
         {:ok, release_dir} <- build_fresh(project, build_opts),
         {:ok, new_snap} <- Cure.Release.Snapshot.load(release_dir, release.vsn),
         {:ok, upgrade_result} <- Cure.Release.Upgrade.generate(old_snap, new_snap, opts) do
      {:ok, release_dir, upgrade_result}
    end
  end

  defp build_fresh(%Cure.Project{} = project, opts) do
    with {:ok, compile_result} <- compile_project(project, opts),
         {:ok, release} <- resolve_release(project, opts),
         release_dir <- release_dir(project, release, opts),
         :ok <- prepare_output(release_dir, Keyword.get(opts, :overwrite, true)),
         :ok <- copy_applications(release, project, release_dir, opts, compile_result),
         {:ok, rel_path} <- write_rel_file(release, project, release_dir),
         :ok <- make_boot_script(rel_path, release_dir, release),
         :ok <- write_sys_config(release, project, release_dir),
         :ok <- write_vm_args(release, project, release_dir),
         :ok <- write_runner(release, project, release_dir),
         :ok <- maybe_write_proof_receipt(release, project, release_dir, opts) do
      maybe_copy_erts(release, release_dir, opts)
      {:ok, release_dir}
    end
  end

  defp validate_upgrade_versions(old_vsn, new_vsn) when old_vsn == new_vsn do
    {:error,
     {:upgrade_relup_failed,
      %{
        message:
          "Cannot upgrade release from `#{old_vsn}` to the same version `#{new_vsn}`; bump the version in `Cure.toml`.",
        old_vsn: old_vsn,
        new_vsn: new_vsn
      }}}
  end

  defp validate_upgrade_versions(_old_vsn, _new_vsn), do: :ok

  defp maybe_write_proof_receipt(release, project, release_dir, opts) do
    if Keyword.get(opts, :emit_proof_receipt, false) do
      with {:ok, certs} <- Cure.Project.Proof.collect(project.root) do
        receipt = Cure.Project.Proof.build_release_receipt(release.name, release.vsn, release_dir)
        bytes = Cure.Project.Proof.serialize(certs ++ [receipt])
        path = Path.join([release_dir, "releases", to_string(release.vsn), "#{release.name}.cureproof"])
        File.write(path, bytes)
      end
    else
      :ok
    end
  end

  # -- Compile project -------------------------------------------------------

  defp compile_project(project, opts) do
    ebin_dir =
      Keyword.get(opts, :ebin_dir, Path.join(project.root, "_build/cure/project/ebin"))

    case Cure.Project.compile_project(project, output_dir: ebin_dir, emit_events: false) do
      {:ok, result} -> {:ok, Map.put(result, :ebin_dir, ebin_dir)}
      {:error, _} = err -> err
    end
  end

  # -- Release resolution ----------------------------------------------------

  defp resolve_release(%Cure.Project{release: nil} = project, opts) do
    # The project does not declare a [release] table; synthesise one
    # from the [project] and [application] sections so `cure release`
    # still works for minimal projects.
    {:ok,
     %{
       name: project_release_name(project, opts),
       vsn: project_version(project),
       include_erts: Keyword.get(opts, :include_erts, false),
       applications: Keyword.get(opts, :extra_apps, []),
       vm_args: nil,
       sys_config: nil
     }}
  end

  defp resolve_release(%Cure.Project{release: release} = project, opts) do
    {:ok,
     %{
       name: release.name || project_release_name(project, opts),
       vsn: release.vsn || project_version(project),
       include_erts:
         case Keyword.fetch(opts, :include_erts) do
           {:ok, v} -> v
           :error -> release.include_erts
         end,
       applications: (release.applications || []) ++ Keyword.get(opts, :extra_apps, []),
       vm_args: release.vm_args,
       sys_config: release.sys_config
     }}
  end

  defp project_release_name(project, opts) do
    Keyword.get(opts, :name) || Cure.Project.app_name_for(project)
  end

  defp project_version(%Cure.Project{application: %{vsn: vsn}}) when is_binary(vsn) and vsn != "",
    do: vsn

  defp project_version(%Cure.Project{version: v}) when is_binary(v) and v != "", do: v
  defp project_version(_), do: "0.1.0"

  defp release_dir(project, release, opts) do
    case Keyword.get(opts, :output_dir) do
      nil -> Path.join([project.root, "_build/cure/rel", release.name])
      dir -> Path.expand(dir)
    end
  end

  defp prepare_output(release_dir, true) do
    _ = File.rm_rf(release_dir)
    File.mkdir_p(release_dir)
  end

  defp prepare_output(release_dir, false) do
    File.mkdir_p(release_dir)
  end

  # -- Application closure + copy -------------------------------------------

  defp copy_applications(release, project, release_dir, _opts, compile_result) do
    closure = application_closure(release, project)

    release_lib = Path.join(release_dir, "lib")
    File.mkdir_p!(release_lib)

    {copied, skipped} =
      Enum.reduce(closure, {[], []}, fn app_atom, {copied, skipped} ->
        case copy_application(app_atom, release_lib, project, compile_result) do
          :ok -> {[app_atom | copied], skipped}
          {:error, {:release_app_missing, app, _reason}} -> {copied, [app | skipped]}
        end
      end)

    # Stash the final app list on the process dictionary so the
    # downstream `.rel` builder and boot-script step only include
    # apps that were actually placed under `release_dir/lib/`.
    Process.put({__MODULE__, :resolved_apps}, Enum.reverse(copied))

    if skipped != [] do
      :logger.warning(~c"cure release: skipping apps that were not loaded: ~p", [skipped])
    end

    # A copied app's `.app` file may still declare dependencies on the apps we
    # just skipped. `:systools.make_script/2` walks those transitively and
    # refuses the release:
    #
    #     {:error, :systools_make,
    #      {:undefined_applications, [:typle, :decimal, :color, ...]}}
    #
    # Prune the unresolvable names from every copied `.app` so the release's
    # dependency graph is closed over what is actually present.
    prune_unavailable_app_dependencies!(release_lib, skipped)

    with :ok <- copy_verified_stdlib(release_lib, copied),
         :ok <- copy_project_dependencies(release_lib, project) do
      :ok
    end
  end

  # Drop `unavailable` from the `applications` (and `included_applications`)
  # list of every `.app` resource under `release_lib`.
  defp prune_unavailable_app_dependencies!(_release_lib, []), do: :ok

  defp prune_unavailable_app_dependencies!(release_lib, unavailable) do
    drop = MapSet.new(unavailable)

    release_lib
    |> Path.join("*/ebin/*.app")
    |> Path.wildcard()
    |> Enum.each(&prune_app_file(&1, drop))
  end

  defp prune_app_file(path, drop) do
    with {:ok, [{:application, app, props}]} <- :file.consult(String.to_charlist(path)) do
      pruned =
        props
        |> Keyword.update(:applications, [], fn apps -> Enum.reject(apps, &MapSet.member?(drop, &1)) end)
        |> Keyword.update(:included_applications, [], fn apps -> Enum.reject(apps, &MapSet.member?(drop, &1)) end)

      contents = :io_lib.format(~c"~p.~n", [{:application, app, pruned}])
      File.write!(path, IO.iodata_to_binary(contents))
    else
      _ -> :ok
    end
  end

  # Replace the `cure` app's ebin contents with the verified stdlib artifact set.
  #
  # `copy_verified_flat/2` copies only the stdlib's `.beam`/`.cureinterface`
  # files — it does NOT carry the `cure.app` resource. Worse, the stdlib beam
  # directory (`_build/cure/ebin`) does not contain a `cure.app` either, so
  # `copy_application/4` had nothing to copy in the first place. The release
  # therefore ended up with a `cure-<vsn>/ebin` holding ~170 beams and no app
  # spec, and `:systools.make_script/2` failed with
  #
  #     {:error, :systools_make, [error_reading: {:cure, {:not_found, ~c"cure.app"}}]}
  #
  # which the CLI flattened to the opaque
  # `cure release failed: an unexpected operating-system error`.
  #
  # After the flat copy the app resource is restored if it survived, and
  # otherwise synthesised from the loaded `:cure` application spec.
  # Add the verified stdlib beams to the release's `cure-<vsn>/ebin`.
  #
  # `copy_verified_flat/2` REPLACES the destination directory with the stdlib
  # artifact set, which contains only `Cure.Std.*` beams and `.cureinterface`
  # files. That wiped two things the release needs:
  #
  #   * the `cure.app` resource, whose `mod` is `{Cure.Application, []}`;
  #   * every `Elixir.Cure.*` module, including `Cure.Application` itself.
  #
  # The release then failed at boot with
  #
  #     {application_start_failure, cure,
  #      {bad_return, {{'Elixir.Cure.Application', start, [normal, []]},
  #                    {'EXIT', {undef, [{'Elixir.Cure.Application', start, …}]}}}}}
  #
  # Copying the stdlib beams in file-by-file (rather than flat-replacing the
  # directory) keeps the app resource and the Elixir-side modules intact.
  defp copy_verified_stdlib(release_lib, copied_apps) do
    if :cure in copied_apps do
      with {:ok, set} <-
             Cure.Compiler.Artifacts.open_verified_set(
               kind: :stdlib,
               candidates: Cure.Stdlib.Paths.beam_dirs()
             ),
           version <- Application.spec(:cure, :vsn) |> to_string(),
           destination <- Path.join([release_lib, "cure-#{version}", "ebin"]) do
        File.mkdir_p!(destination)

        set.artifact_root
        |> Path.join("*.beam")
        |> Path.wildcard()
        |> Enum.each(fn src ->
          File.cp!(src, Path.join(destination, Path.basename(src)))
        end)

        copy_cure_runtime_modules(destination)
        ensure_app_resource(destination)
      end
    else
      :ok
    end
  end

  # Copy the `Elixir.Cure.*` modules (the runtime/application side of the `cure`
  # app) into the release's `cure-<vsn>/ebin`.
  #
  # The stdlib artifact set holds only the `Cure.Std.*` surface, and `:cure`'s
  # ebin in the escript has no real directory to copy the rest from. The app's
  # own `mod` — `Cure.Application` — and everything it starts therefore had to
  # be materialised from `:code.get_object_code/1`, exactly like any other
  # bundled app. Without them the release dies at boot with
  # `function Cure.Application.start/2 is undefined`.
  defp copy_cure_runtime_modules(destination) do
    :cure
    |> Application.spec(:modules)
    |> List.wrap()
    |> Enum.each(fn mod ->
      case :code.get_object_code(mod) do
        {^mod, binary, _path} ->
          File.write!(Path.join(destination, "#{mod}.beam"), binary)

        _ ->
          :ok
      end
    end)
  end

  # Guarantee a readable `<app>.app` in `destination`, synthesising one from the
  # loaded spec when the directory has none.
  defp ensure_app_resource(destination) do
    if Path.wildcard(Path.join(destination, "cure.app")) == [] do
      write_staged_app_resource(:cure, destination)
    else
      :ok
    end
  end

  defp copy_project_dependencies(release_lib, project) do
    dependency_roots = Cure.Project.dependency_ebin_paths(project)

    if dependency_roots == [] do
      :ok
    else
      project_app = Cure.Project.app_name_for(project)

      case Path.wildcard(Path.join([release_lib, "#{project_app}-*", "ebin"])) do
        [destination] -> build_release_artifact_set(destination, dependency_roots)
        [] -> {:error, {:release_app_missing, String.to_atom(project_app), :missing_project_ebin}}
        paths -> {:error, {:artifact_error, "Ambiguous project release artifact roots", %{paths: paths}}}
      end
    end
  end

  defp build_release_artifact_set(destination, dependency_roots) do
    with {:ok, project_set} <- Cure.Compiler.Artifacts.open_verified_set(destination) do
      package_artifact_digests =
        case get_in(project_set, [:dependencies, :packages]) do
          generations when is_map(generations) and map_size(generations) > 0 ->
            generations

          _ ->
            %{}
        end

      case Cure.Compiler.Artifacts.merge_verified_flat(
             [destination | dependency_roots],
             destination,
             kind: :release,
             package_artifact_digests: package_artifact_digests
           ) do
        {:ok, _set} -> :ok
        {:error, reason} -> {:error, reason}
      end
    end
  end

  defp resolved_apps(release, project) do
    case Process.get({__MODULE__, :resolved_apps}) do
      nil -> application_closure(release, project)
      apps -> apps
    end
  end

  # Every Cure release implicitly depends on the `cure` application
  # because compiled actors reference `Cure.Actor.State`, compiled
  # supervisors reference `Cure.Sup.Runtime`, and compiled FSMs
  # reference `Cure.FSM.Runtime`. Adding `:cure` (and with it the
  # transitive closure of its runtime) to the defaults makes the
  # generated release self-contained for supervision-tree
  # applications.
  @default_apps ~w(kernel stdlib compiler elixir cure)a

  defp application_closure(release, project) do
    project_app_atom = String.to_atom(Cure.Project.app_name_for(project))

    application_apps =
      case project.application do
        %{applications: apps} when is_list(apps) -> apps
        _ -> []
      end

    seed =
      @default_apps ++
        release.applications ++
        application_apps ++
        maybe_app(project_app_atom)

    seed
    |> Enum.map(&to_existing_atom/1)
    |> Enum.reject(&is_nil/1)
    |> expand_transitive_apps()
    |> Enum.uniq()
  end

  # Walk each seed app's `:applications` key recursively to compute the
  # transitive closure `:systools.make_script/2` requires.
  defp expand_transitive_apps(seed) do
    Enum.reduce(seed, {[], MapSet.new()}, fn app, {acc, seen} ->
      {collected, seen} = collect_app(app, seen)
      {acc ++ collected, seen}
    end)
    |> elem(0)
    |> Enum.uniq()
  end

  defp collect_app(app, seen) do
    if MapSet.member?(seen, app) do
      {[], seen}
    else
      # Ensure the application's .app file is loaded so `spec/2` can
      # return its dependency list. `Application.load/1` is a no-op
      # when the app is already loaded or running.
      _ = Application.load(app)

      deps = Application.spec(app, :applications) || []
      included = Application.spec(app, :included_applications) || []

      Enum.reduce([app | deps ++ included], {[], MapSet.put(seen, app)}, fn a, {acc, s} ->
        {collected, s} =
          if a == app do
            {[app], s}
          else
            collect_app(a, s)
          end

        {acc ++ collected, s}
      end)
    end
  end

  defp maybe_app(atom) when is_atom(atom) do
    if Atom.to_string(atom) == "", do: [], else: [atom]
  end

  defp to_existing_atom(atom) when is_atom(atom), do: atom

  defp to_existing_atom(string) when is_binary(string) do
    try do
      String.to_existing_atom(string)
    rescue
      ArgumentError -> String.to_atom(string)
    end
  end

  defp copy_application(app, release_lib, project, compile_result) do
    case locate_application(app, project, compile_result) do
      {:ok, vsn, {source_ebin, extra_files}} ->
        with :ok <- copy_ebin(app, source_ebin, release_lib, vsn) do
          dest = Path.join(release_lib, "#{app}-#{vsn}/ebin")

          Enum.each(extra_files, fn src ->
            File.cp!(src, Path.join(dest, Path.basename(src)))
          end)

          :ok
        end

      {:ok, vsn, source_ebin} ->
        copy_ebin(app, source_ebin, release_lib, vsn)

      {:error, reason} ->
        {:error, {:release_app_missing, app, reason}}
    end
  end

  # Copy every entry of `source_ebin` into `<release_lib>/<app>-<vsn>/ebin`.
  #
  # `File.ls!/1` used to be called on whatever `locate_application/3` returned.
  # That is total only while every located ebin is a real directory on disk.
  # Inside the `cure` escript it is not: `:code.lib_dir/1` resolves an
  # application's directory *relative to the escript archive*, so for a bundled
  # app such as `:elixir` it yields a path like
  # `<repo>/cure/elixir` — the escript FILE followed by a directory name. The
  # `File.ls!` then raised
  #
  #     ** (File.Error) could not list directory ".../cure/elixir/ebin":
  #        not a directory
  #
  # and took the whole `cure release` run down with a raw stacktrace instead of
  # reporting the app as unavailable. A missing/unreadable ebin is exactly the
  # `:release_app_missing` case the caller already handles (it is skipped with a
  # warning), so report it that way and let the release continue.
  defp copy_ebin(app, source_ebin, release_lib, vsn) do
    dest = Path.join(release_lib, "#{app}-#{vsn}/ebin")

    with {:ok, entries} <- ls_ebin(source_ebin) do
      File.mkdir_p!(dest)

      Enum.each(entries, fn entry ->
        src = Path.join(source_ebin, entry)
        dst = Path.join(dest, entry)
        File.cp!(src, dst)
      end)

      :ok
    else
      {:error, reason} -> {:error, {:release_app_missing, app, {:ebin_unreadable, source_ebin, reason}}}
    end
  end

  defp ls_ebin(dir) when is_binary(dir) do
    case File.ls(dir) do
      {:ok, entries} -> {:ok, entries}
      {:error, reason} -> {:error, reason}
    end
  end

  defp ls_ebin(other), do: {:error, {:not_a_path, other}}

  # Locate an application's ebin directory and vsn. For the project's
  # own app we look in the local `_build/cure/project/ebin`; every other app
  # comes from the currently-loaded code path, which covers the OTP
  # stdlib and every Hex dependency built by Mix.
  defp locate_application(app, project, compile_result) do
    ebin_dir =
      Map.get(
        compile_result,
        :ebin_dir,
        Path.join(project.root, "_build/cure/project/ebin")
      )

    project_app = String.to_atom(Cure.Project.app_name_for(project))

    cond do
      app == project_app ->
        app_path = Path.join(ebin_dir, "#{app}.app")

        if File.exists?(app_path) do
          with {:ok, artifact_set} <-
                 Cure.Compiler.Artifacts.open_verified_set(ebin_dir) do
            vsn = read_app_vsn(app_path)
            {:ok, vsn, {artifact_set.artifact_root, [app_path]}}
          end
        else
          {:error, :missing_app_file}
        end

      true ->
        case load_app_spec(app) do
          nil ->
            {:error, :not_loaded}

          spec ->
            vsn = to_string(Keyword.get(spec, :vsn, "0.0.0"))

            case resolve_app_ebin(app) do
              {:ok, ebin} -> {:ok, vsn, ebin}
              {:error, reason} -> {:error, reason}
            end
        end
    end
  end

  # Ensure an application's `.app` resource is loaded before asking for its
  # spec. Inside the `cure` escript the bundled OTP/Elixir libraries are on the
  # code path but their `.app` files are NOT loaded, so `Application.spec/1`
  # answered `nil` and `locate_application/3` reported `:not_loaded` for
  # `:elixir` — which is in `@default_apps` and required by the generated
  # `.rel`. The release then silently skipped it and `:systools.make_script/2`
  # failed with an opaque "unexpected operating-system error".
  #
  # `Application.load/1` is a no-op when the app is already loaded or running,
  # so this is safe in a Mix run too. `collect_app/2` already relies on the same
  # call for the same reason.
  defp load_app_spec(app) do
    case Application.spec(app) do
      nil ->
        _ = Application.load(app)
        Application.spec(app)

      spec ->
        spec
    end
  end

  # Resolve an application's ebin directory to a path that actually exists.
  #
  # Neither of the two obvious sources works inside the `cure` escript, because
  # both answer with a path derived from the escript ARCHIVE location rather
  # than a directory on disk — for a bundled app such as `:elixir` they yield
  # `<repo>/cure/elixir`, where `cure` is the escript FILE. The beams themselves
  # are perfectly loadable; only their on-disk location is fictitious.
  #
  # Three sources are therefore tried, most-trustworthy first:
  #
  #   1. the directory the app's own modules are actually loaded from
  #      (`:code.which/1`), which is a real filesystem path in a Mix run;
  #   2. `:code.lib_dir/1`, accepted only when the joined `ebin` is a directory;
  #   3. materialising the app's beams from `:code.get_object_code/1` into a
  #      staging directory — the escript case, where the code is loaded but has
  #      no directory to copy from.
  #
  # When none succeeds the app is reported as missing, so the caller skips it
  # with a warning instead of aborting the release.
  defp resolve_app_ebin(app) do
    candidates =
      [loaded_ebin(app), lib_dir_ebin(app)]
      |> Enum.reject(&is_nil/1)
      |> Enum.uniq()

    case Enum.find(candidates, &File.dir?/1) do
      nil ->
        case materialise_app_ebin(app) do
          {:ok, staged} -> {:ok, staged}
          :error -> {:error, {:ebin_not_found, app, candidates}}
        end

      ebin ->
        {:ok, ebin}
    end
  end

  # Write an app's loaded modules out as `.beam` files plus its `.app` resource,
  # so `copy_application/4` can copy them like any other ebin directory.
  #
  # This is what makes `cure release` work from the escript at all: the bundled
  # OTP/Elixir/dependency beams are loaded from the archive and have no real
  # directory, but `:code.get_object_code/1` returns their bytes regardless.
  defp materialise_app_ebin(app) do
    modules = Application.spec(app, :modules) || []

    if modules == [] do
      :error
    else
      dir = Path.join([System.tmp_dir!(), "cure_release_ebin", "#{app}"])

      written =
        Enum.count(modules, fn mod ->
          case :code.get_object_code(mod) do
            {^mod, binary, _file} ->
              path = Path.join(dir, "#{mod}.beam")
              File.mkdir_p!(dir)
              File.write!(path, binary)
              true

            _ ->
              false
          end
        end)

      if written == 0 do
        :error
      else
        write_staged_app_resource(app, dir)
        {:ok, dir}
      end
    end
  end

  # The `.app` resource must sit next to the beams for `:systools` to read the
  # app's vsn and dependency list out of the staged directory.
  defp write_staged_app_resource(app, dir) do
    case Application.spec(app) do
      nil ->
        :ok

      spec ->
        props =
          spec
          |> Keyword.take([
            :description,
            :vsn,
            :modules,
            :registered,
            :applications,
            :included_applications,
            :mod,
            :env,
            :maxT,
            :maxP,
            :start_phases
          ])

        contents = :io_lib.format(~c"~p.~n", [{:application, app, props}])
        File.write!(Path.join(dir, "#{app}.app"), IO.iodata_to_binary(contents))
    end
  end

  # The ebin directory of the first module this app actually exports. This is
  # the authoritative location in every runtime, including the escript.
  defp loaded_ebin(app) do
    case Application.spec(app, :modules) do
      modules when is_list(modules) and modules != [] ->
        modules
        |> Enum.find_value(fn mod ->
          case :code.which(mod) do
            path when is_list(path) and path != [] ->
              path = List.to_string(path)
              if Path.extname(path) == ".beam", do: Path.dirname(path), else: nil

            _ ->
              nil
          end
        end)

      _ ->
        nil
    end
  end

  defp lib_dir_ebin(app) do
    case :code.lib_dir(app) do
      dir when is_list(dir) -> Path.join(List.to_string(dir), "ebin")
      _ -> nil
    end
  end

  defp read_app_vsn(app_path) do
    case :file.consult(String.to_charlist(app_path)) do
      {:ok, [{:application, _, props}]} ->
        case Keyword.get(props, :vsn) do
          vsn when is_list(vsn) -> List.to_string(vsn)
          vsn when is_binary(vsn) -> vsn
          _ -> "0.0.0"
        end

      _ ->
        "0.0.0"
    end
  end

  # -- .rel file -------------------------------------------------------------

  defp write_rel_file(release, project, release_dir) do
    releases_dir = Path.join(release_dir, "releases/#{release.vsn}")
    File.mkdir_p!(releases_dir)

    erts_vsn = :erlang.system_info(:version) |> List.to_string()

    rel_apps =
      release
      |> resolved_apps(project)
      |> Enum.filter(&app_resource_present?(release_dir, &1))
      |> Enum.map(fn app ->
        vsn =
          case Application.spec(app, :vsn) do
            nil ->
              # project's own app: read from .app file we emitted
              ebin = Path.join(project.root, "_build/cure/project/ebin")
              read_app_vsn(Path.join(ebin, "#{app}.app"))

            v when is_list(v) ->
              List.to_string(v)

            v when is_binary(v) ->
              v
          end

        {app, String.to_charlist(vsn)}
      end)
      |> Enum.uniq_by(&elem(&1, 0))

    rel_term =
      {:release, {String.to_charlist(release.name), String.to_charlist(release.vsn)},
       {:erts, String.to_charlist(erts_vsn)}, rel_apps}

    rel_path = Path.join(releases_dir, "#{release.name}.rel")
    contents = :io_lib.format(~c"~p.~n", [rel_term])
    File.write!(rel_path, IO.iodata_to_binary(contents))

    {:ok, rel_path}
  end

  # Whether `<release_dir>/lib/<app>-<vsn>/ebin/<app>.app` exists.
  #
  # `:systools.make_script/2` refuses a `.rel` that names an application whose
  # `.app` resource is not on the search path:
  #
  #     {:error, :systools_make,
  #      {:undefined_applications, [:typle, :decimal, :color, ...]}}
  #
  # `copy_applications/5` records what it copied, but that stash is a process
  # dictionary entry and is not guaranteed to be visible here. Filtering the
  # `.rel` on what is actually on disk keeps the two consistent regardless.
  defp app_resource_present?(release_dir, app) do
    Path.wildcard(Path.join([release_dir, "lib", "#{app}-*", "ebin", "#{app}.app"])) != []
  end

  # -- Boot script -----------------------------------------------------------

  defp make_boot_script(rel_path, release_dir, release) do
    # `:systools` ships with `:sasl`; ensure it is loaded before we
    # reach for `make_script/2`. When the app is already running this
    # is a no-op, and `ensure_all_started/1` never raises on an
    # `:already_started` tag.
    _ = Application.ensure_all_started(:sasl)

    releases_dir = Path.join(release_dir, "releases/#{release.vsn}")
    rel_base = String.replace_suffix(rel_path, ".rel", "")

    # :systools wants path/to/name (without the .rel). The :path must
    # include every lib/<app>-<vsn>/ebin directory we copied.
    paths =
      release_dir
      |> Path.join("lib/*/ebin")
      |> Path.wildcard()
      |> Enum.map(&String.to_charlist/1)

    release_lib = release_dir |> Path.join("lib") |> String.to_charlist()

    opts = [
      {:path, paths},
      {:outdir, String.to_charlist(releases_dir)},
      # Rewrite `$ROOT/lib/<App>-<Vsn>/ebin` references in the boot
      # script to `$RELEASE_LIB/<App>-<Vsn>/ebin`. The runner script
      # passes `-boot_var RELEASE_LIB $RELEASE_ROOT/lib` so the
      # release's own copy of each app is used at boot, instead of
      # the host Erlang's installation paths.
      {:variables, [{~c"RELEASE_LIB", release_lib}]},
      :silent,
      :no_warn_sasl,
      :no_dot_erlang
    ]

    case :systools.make_script(String.to_charlist(rel_base), opts) do
      :ok ->
        :ok

      {:ok, _module, _warnings} ->
        :ok

      {:error, module, reason} ->
        {:error, {:release_build_failed, module, reason}}

      other ->
        {:error, {:release_build_failed, other}}
    end
  end

  # -- sys.config ------------------------------------------------------------

  defp write_sys_config(%{sys_config: src, vsn: vsn}, project, release_dir) when is_binary(src) do
    src_path = Path.expand(src, project.root)
    dest = Path.join(release_dir, "releases/#{vsn}/sys.config")

    case File.read(src_path) do
      {:ok, contents} ->
        File.write!(dest, contents)
        :ok

      {:error, reason} ->
        {:error, {:sys_config_read_failed, src_path, reason}}
    end
  end

  defp write_sys_config(%{vsn: vsn}, project, release_dir) do
    dest = Path.join(release_dir, "releases/#{vsn}/sys.config")
    env = (project.application && Map.get(project.application, :env, %{})) || %{}
    app_atom = String.to_atom(Cure.Project.app_name_for(project))

    project_config =
      if env == %{} do
        []
      else
        env_list =
          Enum.map(env, fn {k, v} ->
            key =
              cond do
                is_atom(k) -> k
                is_binary(k) -> String.to_atom(k)
                true -> k
              end

            {key, v}
          end)

        [{app_atom, env_list}]
      end

    # `logger` must be configured explicitly in a release. Without these keys
    # its `start/2` raises
    #
    #     could not fetch application environment :handle_otp_reports for
    #     application :logger because configuration at :handle_otp_reports
    #     was not set
    #
    # and the release dies before running anything. `relx` emits the same
    # defaults for every release it builds.
    config_term = [{:logger, logger_env()} | project_config]

    contents = :io_lib.format(~c"~p.~n", [config_term])
    File.write!(dest, IO.iodata_to_binary(contents))
    :ok
  end

  # The `logger` release configuration.
  #
  # `logger`'s `start/2` reads several keys with `Application.fetch_env!/2`, so
  # a release that ships an empty `sys.config` dies at boot with
  #
  #     could not fetch application environment :handle_otp_reports for
  #     application :logger because configuration at :handle_otp_reports
  #     was not set
  #
  # (and then `:translators`, then `:truncate`, … one key at a time). These are
  # the defaults from `logger.app` itself, so the release behaves exactly like
  # a plain Erlang/Elixir node.
  defp logger_env do
    [
      {:utc_log, false},
      {:truncate, 8096},
      {:translators, [{Elixir.Logger.Translator, :translate}]},
      {:handle_otp_reports, true},
      {:handle_sasl_reports, false},
      {:always_evaluate_messages, false},
      {:compile_time_purge_matching, []},
      {:compile_time_application, nil},
      {:translator_inspect_opts, []},
      {:start_options, []},
      {:sync_threshold, 20},
      {:discard_threshold, 500},
      {:discard_threshold_periodic_check, 30_000},
      {:metadata, []}
    ]
  end

  # -- vm.args ---------------------------------------------------------------

  defp write_vm_args(%{vm_args: src} = release, project, release_dir) when is_binary(src) do
    src_path = Path.expand(src, project.root)
    dest = Path.join(release_dir, "releases/#{release.vsn}/vm.args")

    case File.read(src_path) do
      {:ok, contents} ->
        File.write!(dest, contents)
        :ok

      {:error, reason} ->
        {:error, {:vm_args_read_failed, src_path, reason}}
    end
  end

  defp write_vm_args(release, _project, release_dir) do
    dest = Path.join(release_dir, "releases/#{release.vsn}/vm.args")

    cookie =
      :crypto.strong_rand_bytes(16)
      |> Base.encode16(case: :lower)
      |> String.to_charlist()
      |> List.to_string()

    rendered =
      @default_vm_args
      |> String.replace("<%= name %>", release.name)
      |> String.replace("<%= cookie %>", cookie)

    File.write!(dest, rendered)
    :ok
  end

  # -- Runner script ---------------------------------------------------------

  defp write_runner(release, _project, release_dir) do
    bin_dir = Path.join(release_dir, "bin")
    File.mkdir_p!(bin_dir)

    path = Path.join(bin_dir, release.name)

    script = """
    #!/usr/bin/env sh
    # Generated by Cure.Release. Boots the #{release.name} release.
    set -eu

    SELF_DIR=$(cd "$(dirname "$0")" && pwd)
    RELEASE_ROOT="$(cd "$SELF_DIR/.." && pwd)"
    RELEASE_VSN="#{release.vsn}"
    RELEASE_NAME="#{release.name}"

    ERL="${ERL:-erl}"

    # Put every release app's ebin on the code path up front.
    #
    # `-boot_var ROOT` only rewrites `$ROOT` references that appear *inside* the
    # boot script. The boot script's `primLoad` instruction loads each app's
    # modules before the corresponding `{path, …}` instruction takes effect, so
    # the very first application to start (`elixir`, whose `.app` declares
    # `mod: {elixir, []}`) was looked up on a code path that did not yet include
    # the release's own `lib/elixir-<vsn>/ebin`. The result was
    #
    #     {bad_return, {{elixir,start,[normal,[]]},
    #       {'EXIT',{undef,[{elixir,start,[normal,[]],[]},…]}}}}
    #
    # and the release died before printing anything. Passing `-pa` for every
    # `lib/*/ebin` makes those modules resolvable from the first instruction.
    set -- \\
      -boot "$RELEASE_ROOT/releases/$RELEASE_VSN/$RELEASE_NAME" \\
      -boot_var ROOT "$RELEASE_ROOT" \\
      -boot_var RELEASE_LIB "$RELEASE_ROOT/lib" \\
      -config "$RELEASE_ROOT/releases/$RELEASE_VSN/sys.config" \\
      -args_file "$RELEASE_ROOT/releases/$RELEASE_VSN/vm.args"

    for ebin in "$RELEASE_ROOT"/lib/*/ebin; do
      set -- "$@" -pa "$ebin"
    done

    exec "$ERL" "$@"
    """

    File.write!(path, script)
    File.chmod!(path, 0o755)
    :ok
  end

  # -- ERTS bundling ---------------------------------------------------------

  defp maybe_copy_erts(%{include_erts: true}, release_dir, _opts) do
    root = :code.root_dir() |> List.to_string()
    vsn = :erlang.system_info(:version) |> List.to_string()
    src = Path.join(root, "erts-#{vsn}")
    dest = Path.join(release_dir, "erts-#{vsn}")

    if File.dir?(src) do
      File.cp_r!(src, dest)
    end

    :ok
  end

  defp maybe_copy_erts(_, _release_dir, _opts), do: :ok
end
