defmodule Mix.Tasks.Cure.Docs.StageStdlib do
  @moduledoc """
  Link the active Cure standard-library generation into the Mix compile path.

      mix cure.docs.stage_stdlib

  `mix docs` runs `ExDoc.MixTasks.Docs`, which passes
  `[Mix.Project.compile_path()]` as its beam source. For Cure that directory
  holds the Elixir modules of the `:cure` application but **no** `Cure.Std.*`
  beams: the stdlib is compiled by `mix cure.compile_stdlib` into a
  content-addressed generation under
  `_build/cure/ebin/.cure_generations/<sha>/`, with the live one recorded in
  `_build/cure/ebin/current`.

  Without this step `mix docs` succeeds and emits a site containing every
  extra and zero API pages, which is a silent failure rather than an error.

  The task symlinks each `Cure.Std.*.beam` from the active generation into
  `Mix.Project.compile_path()`. Links are used rather than copies so a
  rebuilt stdlib is picked up without re-staging, and they are prefixed
  `Cure.Std.` so they cannot collide with the Elixir modules already there.

  It is wired into the `docs` alias in `mix.exs`, so `mix docs` works without
  the caller knowing about any of this.
  """

  use Mix.Task

  @shortdoc "Link the active Cure stdlib generation into the Mix compile path"

  @impl Mix.Task
  def run(_args) do
    compile_path = Mix.Project.compile_path()
    generation = active_generation()

    case generation do
      nil ->
        Mix.shell().info(
          "cure.docs.stage_stdlib: no stdlib generation found; " <>
            "run `mix cure.compile_stdlib` first"
        )

      dir ->
        beams =
          ["Cure.Std.*.beam", "Cure.Trusted.*.beam"]
          |> Enum.flat_map(&Path.wildcard(Path.join(dir, &1)))
          |> Enum.sort()

        if beams == [] do
          Mix.shell().info("cure.docs.stage_stdlib: #{dir} contains no Cure.Std.*/Cure.Trusted.* beams")
        else
          File.mkdir_p!(compile_path)
          Enum.each(beams, &link(&1, compile_path))

          Mix.shell().info(
            "cure.docs.stage_stdlib: linked #{length(beams)} stdlib/trusted beams " <>
              "from #{Path.relative_to_cwd(dir)}"
          )
        end
    end
  end

  # `_build/cure/ebin/current` names the live generation. `priv/ebin` is the
  # copy that ships with a release; it is checked second so a local build
  # always wins.
  defp active_generation do
    [Cure.Stdlib.Paths.build_beam_dir(Mix.env(), System.pid()), "_build/cure/ebin", "priv/ebin"]
    |> Enum.uniq()
    |> Enum.find_value(fn root ->
      with {:ok, gen} <- File.read(Path.join(root, "current")),
           dir = Path.join([root, ".cure_generations", String.trim(gen)]),
           true <- File.dir?(dir) do
        dir
      else
        _ -> nil
      end
    end)
  end

  defp link(source, compile_path) do
    target = Path.join(compile_path, Path.basename(source))

    # A stale link from a previous generation would shadow the new beam, so it
    # is removed first. `File.rm/1` on a regular file is also fine here: the
    # compile path can legitimately hold a real beam of the same name if the
    # stdlib was ever compiled directly into it.
    case File.lstat(target) do
      {:ok, _} -> File.rm(target)
      {:error, _} -> :ok
    end

    case File.ln_s(Path.expand(source), target) do
      :ok ->
        :ok

      {:error, reason} ->
        # Symlinks are unavailable on some filesystems (notably certain
        # Windows configurations); fall back to a copy so docs still build.
        case File.cp(source, target) do
          :ok ->
            :ok

          {:error, copy_reason} ->
            Mix.raise(
              "cure.docs.stage_stdlib: cannot stage #{source} " <>
                "(link: #{inspect(reason)}, copy: #{inspect(copy_reason)})"
            )
        end
    end
  end
end
