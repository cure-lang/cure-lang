defmodule Mix.Tasks.Cure.BundleStdlib do
  @moduledoc """
  Copy foundational `lib/std/*.cure` sources into `priv/std/*.cure`, the
  embedded Regex package into `priv/std_deps/regex/*.cure`, and the trusted
  `lib/trusted/*.cure` second-level library and its `.trust` audit baselines
  into `priv/trusted/`.

  Host applications (e.g. `:cure_site`) that embed the Cure REPL need
  the stdlib `.cure` source files at runtime in order to resolve
  `:t Std.List.map`, `:doc Std.List`, and short-name imports from
  `use Std.Mod`. The files are not reachable via the host's cwd, and
  production releases strip the `lib/` source tree -- so we stage a
  copy under `priv/std/`, which Mix always propagates into dependency
  builds and OTP releases.

  The task is idempotent: files are only re-copied when their contents differ
  from the destination. It is a no-op when
  `lib/std/` is missing (for example, when Cure is consumed from a hex
  package whose `files:` list already bundled the stdlib somewhere
  else).

  Wired into the default `compile` alias in `mix.exs`, so end users do
  not need to invoke it explicitly.
  """

  use Mix.Task

  alias Cure.Stdlib.Paths

  @shortdoc "Bundle Cure stdlib and embedded package sources"

  @source_dir Path.join(["lib", "std"])
  @regex_source_dir Path.join(["lib", "std_deps", "regex"])
  @regex_destination Path.join(["priv", "std_deps", "regex"])
  @trusted_source_dir Path.join(["lib", "trusted"])
  @trusted_destination Path.join(["priv", "trusted"])

  @impl Mix.Task
  def run(_args) do
    {:ok, foundation} = bundle(@source_dir, Paths.bundle_destination())
    {:ok, regex} = bundle(@regex_source_dir, @regex_destination)
    {:ok, trusted} = bundle(@trusted_source_dir, @trusted_destination)

    {:ok,
     %{
       copied: foundation.copied + regex.copied + trusted.copied,
       skipped: foundation.skipped + regex.skipped + trusted.skipped
     }}
  end

  defp bundled_files(dir) do
    Enum.flat_map(["**/*.cure", "**/*.trust"], &Path.wildcard(Path.join(dir, &1)))
    |> Enum.sort()
  end

  @doc false
  @spec bundle(String.t(), String.t()) :: {:ok, %{copied: non_neg_integer(), skipped: non_neg_integer()}}
  def bundle(source_dir, dest_dir) do
    if File.dir?(source_dir) do
      File.mkdir_p!(dest_dir)

      sources = bundled_files(source_dir)
      prune_removed_sources(sources, source_dir, dest_dir)

      sources
      |> Enum.reduce({:ok, %{copied: 0, skipped: 0}}, fn src, {:ok, counts} ->
        rel = Path.relative_to(src, source_dir)
        dst = Path.join(dest_dir, rel)

        if should_copy?(src, dst) do
          File.mkdir_p!(Path.dirname(dst))
          File.cp!(src, dst)
          {:ok, %{counts | copied: counts.copied + 1}}
        else
          {:ok, %{counts | skipped: counts.skipped + 1}}
        end
      end)
    else
      {:ok, %{copied: 0, skipped: 0}}
    end
  end

  defp prune_removed_sources(sources, source_dir, dest_dir) do
    current = sources |> Enum.map(&Path.relative_to(&1, source_dir)) |> MapSet.new()

    dest_dir
    |> bundled_files()
    |> Enum.reject(&MapSet.member?(current, Path.relative_to(&1, dest_dir)))
    |> Enum.each(&File.rm!/1)
  end

  @doc false
  # Trust baselines and their sources must move together, including edits in
  # the same filesystem timestamp tick or checkouts with preserved mtimes.
  @spec should_copy?(String.t(), String.t()) :: boolean()
  def should_copy?(src, dst) do
    case {File.read(src), File.read(dst)} do
      {{:ok, contents}, {:ok, contents}} -> false
      {{:ok, _}, _} -> true
      _ -> false
    end
  end
end
