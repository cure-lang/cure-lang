defmodule Cure.Release.Relup do
  @moduledoc """
  Compiles an OTP `relup` file between two releases via `:systools.make_relup/4`.

  Expects that every upgraded application already has a valid `<app>.appup` in
  its new `lib/<app>-<new_vsn>/ebin/` directory (written by `Cure.Release.Appup`).
  """

  alias Cure.Release.Snapshot

  @doc """
  Generate `releases/<new_vsn>/relup` from `old_snap` to `new_snap`.

  Returns `{:ok, relup_path, relup_term}` on success, or
  `{:error, {:upgrade_relup_failed, map()}}` on failure.
  """
  @spec generate(Snapshot.t(), Snapshot.t(), keyword()) ::
          {:ok, Path.t(), term()} | {:error, term()}
  def generate(%Snapshot{} = old_snap, %Snapshot{} = new_snap, opts \\ []) do
    _ = Application.ensure_all_started(:sasl)

    new_rel_base = String.replace_suffix(new_snap.rel_path, ".rel", "") |> String.to_charlist()
    old_rel_base = String.replace_suffix(old_snap.rel_path, ".rel", "") |> String.to_charlist()
    out_dir = Path.dirname(new_snap.rel_path)

    paths = collect_ebin_paths(old_snap, new_snap)

    systools_opts = [
      {:path, paths},
      {:outdir, String.to_charlist(out_dir)},
      :silent,
      :no_warn_sasl
    ]

    up_from = [old_rel_base]
    down_to = if Keyword.get(opts, :downgrade, true), do: [old_rel_base], else: []

    case :systools.make_relup(new_rel_base, up_from, down_to, systools_opts) do
      :ok ->
        read_generated_relup(out_dir)

      {:ok, relup_term, _mod, _warnings} ->
        relup_path = Path.join(out_dir, "relup")

        if File.regular?(relup_path) do
          {:ok, relup_path, relup_term}
        else
          write_relup_term(relup_path, relup_term)
        end

      {:error, module, reason} ->
        msg = format_systools_error(module, reason)

        {:error,
         {:upgrade_relup_failed,
          %{
            message: "`:systools.make_relup/4` failed: #{msg}",
            systools_module: module,
            reason: reason
          }}}

      other ->
        {:error,
         {:upgrade_relup_failed,
          %{message: "Unexpected return from `:systools.make_relup/4`: #{inspect(other)}"}}}
    end
  end

  @doc """
  Optionally create an OTP release tarball (`<name>-<vsn>.tar.gz`) using
  `:systools.make_tar/2`.
  """
  @spec make_tar(Snapshot.t(), keyword()) :: {:ok, Path.t()} | {:error, term()}
  def make_tar(%Snapshot{} = snap, _opts \\ []) do
    _ = Application.ensure_all_started(:sasl)

    rel_base = String.replace_suffix(snap.rel_path, ".rel", "") |> String.to_charlist()
    out_dir = Path.dirname(snap.rel_path)

    paths =
      snap.release_dir
      |> Path.join("lib/*/ebin")
      |> Path.wildcard()
      |> Enum.map(&String.to_charlist/1)

    tar_opts = [
      {:path, paths},
      {:outdir, String.to_charlist(out_dir)},
      :silent
    ]

    case :systools.make_tar(rel_base, tar_opts) do
      :ok ->
        {:ok, Path.join(out_dir, "#{snap.name}.tar.gz")}

      {:ok, _mod, _warnings} ->
        {:ok, Path.join(out_dir, "#{snap.name}.tar.gz")}

      {:error, module, reason} ->
        {:error,
         {:upgrade_relup_failed,
          %{message: "`:systools.make_tar/2` failed: #{format_systools_error(module, reason)}"}}}
    end
  end

  # -- Helpers ---------------------------------------------------------------

  defp collect_ebin_paths(old_snap, new_snap) do
    dirs = [old_snap.release_dir, new_snap.release_dir] |> Enum.uniq()

    dirs
    |> Enum.flat_map(fn dir ->
      dir |> Path.join("lib/*/ebin") |> Path.wildcard()
    end)
    |> Enum.uniq()
    |> Enum.map(&String.to_charlist/1)
  end

  defp read_generated_relup(out_dir) do
    relup_path = Path.join(out_dir, "relup")

    case :file.consult(String.to_charlist(relup_path)) do
      {:ok, [relup_term]} ->
        {:ok, relup_path, relup_term}

      {:error, reason} ->
        {:error,
         {:upgrade_relup_failed,
          %{message: "Generated `relup` at `#{relup_path}` could not be consulted: #{inspect(reason)}"}}}
    end
  end

  defp write_relup_term(relup_path, relup_term) do
    contents = :io_lib.format(~c"~p.~n", [relup_term]) |> IO.iodata_to_binary()

    case File.write(relup_path, contents) do
      :ok -> {:ok, relup_path, relup_term}
      {:error, reason} -> {:error, {:upgrade_relup_failed, %{message: inspect(reason)}}}
    end
  end

  defp format_systools_error(module, reason) do
    if function_exported?(module, :format_error, 1) do
      module.format_error(reason) |> IO.iodata_to_binary() |> String.trim()
    else
      inspect(reason)
    end
  end
end
