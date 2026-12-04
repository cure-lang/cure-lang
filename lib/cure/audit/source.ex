defmodule Cure.Audit.Source do
  @moduledoc """
  Locate a stdlib module's source by its declared `mod` header using the same
  ordered namespace directories as compilation, including bundled releases.

  The filename does not determine the module name — `Std.NonEmpty` lives in
  `non_empty.cure` and `Std.CRDT` in `crdt.cure` — so the header is authoritative.
  """

  @std_dir Path.expand("../../../lib/std", __DIR__)
  alias Cure.Compiler.Parser.{FixityScan, FixityTable}
  alias Cure.Stdlib.Paths

  @doc """
  The absolute stdlib source directory this module was compiled against. Baked
  at compile time, so it points at the real checkout regardless of the caller's
  working directory. The CLI seeds it into `Cure.Stdlib.Paths`' import resolver
  so a module's `use Std.X` imports resolve from any CWD (see the audit CLI).
  """
  @spec std_dir() :: Path.t()
  def std_dir, do: @std_dir

  @doc """
  The stdlib dir the CLI should seed into `Cure.Stdlib.Paths`' import resolver,
  or `nil` when one already resolves.

  Guards on the fully-RESOLVED source dir (`Cure.Stdlib.Paths.source_dir/0`,
  which honors `CURE_HOME`/`CURE_LIB`/bundled/CWD), NOT just the Application-env
  override. Seeding on the narrower check would fire even when a user pointed
  `CURE_HOME` at a different stdlib and — because the seed lands in the resolver's
  first-priority slot — silently outrank it, auditing the wrong code.
  """
  @spec import_seed_dir(Path.t() | nil) :: Path.t() | nil
  def import_seed_dir(resolved \\ Cure.Stdlib.Paths.source_dir()) do
    if is_nil(resolved), do: std_dir(), else: nil
  end

  @doc "The active trusted source directory, or nil when no installation is available."
  @spec trusted_dir() :: Path.t() | nil
  def trusted_dir, do: List.first(Paths.trusted_source_dirs())

  @spec locate(String.t()) ::
          {:ok, Path.t()} | {:error, :not_found | {:duplicate_module_identity, String.t(), [Path.t()]}}
  def locate(module) do
    directories =
      cond do
        String.starts_with?(module, "Trusted.") -> Paths.trusted_source_dirs()
        String.starts_with?(module, "Std.") -> Paths.standard_source_dirs()
        true -> []
      end

    # A configured installation wins as a directory, not by lexical ordering
    # against checkout paths. Multiple declarations in its winning tree fail
    # closed rather than choosing an arbitrary filename.
    Enum.reduce_while(directories, {:error, :not_found}, fn dir, missing ->
      matches =
        dir
        |> Path.join("*.cure")
        |> Path.wildcard()
        |> Enum.sort()
        |> Enum.filter(&(declared_module(&1) == module))

      case matches do
        [] -> {:cont, missing}
        [path] -> {:halt, {:ok, path}}
        paths -> {:halt, {:error, {:duplicate_module_identity, module, paths}}}
      end
    end)
  end

  defp declared_module(path) do
    case File.read(path) do
      {:ok, source} -> FixityScan.harvest_source(source, path, FixityTable.new()).module
      {:error, _reason} -> nil
    end
  end
end
