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
        true -> project_source_dirs()
      end

    locate_in(directories, module)
  end

  @doc """
  Locate a module's source inside an explicit list of directories.

  Exposed so callers that already know the tree they mean (the audit CLI, when
  the operator passes `--path`) can reuse the same header-authoritative matching
  and the same fail-closed duplicate detection as `locate/1`.
  """
  @spec locate_in([Path.t()], String.t()) ::
          {:ok, Path.t()} | {:error, :not_found | {:duplicate_module_identity, String.t(), [Path.t()]}}
  def locate_in(directories, module) do
    cwd = Path.expand(".")

    # A configured installation wins as a directory, not by lexical ordering
    # against checkout paths. Multiple declarations in its winning tree fail
    # closed rather than choosing an arbitrary filename.
    Enum.reduce_while(directories, {:error, :not_found}, fn dir, missing ->
      matches =
        dir
        |> cure_files_under(cwd)
        |> Enum.filter(&(declared_module(&1) == module))

      case matches do
        [] -> {:cont, missing}
        [path] -> {:halt, {:ok, path}}
        paths -> {:halt, {:error, {:duplicate_module_identity, module, paths}}}
      end
    end)
  end

  defp cure_files_under(dir, cwd) do
    expanded = Path.expand(dir)

    paths =
      dir
      |> Path.join("**/*.cure")
      |> Path.wildcard()
      |> Enum.sort()

    if expanded == cwd do
      Enum.reject(paths, &ignored_cwd_subdir?(&1, cwd))
    else
      paths
    end
  end

  defp ignored_cwd_subdir?(path, cwd) do
    case Path.split(Path.relative_to(Path.expand(path), cwd)) do
      [top | _] when top in ["_build", "deps"] -> true
      _ -> false
    end
  end

  @doc """
  Candidate source directories for a PROJECT-local module (neither `Std.` nor
  `Trusted.`).

  An explicit `:project_source_dir` (set from `cure audit trust --path`) wins.
  Otherwise the conventional project layout is probed: `lib/`, `src/` and
  `proofs/` under the working directory, then the working directory itself.
  `proofs/` is included because proof modules are ordinary importable modules
  declaring `mod` containers; omitting it made `cure audit trust` degrade to
  `:not_found` for every module that moved there. Only existing directories are
  returned, so a project with none of them simply yields `[]` and `locate/1`
  degrades to `:not_found` exactly as before.
  """
  @spec project_source_dirs() :: [Path.t()]
  def project_source_dirs do
    case Application.get_env(:cure, :project_source_dir) do
      dir when is_binary(dir) ->
        [dir]

      _ ->
        configured =
          case Cure.Project.load(".") do
            {:ok, %Cure.Project{} = project} -> Cure.Project.compile_roots(project)
            _ -> []
          end

        (configured ++ ["lib", "src", "proofs", "."])
        |> Enum.map(&Path.expand/1)
        |> Enum.uniq()
        |> Enum.filter(&File.dir?/1)
    end
  end

  @header_cache_table :cure_fixity_harvest_cache

  defp declared_module(path) do
    case File.read(path) do
      {:ok, source} ->
        key = {:audit_declared_module, :erlang.md5(source)}

        case lookup_header_cache(key) do
          {:ok, cached} ->
            cached

          :miss ->
            module = FixityScan.harvest_source(source, path, FixityTable.new()).module
            store_header_cache(key, module)
            module
        end

      {:error, _reason} ->
        nil
    end
  end

  defp lookup_header_cache(key) do
    case :ets.whereis(@header_cache_table) do
      :undefined ->
        case Process.get({__MODULE__, key}, :miss) do
          :miss -> :miss
          cached -> {:ok, cached}
        end

      tid ->
        case :ets.lookup(tid, key) do
          [{^key, cached}] -> {:ok, cached}
          [] -> :miss
        end
    end
  end

  defp store_header_cache(key, value) do
    case :ets.whereis(@header_cache_table) do
      :undefined -> Process.put({__MODULE__, key}, value)
      tid -> :ets.insert(tid, {key, value})
    end
  end
end
