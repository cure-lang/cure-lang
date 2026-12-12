defmodule Cure.Project.Proof do
  @moduledoc """
  Proof-certificate collection, serialization, and offline verification
  for Cure packages (v0.32.0).

  A `.cureproof` artifact embeds the type-checker's proof certificates
  into the published tarball so consumers can re-verify the publisher's
  claims offline without re-running the full SMT solver from scratch.

  ## File format

      "CUREPROOF\\0" <> <<0x01>> <> gzip(term_to_binary(certificates))

  where `certificates` is a list of `%{module, kind, statement, witness}`
  maps (see `t:certificate/0`).

  ## Certificate kinds

    * `:equality`   -- an `Eq(T, a, b)` proof checked by definitional
      equality; the witness is `:cure_refl` or an equivalent term.
    * `:smt`        -- an SMT-discharged obligation; the witness is the
      serialized Z3 model that satisfies the negation of the goal.
    * `:totality`   -- a structural-decrease argument; the witness is
      the SCC map and the decreasing parameter index.
  """

  @magic "CUREPROOF\0"
  @vsn <<0x01>>

  @type kind :: :equality | :smt | :totality | :release_receipt | :kernel_proof

  @type certificate :: %{
          module: String.t(),
          kind: kind(),
          statement: term(),
          witness: term()
        }

  @ets_table :cure_proof_certs

  # -- Collection ----------------------------------------------------------------

  @doc """
  Check every `.cure` source of the project at `root` through the canonical
  module pipeline and export kernel-replayable `:kernel_proof` certificates for
  every `proof` container in the project.

  Discovery honours the project's own `Cure.toml`: `source_paths` (default
  `["lib"]`) plus `proof_paths` (default `["proofs"]`) plus any legacy
  `lib/**/*_proof.cure` still awaiting `cure migrate --proofs`. Every one of
  those roots is passed to the type-checker as a `source_root`, so a proof
  module in `proofs/` that `use`s a module in `lib/` (or vice versa) resolves.

  Before this was project-aware it globbed a hardcoded `root/lib/**/*.cure`,
  so a project declaring `source_paths = ["src"]` collected zero proofs and
  emitted an empty `.cureproof` without complaining.

  Returns `{:ok, [certificate()]}` on success, or `{:error, reason}` when
  type-checking fails. Compile errors are never silently suppressed.
  """
  @spec collect(String.t()) :: {:ok, [certificate()]} | {:error, term()}
  def collect(root \\ ".") when is_binary(root) do
    project = load_project(root)
    source_roots = Cure.Project.compile_roots(project)

    cure_files =
      project
      |> Cure.Project.source_files()
      |> Kernel.++(Cure.Project.legacy_proof_files(project))
      |> Enum.map(&Path.expand/1)
      |> Enum.uniq()
      |> Enum.sort()

    reset_ets()

    if cure_files == [] do
      {:ok, []}
    else
      result =
        Enum.reduce_while(cure_files, :ok, fn file, :ok ->
          abs_file = Path.expand(file)
          source = File.read!(abs_file)

          with {:ok, ast} <-
                 Cure.Compiler.parse_source(source, file: abs_file, source_roots: source_roots),
               {:ok, %Cure.Elab.Env{} = env} <-
                 Cure.Compiler.check_source(source, file: abs_file, source_roots: source_roots) do
            if proof_container_ast?(ast) do
              case build_kernel_certificate(ast, env) do
                {:ok, cert} -> deposit(cert)
                :skip -> :ok
              end
            end

            {:cont, :ok}
          else
            {:error, reason} ->
              {:halt, {:error, {file, reason}}}
          end
        end)

      case result do
        :ok ->
          {:ok, drain_ets()}

        {:error, _reason} = error ->
          _ = drain_ets()
          error
      end
    end
  end

  # A missing or unreadable `Cure.toml` falls back to the defaults
  # (`source_paths = ["lib"]`, `proof_paths = ["proofs"]`) rather than
  # aborting: `cure verify` is documented to work on a bare directory of
  # sources, and a project-less tree must still collect what it can. The root is
  # normalised to an absolute path so `source_files/1` and
  # `legacy_proof_files/1` glob the directory the caller meant regardless of
  # cwd.
  defp load_project(root) do
    abs_root = Path.expand(root)

    case Cure.Project.load(abs_root) do
      {:ok, %Cure.Project{} = project} -> project
      _ -> %Cure.Project{root: abs_root}
    end
  end

  defp build_kernel_certificate(ast, %Cure.Elab.Env{} = env) do
    case container_module_name(ast) do
      nil ->
        :skip

      module_name ->
        theorems =
          env.defs
          |> Enum.filter(fn {name, def_entry} ->
            Cure.Elab.Name.owner(name) == module_name and
              is_map(def_entry) and
              def_entry.body != nil and
              not match?({:extern, _}, def_entry.body) and
              not Cure.Elab.Erase.has_hole?(def_entry.body)
          end)
          |> Enum.sort_by(&elem(&1, 0))
          |> Enum.map(fn {name, def_entry} ->
            %{name: name, type: def_entry.type}
          end)

        if theorems == [] do
          :skip
        else
          {:ok,
           %{
             module: module_name,
             kind: :kernel_proof,
             statement: %{
               module: module_name,
               theorems: theorems
             },
             witness: %{
               schema: 1,
               env: Cure.Elab.Env.to_core(env)
             }
           }}
        end
    end
  end

  defp container_module_name({:container, meta, _children}) when is_list(meta) do
    case Keyword.get(meta, :name) do
      name when is_binary(name) -> name
      name when is_atom(name) and not is_nil(name) -> Atom.to_string(name)
      _ -> nil
    end
  end

  defp container_module_name({:block, _meta, children}) when is_list(children) do
    Enum.find_value(children, &container_module_name/1)
  end

  defp container_module_name(_), do: nil

  defp proof_container_ast?({:container, meta, _children}) when is_list(meta),
    do: Keyword.get(meta, :container_type) == :proof

  defp proof_container_ast?({:block, _meta, children}) when is_list(children),
    do: Enum.any?(children, &proof_container_ast?/1)

  defp proof_container_ast?(_), do: false

  # -- Serialization -------------------------------------------------------------

  @doc """
  Serialize a list of certificates to the `.cureproof` binary format.
  """
  @spec serialize([certificate()]) :: binary()
  def serialize(certificates) when is_list(certificates) do
    body = :zlib.gzip(:erlang.term_to_binary(certificates))
    @magic <> @vsn <> body
  end

  @doc """
  Deserialize a `.cureproof` binary.

  Returns `{:ok, [certificate()]}` or `{:error, :E067}` on schema
  mismatch, `{:error, :corrupt}` on malformed data.
  """
  @spec deserialize(binary()) :: {:ok, [certificate()]} | {:error, :E067 | :corrupt}
  def deserialize(<<@magic, version::binary-size(1), rest::binary>>) do
    if version == @vsn do
      try do
        payload = :zlib.gunzip(rest)

        certs =
          try do
            :erlang.binary_to_term(payload, [:safe])
          rescue
            ArgumentError ->
              # Kernel proof certificates carry user-authored Core atom keys
              # (e.g. :"MlKem.NttProof#forward_seven") that may not yet be
              # interned in a fresh consumer VM, analogous to `.curei`
              # compiler interfaces. Every decoded term is validated structurally
              # below and re-checked by `Cure.Core.Kernel.check_def/2`.
              :erlang.binary_to_term(payload)
          end

        if valid_certificate_list?(certs) do
          {:ok, certs}
        else
          {:error, :corrupt}
        end
      rescue
        _ -> {:error, :corrupt}
      end
    else
      {:error, :E067}
    end
  end

  def deserialize(_), do: {:error, :corrupt}

  defp valid_certificate_list?(certs) when is_list(certs) do
    Enum.all?(certs, fn
      %{module: mod, kind: kind, statement: _, witness: _}
      when is_binary(mod) and is_atom(kind) ->
        true

      _ ->
        false
    end)
  end

  defp valid_certificate_list?(_), do: false

  @doc """
  Build a release-bound `.cureproof` receipt binding a release's name,
  version, and every emitted `.beam` artifact under `release_dir/lib/*/ebin/*.beam`
  to SHA-256 digests and a canonical receipt hash.
  """
  @spec build_release_receipt(String.t() | atom(), String.t(), String.t()) :: certificate()
  def build_release_receipt(release_name, release_vsn, release_dir) when is_binary(release_dir) do
    name_str = to_string(release_name)
    vsn_str = to_string(release_vsn)

    beam_digests =
      release_dir
      |> Path.join("lib/*/ebin/*.beam")
      |> Path.wildcard()
      |> Enum.sort()
      |> Map.new(fn path ->
        rel = Path.relative_to(path, release_dir)
        {rel, sha256_file(path)}
      end)

    receipt_sha256 = compute_receipt_sha256(name_str, vsn_str, beam_digests)

    %{
      module: name_str,
      kind: :release_receipt,
      statement: %{
        release: name_str,
        vsn: vsn_str,
        beam_digests: beam_digests
      },
      witness: %{
        schema: 1,
        beam_count: map_size(beam_digests),
        receipt_sha256: receipt_sha256
      }
    }
  end

  @doc false
  @spec compute_receipt_sha256(String.t(), String.t(), %{optional(String.t()) => String.t()}) :: String.t()
  def compute_receipt_sha256(release_name, release_vsn, beam_digests) when is_map(beam_digests) do
    payload = {release_name, release_vsn, Enum.sort(beam_digests)}
    :crypto.hash(:sha256, :erlang.term_to_binary(payload)) |> Base.encode16(case: :lower)
  end

  @doc false
  @spec sha256_file(String.t()) :: String.t()
  def sha256_file(path) do
    :crypto.hash(:sha256, File.read!(path)) |> Base.encode16(case: :lower)
  end

  # -- Verification --------------------------------------------------------------

  @doc """
  Verify a list of certificates offline.

  Returns `{:ok, count}` where `count` is the number of certificates
  verified, or `{:error, [{module, statement, reason}]}` listing every
  failing certificate.
  """
  @spec verify([certificate()], keyword()) :: {:ok, non_neg_integer()} | {:error, list()}
  def verify(certificates, opts \\ []) when is_list(certificates) and is_list(opts) do
    failures =
      Enum.flat_map(certificates, fn cert ->
        case Cure.Project.Proof.Verifier.verify_one(cert, opts) do
          :ok -> []
          {:error, reason} -> [{cert.module, cert.statement, reason}]
        end
      end)

    case failures do
      [] -> {:ok, length(certificates)}
      _ -> {:error, failures}
    end
  end

  # -- ETS helpers ---------------------------------------------------------------

  @doc false
  # Called by the proof collector to deposit a certificate without clobbering
  # previously collected entries.
  @spec deposit(certificate()) :: true
  def deposit(cert) do
    ensure_ets()
    :ets.insert(@ets_table, {make_ref(), cert})
  end

  defp ensure_ets do
    case :ets.info(@ets_table) do
      :undefined ->
        :ets.new(@ets_table, [:named_table, :public, :bag])

      _ ->
        @ets_table
    end
  end

  defp reset_ets do
    ensure_ets()
    :ets.delete_all_objects(@ets_table)
  end

  defp drain_ets do
    certs =
      @ets_table
      |> :ets.tab2list()
      |> Enum.map(fn {_ref, cert} -> cert end)

    :ets.delete_all_objects(@ets_table)
    certs
  end
end
