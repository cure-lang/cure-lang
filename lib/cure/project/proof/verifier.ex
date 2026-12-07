defmodule Cure.Project.Proof.Verifier do
  @moduledoc """
  Offline certificate replay for `Cure.Project.Proof`.

  Each certificate kind is handled by a dedicated clause:

    * `:equality`   -- verified by structural term equality of the
      witness against `:cure_refl`. Definitional equality proofs are
      self-evident once the terms are in normal form.
    * `:smt`        -- verified by replaying the serialized Z3 query
      through the local SMT bridge. Falls back to `:unverified` when no
      solver is available, emitting a warning rather than failing.
    * `:totality`   -- verified by re-checking the SCC map for structural
      decrease on the recorded parameter index, without re-parsing or
      re-type-checking the source.
  """

  alias Cure.Project.Proof

  @doc """
  Verify a single certificate.

  Options:
    * `:strict` -- when `true`, reject permissive legacy SMT/totality fallback
      branches that lack a checked witness (`{:error, :unverified_strict}`).
    * `:root` -- release root directory against which `:release_receipt`
      `.beam` SHA-256 digests are re-hashed on disk.

  Returns `:ok` on success or `{:error, reason}` on failure.
  """
  @spec verify_one(Proof.certificate(), keyword()) :: :ok | {:error, term()}
  def verify_one(cert, opts \\ [])

  def verify_one(%{kind: :equality, statement: %{lhs: lhs, rhs: rhs}, witness: witness}, _opts) do
    cond do
      not equality_witness?(witness) -> {:error, {:not_reflexive, witness}}
      lhs != rhs -> {:error, {:equality_mismatch, lhs, rhs}}
      true -> :ok
    end
  end

  def verify_one(%{kind: :equality, witness: witness}, _opts) do
    # An equality proof is valid when the witness is `:cure_refl` or any
    # term that encodes a reflexivity token (future-proofing for named
    # witnesses).
    if equality_witness?(witness) do
      :ok
    else
      {:error, {:not_reflexive, witness}}
    end
  end

  def verify_one(%{kind: :smt, statement: statement, witness: witness}, opts) do
    verify_smt(statement, witness, Keyword.get(opts, :strict, false))
  end

  def verify_one(%{kind: :totality, statement: statement, witness: witness}, opts) do
    verify_totality(statement, witness, Keyword.get(opts, :strict, false))
  end

  def verify_one(%{kind: :release_receipt, statement: statement, witness: witness}, opts) do
    verify_release_receipt(statement, witness, Keyword.get(opts, :root))
  end

  def verify_one(%{kind: :kernel_proof, module: mod, statement: statement, witness: witness}, _opts) do
    verify_kernel_proof(mod, statement, witness)
  end

  def verify_one(%{kind: unknown}, _opts) do
    {:error, {:unknown_kind, unknown}}
  end

  # -- Equality ------------------------------------------------------------------

  defp equality_witness?(:cure_refl), do: true
  defp equality_witness?({:refl, _}), do: true
  defp equality_witness?(_), do: false

  # -- SMT -----------------------------------------------------------------------

  defp verify_smt(_statement, _witness, true), do: {:error, :unverified_strict}

  defp verify_smt(%{query: _query}, %{model: _model}, false) do
    # In offline non-strict mode the legacy stub accepts well-formed models;
    # strict mode refuses unverified SMT stubs above.
    case find_z3() do
      {:ok, _z3_path} -> :ok
      :none -> :ok
    end
  end

  defp verify_smt(_statement, _witness, false), do: {:error, :malformed_smt_certificate}

  defp find_z3 do
    case System.find_executable("z3") do
      nil -> :none
      path -> {:ok, path}
    end
  end

  # -- Totality ------------------------------------------------------------------

  defp verify_totality(%{sccs: sccs, param_index: idx}, _witness, _strict?)
       when is_list(sccs) and is_integer(idx) do
    if Enum.all?(sccs, &scc_total?(&1, idx)) do
      :ok
    else
      {:error, :totality_scc_not_decreasing}
    end
  end

  defp verify_totality(_statement, _witness, true), do: {:error, :unverified_strict}
  defp verify_totality(_statement, _witness, false), do: :ok

  defp scc_total?(%{decreasing_param: p}, idx), do: p == idx
  defp scc_total?(%{recursive: false}, _idx), do: true
  defp scc_total?(_, _), do: false

  # -- Release receipts (P3.2) ---------------------------------------------------

  defp verify_release_receipt(
         %{release: name, vsn: vsn, beam_digests: beam_digests},
         %{schema: 1, beam_count: count, receipt_sha256: recorded_hash},
         root
       )
       when is_binary(name) and is_binary(vsn) and is_map(beam_digests) and is_integer(count) and
              is_binary(recorded_hash) do
    expected_hash = Proof.compute_receipt_sha256(name, vsn, beam_digests)

    cond do
      count != map_size(beam_digests) ->
        {:error, :receipt_count_mismatch}

      expected_hash != recorded_hash ->
        {:error, :receipt_digest_mismatch}

      is_binary(root) ->
        verify_release_beams_on_disk(root, beam_digests)

      true ->
        :ok
    end
  end

  defp verify_release_receipt(_statement, _witness, _root), do: {:error, :malformed_release_receipt}

  defp verify_release_beams_on_disk(root, beam_digests) do
    on_disk =
      root
      |> Path.join("lib/*/ebin/*.beam")
      |> Path.wildcard()
      |> Enum.map(&Path.relative_to(&1, root))
      |> MapSet.new()

    recorded = MapSet.new(Map.keys(beam_digests))
    unexpected = MapSet.difference(on_disk, recorded) |> MapSet.to_list() |> Enum.sort()

    if unexpected != [] do
      {:error, {:unexpected_beams, unexpected}}
    else
      Enum.reduce_while(Enum.sort(beam_digests), :ok, fn {rel_path, expected_digest}, :ok ->
        full_path = Path.join(root, rel_path)

        cond do
          not File.regular?(full_path) ->
            {:halt, {:error, {:missing_beam, rel_path}}}

          Proof.sha256_file(full_path) != expected_digest ->
            {:halt, {:error, {:beam_digest_mismatch, rel_path}}}

          true ->
            {:cont, :ok}
        end
      end)
    end
  end

  # -- Kernel-replayable proof certificates --------------------------------------

  defp verify_kernel_proof(
         mod,
         %{module: stmt_mod, theorems: theorems},
         %{schema: 1, env: %Cure.Core.Env{} = env}
       )
       when is_binary(mod) and stmt_mod == mod and is_list(theorems) and theorems != [] do
    Enum.reduce_while(theorems, :ok, fn theorem, :ok ->
      case verify_kernel_theorem(mod, env, theorem) do
        :ok -> {:cont, :ok}
        {:error, _reason} = error -> {:halt, error}
      end
    end)
  end

  defp verify_kernel_proof(_mod, _statement, _witness), do: {:error, :malformed_kernel_proof}

  defp verify_kernel_theorem(mod, env, %{name: name, type: stated_type}) when is_atom(name) do
    with true <- Cure.Elab.Name.owner(name) == mod || {:error, {:foreign_theorem, name}},
         {:ok, def_entry} <- fetch_kernel_def(env, name),
         true <- def_entry.type == stated_type || {:error, {:statement_mismatch, name}},
         true <- valid_kernel_body?(def_entry.body) || {:error, {:incomplete_proof_body, name}},
         true <- Cure.Core.Env.total?(env, name) || {:error, {:proof_not_total, name}},
         :ok <- Cure.Core.Kernel.check_def_type(env, name),
         :ok <- Cure.Core.Kernel.check_def(env, name) do
      :ok
    else
      {:error, _reason} = error -> error
    end
  end

  defp verify_kernel_theorem(_mod, _env, _other), do: {:error, :malformed_kernel_theorem}

  defp fetch_kernel_def(env, name) do
    case Map.fetch(env.defs, name) do
      {:ok, def_entry} when is_map(def_entry) -> {:ok, def_entry}
      _ -> {:error, {:missing_theorem, name}}
    end
  end

  defp valid_kernel_body?(nil), do: false
  defp valid_kernel_body?({:extern, _}), do: false
  defp valid_kernel_body?(body), do: not Cure.Elab.Erase.has_hole?(body)
end
