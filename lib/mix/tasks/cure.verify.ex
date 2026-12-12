defmodule Mix.Tasks.Cure.Verify do
  @moduledoc """
  Verify `.cureproof` artifacts in a package tarball or installed
  dependency directory (v0.32.0).

  ## Usage

      mix cure.verify [path]

  Without a `path`, verifies the current project's own proofs by running
  `cure publish --dry-run` in proof-collect mode and replaying the
  collected certificates.

  With a path to:

    * A `.tar.gz` file -- extracts in memory, locates `*.cureproof`
      entries, deserializes, and calls `Cure.Project.Proof.verify/1`.
    * A directory -- recursively locates `*.cureproof` files, then
      verifies each one.

  ## Flags

    * `--strict` -- enforce strict kernel replay when `.cureproof`
      artifacts are present. When no `.cureproof` artifacts exist,
      verification exits `0`.

  ## Exit codes

    * `0` -- all certificates verified successfully (or no `.cureproof`
      artifact was found).
    * `1` -- at least one verification failure or corrupt/incompatible
      proof artifact.
  """

  use Mix.Task

  alias Cure.CLI.Output

  @shortdoc "Verify .cureproof artifacts in a package tarball or dependency directory"

  @impl Mix.Task
  def run(args) do
    {opts, rest, invalid} =
      OptionParser.parse(args, strict: [strict: :boolean])

    if invalid != [] or length(rest) > 1 do
      usage_error("Usage: mix cure.verify [path] [--strict]")
    end

    strict? = Keyword.get(opts, :strict, false)
    path = List.first(rest)

    Application.ensure_all_started(:cure)

    cond do
      is_nil(path) ->
        verify_current_project(strict?)

      String.ends_with?(path, ".tar.gz") or String.ends_with?(path, ".tgz") ->
        verify_tarball(path, strict?)

      File.dir?(path) ->
        verify_directory(path, strict?)

      true ->
        Output.diagnostic(Cure.Diagnostic.Operational.artifact_error("#{path} is not a .tar.gz file or directory"))

        exit({:shutdown, 1})
    end
  end

  # -- Verification paths -------------------------------------------------------

  # Surface the deprecation notice for proofs still living under `lib/`. The
  # collector discovers them either way, so this is advisory only -- it never
  # fails the run.
  defp warn_legacy_proof_location(root) do
    case Cure.Project.load(root) do
      {:ok, project} ->
        case Cure.Project.legacy_proof_warning(project) do
          nil -> :ok
          message -> Output.info(message)
        end

      _ ->
        :ok
    end
  end

  defp verify_current_project(strict?) do
    root = File.cwd!()
    Output.info("Collecting proofs from #{root}...")
    warn_legacy_proof_location(root)

    case Cure.Project.Proof.collect(root) do
      {:ok, []} ->
        handle_missing(strict?, "(current project)")

      {:ok, certs} ->
        run_verification(certs, "(current project)", strict: strict?)

      {:error, reason} ->
        Output.diagnostic(
          Cure.Diagnostic.Operational.proof_verification_failed(
            "(current project): proof collection failed: #{collection_reason(reason)}"
          )
        )

        exit({:shutdown, 1})
    end
  end

  defp verify_tarball(path, strict?) do
    Output.info("Verifying #{path}...")

    case :erl_tar.extract(String.to_charlist(path), [:compressed, :memory]) do
      {:ok, entries} ->
        proof_entries =
          Enum.filter(entries, fn {name, _bytes} ->
            name
            |> to_string()
            |> String.ends_with?(".cureproof")
          end)

        if proof_entries == [] do
          handle_missing(strict?, path)
        else
          Enum.each(proof_entries, fn {name, bytes} ->
            label = to_string(name)
            verify_bytes(bytes, label, strict: strict?)
          end)
        end

      {:error, reason} ->
        Output.diagnostic(Cure.Diagnostic.Operational.file_read(path, reason))

        exit({:shutdown, 1})
    end
  end

  defp verify_directory(dir, strict?) do
    proof_files = Path.wildcard(Path.join(dir, "**/*.cureproof"))

    if proof_files == [] do
      handle_missing(strict?, dir)
    else
      Enum.each(proof_files, fn file ->
        Output.info("Verifying #{file}...")
        bytes = File.read!(file)
        verify_bytes(bytes, file, strict: strict?, root: dir)
      end)
    end
  end

  defp verify_bytes(bytes, label, opts) do
    case Cure.Project.Proof.deserialize(bytes) do
      {:ok, certs} ->
        run_verification(certs, label, opts)

      {:error, :E067} ->
        Output.diagnostic(
          Cure.Diagnostic.Operational.proof_schema_incompatible(
            "#{label}: update Cure or ask the publisher to re-publish"
          )
        )

        exit({:shutdown, 1})

      {:error, :corrupt} ->
        Output.diagnostic(
          Cure.Diagnostic.Operational.proof_verification_failed("#{label}: proof file is corrupt or truncated")
        )

        exit({:shutdown, 1})
    end
  end

  defp run_verification(certs, label, opts) do
    Output.info("  #{label}: #{length(certs)} certificate(s) found")

    case Cure.Project.Proof.verify(certs, opts) do
      {:ok, count} ->
        Output.info("  #{label}: all #{count} certificate(s) verified")

      {:error, failures} ->
        Output.diagnostic(
          Cure.Diagnostic.Operational.proof_verification_failed("#{label}: #{length(failures)} certificate(s) failed")
        )

        Enum.each(failures, fn {mod, _statement, reason} ->
          Output.diagnostic(
            Cure.Diagnostic.Operational.proof_verification_failed(
              "#{label}: certificate from #{mod} failed: #{verification_reason(reason)}"
            )
          )
        end)

        exit({:shutdown, 1})
    end
  end

  defp handle_missing(_strict?, label) do
    Output.info("cure.verify: no .cureproof artifact found in #{label}; nothing to verify")
  end

  @spec usage_error(String.t()) :: no_return()
  defp usage_error(message), do: Output.usage_error(message)

  defp collection_reason({file, reason}) when is_binary(file) do
    "#{file}: #{collection_error_kind(reason)}"
  end

  defp collection_reason(reason), do: verification_reason(reason)

  defp collection_error_kind({:parse_error, {:missing_module, %{target: {_kind, mod}}}})
       when is_binary(mod),
       do: "missing imported module #{mod}"

  defp collection_error_kind({:parse_error, _}), do: "parse error"
  defp collection_error_kind({:lex_error, _}), do: "lex error"
  defp collection_error_kind({:edition_error, _}), do: "edition error"
  defp collection_error_kind({:type_error, _}), do: "type error"
  defp collection_error_kind(reason) when is_binary(reason), do: reason
  defp collection_error_kind(reason) when is_atom(reason), do: reason |> Atom.to_string() |> String.replace("_", " ")
  defp collection_error_kind(%{__exception__: true} = reason), do: Exception.message(reason)
  defp collection_error_kind(_reason), do: "type-checking failed"

  defp verification_reason(reason) when is_binary(reason), do: reason
  defp verification_reason(reason) when is_atom(reason), do: reason |> Atom.to_string() |> String.replace("_", " ")
  defp verification_reason(%{__exception__: true} = reason), do: Exception.message(reason)
  defp verification_reason(_reason), do: "the certificate witness was rejected"
end
