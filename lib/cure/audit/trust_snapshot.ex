defmodule Cure.Audit.TrustSnapshot do
  @moduledoc false

  alias Cure.Audit.Format
  alias Cure.Core.{Context, Normalise, Printer}

  @doc false
  def normalize_signatures(report, env, opts \\ []) do
    ctx = Context.empty(Cure.Elab.Env.to_core(env))
    fuel = Keyword.get(opts, :normalization_fuel, 10_000)

    Enum.reduce_while(report.axioms, {:ok, []}, fn axiom, {:ok, rows} ->
      definition = Map.fetch!(env.defs, axiom.via)

      case Normalise.nf(ctx, definition.type, fuel: fuel) do
        :fuel_exhausted ->
          {:halt, {:error, {:trust_type_normalization_exhausted, axiom.via}}}

        normalized ->
          hash =
            normalized
            |> :erlang.term_to_binary([:deterministic])
            |> then(&:crypto.hash(:sha256, &1))
            |> Base.encode16(case: :lower)

          row = %{axiom | type: print_type(normalized), type_sha256: hash}
          {:cont, {:ok, rows ++ [row]}}
      end
    end)
    |> case do
      {:ok, rows} -> {:ok, %{report | axioms: rows}}
      {:error, _} = error -> error
    end
  end

  defp print_type(type) do
    Printer.print(type)
  rescue
    ArgumentError -> inspect(type, limit: :infinity, printable_limit: :infinity)
  end

  @doc false
  def render(checked) do
    with {:ok, report} <- enrich(checked.report, checked.annotations),
         [] <- report.unaudited,
         [] <- report.unresolved,
         [] <- report.holes do
      {:ok, "TRUST SNAPSHOT v1 — #{checked.module}\n\n" <> Format.render(report, [])}
    else
      {:error, _} = error -> error
      missing -> {:error, {:incomplete_trust_ledger, missing}}
    end
  end

  @doc false
  def enrich(report, annotations) do
    helpers =
      report.axioms
      |> Enum.map(fn %{mfa: {module, _, _}} -> module end)
      |> Enum.filter(fn module ->
        name = Atom.to_string(module)
        String.starts_with?(name, "Elixir.Cure.Trusted.") or String.starts_with?(name, "cure_std_trusted_")
      end)
      |> Enum.uniq()
      |> Enum.sort()

    with {:ok, runtime} <- runtime_identities(helpers) do
      {:ok, %{report | annotations: annotations, runtime: runtime}}
    end
  end

  defp runtime_identities(helpers) do
    Enum.reduce_while(helpers, {:ok, []}, fn module, {:ok, rows} ->
      with {:module, _} <- Code.ensure_loaded(module),
           true <- function_exported?(module, :__cure_trust__, 0),
           %{contract: contract, source_sha256: hash} <- module.__cure_trust__(),
           true <- is_binary(contract) and String.trim(contract) != "",
           true <- is_binary(hash) and Regex.match?(~r/\A[0-9a-f]{64}\z/, hash) do
        {:cont, {:ok, rows ++ [%{module: module, contract: String.trim(contract), source_sha256: hash}]}}
      else
        _ -> {:halt, {:error, {:missing_runtime_trust_identity, module}}}
      end
    end)
  end
end
