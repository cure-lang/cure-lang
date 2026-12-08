defmodule Cure.Audit.TrustTypes do
  @moduledoc false

  alias Cure.Audit.Trusted
  alias Cure.Core.{Context, Normalise}
  alias Cure.Elab.{Env, Name, SourceMetadata}
  alias Cure.MetaAST.Metadata

  @doc false
  def check(env, ast, opts \\ []) do
    ctx = Context.empty(Env.to_core(env))
    fuel = Keyword.get(opts, :normalization_fuel, 10_000)
    authored = for {:function_def, meta, body} <- Trusted.nodes(ast), do: {meta, body}
    equations = env.equations |> Map.values() |> List.flatten() |> MapSet.new(& &1.theorem)

    env.defs
    |> Enum.filter(fn {name, definition} ->
      Name.owner(name) == env.module_owner and not Map.get(definition, :typealias, false) and
        not is_nil(definition.body) and not MapSet.member?(equations, name)
    end)
    |> Enum.sort_by(&elem(&1, 0))
    |> Enum.reduce_while({:ok, []}, fn {name, definition}, {:ok, acc} ->
      case Normalise.nf(ctx, definition.type, fuel: fuel) do
        :fuel_exhausted ->
          {:halt, {:error, {:trust_type_normalization_exhausted, name}}}

        type ->
          result = result_type(type, length(definition.quantities || []))
          authored_fn = authored_function(authored, name)

          violations =
            proof_claim(env, name, result) ++
              carrier_surface(env, name, definition, result, authored_fn, ctx, fuel)

          {:cont, {:ok, acc ++ violations}}
      end
    end)
  end

  defp result_type({:pi, _, _, codomain}, remaining) when remaining > 0,
    do: result_type(codomain, remaining - 1)

  defp result_type(type, _remaining), do: type

  defp proof_claim(env, name, result) do
    if mentions_family?(result, Map.get(env.builtins, :eq)) or
         mentions_family?(result, :"Std.Equivalent#TypeEquivalent") do
      [violation(env, :t3_proof_claim, "#{Name.overload_base(name)} claims an `Equivalent(...)` result")]
    else
      []
    end
  end

  defp mentions_family?({:data, family, _, _}, family) when not is_nil(family), do: true

  defp mentions_family?(term, family) when is_tuple(term),
    do: term |> Tuple.to_list() |> Enum.any?(&mentions_family?(&1, family))

  defp mentions_family?(term, family) when is_list(term),
    do: Enum.any?(term, &mentions_family?(&1, family))

  defp mentions_family?(_term, _family), do: false

  defp carrier_surface(env, name, definition, result, authored, ctx, fuel) do
    local? =
      match?({meta, _} when is_list(meta), authored) and
        Keyword.get(elem(authored, 0), :visibility, :public) != :public

    cond do
      local? or carrier(result) == nil ->
        []

      result == {:binary_type} and binary_pass_through?(env, definition, authored, ctx, fuel) ->
        []

      true ->
        [violation(env, :t1_untotal_surface, "#{Name.overload_base(name)} returns bare #{carrier(result)}")]
    end
  end

  defp carrier({:binary_type}), do: "Binary"
  defp carrier({:data, :"Std.Tuple#Tuple", [], []}), do: "Tuple"
  defp carrier(_type), do: nil

  # The source body must be one call, and that exact checked callee must be an
  # extern. Matching a bare source name alone confuses overloads and shadows.
  defp binary_pass_through?(env, definition, {_meta, [source_body]}, ctx, fuel) do
    with {:function_call, _, _} <- source_body,
         {:global, callee} <- definition.body |> strip_lambdas() |> application_head(),
         %{body: {:extern, _}, type: type, quantities: quantities} <- Map.get(env.defs, callee),
         normalized when normalized != :fuel_exhausted <- Normalise.nf(ctx, type, fuel: fuel) do
      result_type(normalized, length(quantities || [])) == {:binary_type}
    else
      _ -> false
    end
  end

  defp binary_pass_through?(_env, _definition, _authored, _ctx, _fuel), do: false

  defp strip_lambdas({:lam, _, _, body}), do: strip_lambdas(body)
  defp strip_lambdas(body), do: body
  defp application_head({:app, function, _arg}), do: application_head(function)
  defp application_head(head), do: head

  defp authored_function(authored, name) do
    candidates = Enum.filter(authored, fn {meta, _} -> Keyword.get(meta, :name) == Name.overload_base(name) end)
    span = SourceMetadata.declaration_span(name)

    matched =
      if span do
        Enum.find(candidates, fn {meta, _} ->
          case Metadata.source_info(meta) do
            %{whole: ^span} -> true
            _ -> false
          end
        end)
      end

    # When generated/legacy metadata does not identify an overload, visibility
    # defaults to public. A private overload must never exempt a public sibling.
    case {matched, candidates, Name.overload_member?(name)} do
      {nil, [only], false} -> only
      _ -> matched
    end
  end

  defp violation(env, rule, detail), do: %{module: env.module_owner, rule: rule, detail: detail}
end
