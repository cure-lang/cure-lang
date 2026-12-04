defmodule Cure.Audit.TrustAnnotations do
  @moduledoc false

  alias Cure.Audit.{Ledger, Refs, TrustClosure, Trusted}
  alias Cure.Compiler.{Lexer, Parser}
  alias Cure.Compiler.Parser.{FixityScan, FixityTable}
  alias Cure.Elab.{Name, SourceMetadata}

  @doc false
  def collect(env, ast, opts \\ []) do
    externs =
      env
      |> reachable(Ledger.roots(env), %{})
      |> Enum.flat_map(fn name ->
        case Map.get(env.defs, name) do
          %{body: {:extern, mfa}} ->
            if requires_contract?(Name.owner(name)), do: [{name, mfa}], else: []

          _ ->
            []
        end
      end)
      |> Enum.sort()

    owners = Enum.group_by(externs, fn {name, _} -> Name.owner(name) end, &elem(&1, 0))

    with {:ok, sources} <- source_asts(owners, env.module_owner, ast, Keyword.get(opts, :source_paths, %{})) do
      rows =
        Enum.map(externs, fn {name, mfa} ->
          declarations =
            sources
            |> Map.fetch!(Name.owner(name))
            |> Trusted.nodes()
            |> Enum.filter(fn
              {:function_def, meta, _} ->
                Keyword.get(meta, :name) == Name.overload_base(name) and
                  Keyword.get(meta, :extern) == mfa

              _ ->
                false
            end)

          # Every binding has its own attached doc. Two same-name declarations
          # must not lend an annotation to each other, even for the same MFA.
          contracts =
            Enum.map(declarations, fn {:function_def, meta, _} ->
              contract(Keyword.get(meta, :doc, ""), mfa)
            end)

          %{
            via: name,
            mfa: mfa,
            trust: if(contracts != [] and Enum.all?(contracts), do: Enum.join(contracts, "\n\n"), else: nil)
          }
        end)

      {:ok, rows}
    end
  end

  @doc false
  def violations(module, annotations) do
    for %{via: name, trust: nil} <- annotations do
      %{
        module: module,
        rule: :t2_undeclared_boundary,
        detail: "#{Name.overload_base(name)} has no valid attached `## Trust:` block for its target"
      }
    end
  end

  @doc false
  def contract(doc, {mod, fun, arity}) when is_binary(doc) do
    # Parser strips the lexical ## prefix; markers inside ordinary source
    # strings never arrive here. A fenced example in a doc is not a contract.
    {lines, _fence} =
      doc
      |> String.split("\n")
      |> Enum.reduce({[], nil}, fn line, {lines, fence} ->
        trimmed = String.trim_leading(line)

        cond do
          fence == nil and (String.starts_with?(trimmed, "```") or String.starts_with?(trimmed, "~~~")) ->
            {lines, binary_part(trimmed, 0, 3)}

          fence != nil and String.starts_with?(trimmed, fence) ->
            {lines, nil}

          fence != nil ->
            {lines, fence}

          true ->
            {lines ++ [line], fence}
        end
      end)

    text = Enum.join(lines, "\n")

    with [_, trust] <- Regex.run(~r/(?:\A|\n)\s*Trust:\s*(\S[\s\S]*)\z/, text),
         target = Regex.escape("#{mod}.#{fun}/#{arity}"),
         true <- Regex.match?(Regex.compile!("(?<![\\w.])(:?" <> target <> ")(?![\\w/])"), trust),
         explanation <- Regex.replace(Regex.compile!(":?" <> target), trust, ""),
         true <- Regex.match?(~r/[A-Za-z]{2}/, explanation) do
      String.trim(trust)
    else
      _ -> nil
    end
  end

  def contract(_doc, _mfa), do: nil

  defp source_asts(owners, own, ast, paths) do
    Enum.reduce_while(owners, {:ok, %{own => ast}}, fn
      {^own, _names}, acc ->
        {:cont, acc}

      {owner, names}, {:ok, sources} ->
        with {:ok, path} <- annotation_source(owner, names, paths),
             {:ok, source} <- File.read(path),
             {:ok, ^owner} <- {:ok, FixityScan.harvest_source(source, path, FixityTable.new()).module},
             {:ok, tokens} <- Lexer.tokenize(source, file: path, emit_events: false),
             {:ok, imported} <- Parser.parse(tokens, file: path, emit_events: false) do
          {:cont, {:ok, Map.put(sources, owner, imported)}}
        else
          {:error, reason} -> {:halt, {:error, {:trust_annotation_source_unavailable, owner, reason}}}
          {:ok, actual} -> {:halt, {:error, {:trust_annotation_source_identity_mismatch, owner, actual}}}
        end
    end)
  end

  defp annotation_source("Trusted." <> _ = owner, _names, paths), do: TrustClosure.source_path(owner, paths)

  defp annotation_source(owner, names, paths) do
    path =
      Enum.find_value(names, fn name ->
        case SourceMetadata.declaration_span(name) do
          %{path: path} when is_binary(path) ->
            case File.read(path) do
              {:ok, source} ->
                if FixityScan.harvest_source(source, path, FixityTable.new()).module == owner, do: path

              _ ->
                nil
            end

          _ ->
            nil
        end
      end)

    if path, do: {:ok, path}, else: TrustClosure.source_path(owner, paths)
  end

  defp reachable(_env, [], seen), do: Map.keys(seen)

  defp reachable(env, [name | rest], seen) do
    if Map.has_key?(seen, name) do
      reachable(env, rest, seen)
    else
      refs =
        case Map.get(env.defs, name) do
          nil -> []
          definition -> Refs.globals(definition.type) ++ Refs.globals(definition.body)
        end

      reachable(env, refs ++ rest, Map.put(seen, name, true))
    end
  end

  # Std externs are inherited foundational assumptions, already included in the
  # semantic ledger. Every additional boundary reached through a user module
  # needs its own contract, just like an extern declared directly in Trusted.
  defp requires_contract?("Std." <> _), do: false
  defp requires_contract?(_), do: true
end
