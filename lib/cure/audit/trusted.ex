defmodule Cure.Audit.Trusted do
  @moduledoc """
  Fail-closed checks for the annotated, unproved `Trusted.*` library.

  Source metadata owns visibility and attached Trust documentation; the checked
  Core environment owns types, aliases, expanded declarations and externs.
  `snapshot/2` returns a deterministic baseline but never writes one.
  """

  alias Cure.Audit.{Ledger, TrustAnnotations, TrustClosure, TrustSnapshot, TrustTypes}
  alias Cure.Compiler.{Lexer, Parser}
  alias Cure.Elab.Program

  @type violation :: %{module: String.t(), rule: atom(), detail: String.t()}

  @doc "Check a checkout's trusted tree, optionally comparing reviewed snapshots."
  @spec check(Path.t(), keyword()) :: %{violations: [violation()], modules: [String.t()]}
  def check(root \\ File.cwd!(), opts \\ []) do
    check_dir(Path.join(root, "lib/trusted"), opts)
  end

  @doc "Check an explicitly resolved trusted source directory; an empty tree fails."
  @spec check_dir(Path.t() | nil, keyword()) :: %{violations: [violation()], modules: [String.t()]}
  def check_dir(dir, opts \\ [])

  def check_dir(nil, _opts), do: empty_tree()

  def check_dir(dir, opts) do
    paths = dir |> Path.join("**/*.cure") |> Path.wildcard() |> Enum.sort()

    if paths == [] do
      empty_tree()
    else
      inspect_opts = Keyword.put_new(opts, :source_roots, [dir, Path.dirname(dir)])
      results = Enum.map(paths, &inspect_source(&1, inspect_opts))
      modules = for {:ok, checked} <- results, do: checked.module

      violations =
        Enum.flat_map(results, fn
          {:ok, checked} ->
            checked.violations ++ snapshot_violations(checked, opts)

          {:error, path, reason} ->
            [unreadable(path, reason)]
        end) ++
          duplicate_modules(modules)

      %{
        violations: Enum.sort_by(violations, &{&1.module, &1.rule, &1.detail}),
        modules: Enum.sort(modules)
      }
    end
  end

  @doc "Every trusted source under an explicit checkout root, sorted."
  @spec trusted_sources(Path.t()) :: [Path.t()]
  def trusted_sources(root \\ File.cwd!()) do
    root |> Path.join("lib/trusted/**/*.cure") |> Path.wildcard() |> Enum.sort()
  end

  @doc "The lexically declared Trusted module, never a header inside a string or doc fence."
  @spec module_name(Path.t()) :: String.t() | nil
  def module_name(path) do
    with {:ok, source} <- File.read(path),
         {:ok, ast} <- parse(source, path),
         {:ok, module} <- declared_module(ast) do
      module
    else
      _ -> nil
    end
  end

  @doc "Check a synthetic parsed source, including successful semantic inspection."
  @spec violations_for(Path.t(), term(), String.t()) :: [violation()]
  def violations_for(path, ast, source) do
    case inspect_parsed(path, ast, source, []) do
      {:ok, checked} -> checked.violations
      {:error, _, reason} -> [unreadable(path, reason)]
    end
  end

  @doc """
  Generate a baseline in memory. The caller must explicitly review and persist it.

  Contract violations, failed elaboration and incomplete ledgers are errors.
  """
  @spec snapshot(Path.t(), keyword()) :: {:ok, String.t()} | {:error, term()}
  def snapshot(path, opts \\ []) do
    with {:ok, checked} <- inspect_source(path, opts),
         [] <- checked.violations do
      TrustSnapshot.render(checked)
    else
      {:error, _path, reason} -> {:error, reason}
      violations when is_list(violations) -> {:error, {:trust_contract, violations}}
    end
  end

  @doc false
  def inspect_source(path, opts \\ []) do
    with {:ok, source} <- File.read(path),
         {:ok, ast} <- parse(source, path) do
      inspect_parsed(path, ast, source, opts)
    else
      {:error, reason} -> {:error, path, reason}
    end
  end

  defp inspect_parsed(path, ast, source, opts) do
    opts = Keyword.put_new(opts, :source_roots, source_roots(path, opts))

    with {:ok, module} <- declared_module(ast),
         {:ok, env} <- Program.elaborate(source, file: path, source_roots: source_roots(path, opts)),
         {:ok, semantic} <- TrustTypes.check(env, ast, opts),
         {:ok, complete_env, paths} <- TrustClosure.expand(env, path, opts),
         {:ok, annotations} <- TrustAnnotations.collect(complete_env, ast, Keyword.put(opts, :source_paths, paths)),
         ledger = Ledger.audit_env(complete_env, deduplicate_axioms: false),
         {:ok, report} <- TrustSnapshot.normalize_signatures(ledger, complete_env, opts) do
      violations =
        proof_containers(ast, module) ++
          semantic ++ TrustAnnotations.violations(module, annotations)

      {:ok,
       %{
         path: path,
         module: module,
         env: complete_env,
         report: report,
         annotations: annotations,
         violations: Enum.uniq(violations)
       }}
    else
      {:error, reason} -> {:error, path, reason}
    end
  rescue
    error in [ArgumentError, RuntimeError] ->
      {:error, path, {:inspection_failed, Exception.message(error)}}
  end

  defp parse(source, path) do
    with {:ok, tokens} <- Lexer.tokenize(source, file: path, emit_events: false) do
      Parser.parse(tokens, file: path, emit_events: false)
    end
  end

  defp source_roots(path, opts) do
    Keyword.get_lazy(opts, :source_roots, fn ->
      case ancestor_named(Path.dirname(Path.expand(path)), "trusted") do
        nil -> [Path.dirname(Path.dirname(path))]
        trusted_dir -> [trusted_dir, Path.dirname(trusted_dir)]
      end
    end)
  end

  defp ancestor_named(dir, name) do
    cond do
      Path.basename(dir) == name -> dir
      Path.dirname(dir) == dir -> nil
      true -> ancestor_named(Path.dirname(dir), name)
    end
  end

  defp declared_module(ast) do
    names =
      ast
      |> nodes()
      |> Enum.flat_map(fn
        {:container, meta, _} ->
          if Keyword.get(meta, :container_type) == :module, do: [Keyword.get(meta, :name)], else: []

        _ ->
          []
      end)

    case names do
      ["Trusted." <> rest = name] when rest != "" -> {:ok, name}
      _ -> {:error, {:invalid_trusted_module_identity, names}}
    end
  end

  defp proof_containers(ast, module) do
    for {:container, meta, _} <- nodes(ast),
        Keyword.get(meta, :container_type) == :proof do
      %{
        module: module,
        rule: :t3_proof_claim,
        detail: "declares a `proof` container (#{Keyword.get(meta, :name, "?")})"
      }
    end
  end

  defp snapshot_violations(checked, opts) do
    if Keyword.get(opts, :snapshots, false) do
      path = Path.rootname(checked.path) <> ".trust"

      with [] <- checked.violations,
           {:ok, expected} <- TrustSnapshot.render(checked),
           {:ok, ^expected} <- File.read(path) do
        []
      else
        [_ | _] -> []
        {:ok, _different} -> [snapshot_violation(checked.module, "reviewed .trust baseline differs")]
        {:error, :enoent} -> [snapshot_violation(checked.module, "reviewed .trust baseline is missing")]
        {:error, reason} -> [snapshot_violation(checked.module, "cannot check baseline: #{inspect(reason)}")]
      end
    else
      []
    end
  end

  defp snapshot_violation(module, detail), do: %{module: module, rule: :t4_snapshot, detail: detail}

  defp duplicate_modules(modules) do
    for {module, count} <- Enum.frequencies(modules), count > 1 do
      unreadable(module, :duplicate_module_identity)
    end
  end

  defp empty_tree do
    %{violations: [unreadable("Trusted.*", :missing_or_empty_trusted_source_tree)], modules: []}
  end

  defp unreadable(path, reason) do
    %{
      module: Path.basename(path, ".cure"),
      rule: :t4_unreadable,
      detail: "cannot inspect: #{inspect(reason, limit: 10, printable_limit: 500)}"
    }
  end

  @doc false
  def nodes(term) when is_tuple(term), do: [term | term |> Tuple.to_list() |> nodes()]
  def nodes(term) when is_list(term), do: Enum.flat_map(term, &nodes/1)
  def nodes(_term), do: []
end
