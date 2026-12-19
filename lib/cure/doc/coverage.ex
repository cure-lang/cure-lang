defmodule Cure.Doc.Coverage do
  @moduledoc """
  Docstring coverage rules for the Cure standard library.

  `mix cure.check.docs` compiles every fenced example; this module adds the
  complementary check that the *prose* exists at all. A module can pass the
  snippet checker with a single well-formed example and still leave forty
  functions undocumented, which is the state the stdlib drifted into.

  ## Rules

  A module is an offender when any of these hold:

    1. It has no module-level `##` block.
    2. It has no `## Examples` section.
    3. A public `fn` has no `##` block.

  ## Allowlist

  Applying this to 73 stdlib modules fails on day one. Rather than delay the
  gate, offenders are listed in `.cure-doc-allowlist` (one module name per
  line, `#` comments allowed). The gate:

    * passes for anything in the allowlist,
    * fails for anything not in it,
    * **fails for a stale entry** -- an allowlisted module that is now clean
      must be removed, so the list can only shrink.

  That last rule is what makes this a ratchet rather than a waiver. It mirrors
  the `minimum_coverage: 78` floor in `mix.exs`: a bound that may be raised,
  never lowered.

  ## Usage

      Cure.Doc.Coverage.check(modules, allowlist: MapSet.new(["Std.Foo"]))
      #=> %{offenders: [...], stale: [...], clean: 71}

  The Mix task turns a non-empty `offenders` or `stale` into a build failure.
  """

  alias Cure.Doc.Extractor

  @allowlist_path ".cure-doc-allowlist"

  @typedoc "One rule violation: which module, which rule, and what it names."
  @type violation :: %{
          module: String.t(),
          rule: :missing_module_doc | :missing_examples | :missing_function_doc,
          detail: String.t()
        }

  @doc """
  Check `modules` (extracted doc maps) against the coverage rules.

  Options:

    * `:allowlist` -- a `MapSet` of module names permitted to offend.

  Returns `%{offenders: [violation], stale: [String.t()], clean: non_neg_integer}`.
  `stale` lists allowlisted modules that no longer offend.
  """
  @spec check([map()], keyword()) :: %{
          offenders: [violation()],
          stale: [String.t()],
          clean: non_neg_integer()
        }
  def check(modules, opts \\ []) when is_list(modules) do
    allowlist = Keyword.get(opts, :allowlist, MapSet.new())

    violations = Enum.flat_map(modules, &violations_for/1)

    offenders =
      Enum.reject(violations, fn v -> MapSet.member?(allowlist, v.module) end)

    offending_modules =
      violations
      |> Enum.map(& &1.module)
      |> MapSet.new()

    stale =
      allowlist
      |> Enum.reject(&MapSet.member?(offending_modules, &1))
      |> Enum.sort()

    clean = length(modules) - MapSet.size(offending_modules)

    %{offenders: offenders, stale: stale, clean: clean}
  end

  @doc """
  Every rule violation for a single module doc map.
  """
  @spec violations_for(map()) :: [violation()]
  def violations_for(%{module: module} = doc) when is_binary(module) do
    module_violations(module, doc) ++ function_violations(module, doc)
  end

  def violations_for(_), do: []

  defp module_violations(module, doc) do
    missing_doc =
      if blank?(Map.get(doc, :module_doc)) do
        [
          %{
            module: module,
            rule: :missing_module_doc,
            detail: "no module-level `##` block"
          }
        ]
      else
        []
      end

    missing_examples =
      if has_examples?(Map.get(doc, :module_doc)) do
        []
      else
        [
          %{
            module: module,
            rule: :missing_examples,
            detail: "no `## Examples` section"
          }
        ]
      end

    missing_doc ++ missing_examples
  end

  defp function_violations(module, doc) do
    doc
    |> Map.get(:functions, [])
    |> Enum.filter(&(Map.get(&1, :visibility) == :public))
    |> Enum.filter(&blank?(Map.get(&1, :doc)))
    |> Enum.map(fn f ->
      arity = Map.get(f, :arity) || length(Map.get(f, :params, []))

      %{
        module: module,
        rule: :missing_function_doc,
        detail: "#{Map.get(f, :name)}/#{arity}"
      }
    end)
  end

  defp blank?(nil), do: true
  defp blank?(""), do: true
  defp blank?(doc) when is_binary(doc), do: String.trim(doc) == ""
  defp blank?(_), do: true

  defp has_examples?(doc) when is_binary(doc), do: String.contains?(doc, "## Examples")
  defp has_examples?(_), do: false

  # -- Allowlist ---------------------------------------------------------------

  @doc """
  Read the allowlist from `path` (default: `.cure-doc-allowlist`).

  A missing file is an empty allowlist, not an error: a project that has never
  had offenders should not need to create one.
  """
  @spec read_allowlist(Path.t()) :: MapSet.t(String.t())
  def read_allowlist(path \\ @allowlist_path) do
    case File.read(path) do
      {:ok, contents} -> parse_allowlist(contents)
      {:error, :enoent} -> MapSet.new()
      {:error, reason} -> raise File.Error, reason: reason, action: "read", path: path
    end
  end

  @doc """
  Parse allowlist contents: one module name per line, `#` starts a comment.
  """
  @spec parse_allowlist(String.t()) :: MapSet.t(String.t())
  def parse_allowlist(contents) when is_binary(contents) do
    contents
    |> String.split("\n")
    |> Enum.map(&(&1 |> String.split("#", parts: 2) |> hd() |> String.trim()))
    |> Enum.reject(&(&1 == ""))
    |> MapSet.new()
  end

  @doc """
  Extract doc maps for every stdlib `.cure` module under `root`
  (`lib/std/*.cure`, `lib/std_deps/regex/*.cure`, and `lib/trusted/*.cure`).

  The trusted layer is included deliberately: `Trusted.*` modules are not
  kernel-checked, so their docstrings are the *only* contract a reader gets.
  Leaving them out of the coverage gate would let the one layer that cannot
  be verified by the compiler also be the one layer nothing checks at all.
  """
  @spec stdlib_modules(Path.t()) :: [map()]
  def stdlib_modules(root \\ File.cwd!()) do
    (Path.wildcard(Path.join(root, "lib/std/**/*.cure")) ++
       Path.wildcard(Path.join(root, "lib/std_deps/regex/**/*.cure")) ++
       Path.wildcard(Path.join(root, "lib/trusted/**/*.cure")))
    |> Enum.sort()
    |> Task.async_stream(
      fn file ->
        with {:ok, source} <- File.read(file),
             {:ok, tokens} <-
               Cure.Compiler.Lexer.tokenize(source, file: file, emit_events: false),
             {:ok, ast} <- Cure.Compiler.Parser.parse(tokens, file: file, emit_events: false) do
          [Extractor.extract(ast)]
        else
          _ -> []
        end
      end,
      ordered: true,
      timeout: :infinity
    )
    |> Enum.flat_map(fn {:ok, docs} -> docs end)
  end
end
