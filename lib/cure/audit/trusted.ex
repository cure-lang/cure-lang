defmodule Cure.Audit.Trusted do
  @moduledoc """
  Enforce the trust contract for the `Trusted.*` layer.

  `Trusted.*` modules are the second-level standard library: deliberately *not*
  kernel-checked, but annotated and audited. `Cure.Audit.Ledger` already reports
  what a module assumes without proof; this module adds the four rules that make
  a `Trusted.*` module acceptable at all (see `docs/TRUSTED.md`):

    * **T1 -- total surface.** No public function returns a bare `Tuple` or
      `Binary`. Every fallible operation returns `Result(T, E)` or `Option(T)`.
    * **T2 -- declared boundary.** Every `@extern` a public function reaches
      carries a `## Trust:` doc block naming the OTP contract relied on.
    * **T3 -- no proof claims.** No `proof` containers, no `Equivalent(...)`
      returns, no `@reducible` proof terms.
    * **T4 -- reviewable axiom set.** The report is deterministic and
      snapshotted, so adding an extern requires a reviewed change.

  ## Why these are source-level checks

  T1 and T2 are properties of the *authored* source, not of the elaborated Core
  environment: a `## Trust:` block is a comment, and "this public function's
  return type is not a bare `Tuple`" is a question about the declared signature
  as written. Reading the source is therefore the honest vantage point, and it
  keeps this module independent of elaboration succeeding at all -- a module
  that fails to elaborate still has to pass the contract.

  ## Determinism

  Every list this module produces is sorted, and `Cure.Audit.Format` renders it
  without timestamps or absolute paths. `cure audit trust Trusted.File | diff -`
  is therefore the ratchet: a new axiom shows up as a diff, not as a silent
  widening of the trust boundary.
  """

  alias Cure.Compiler.{Lexer, Parser}

  @trusted_prefix "Trusted."

  @typedoc "One contract violation: which rule, and what it names."
  @type violation :: %{
          module: String.t(),
          rule: :t1_untotal_surface | :t2_undeclared_boundary | :t3_proof_claim | :t4_unreadable,
          detail: String.t()
        }

  @doc """
  Check every `Trusted.*` source under `root` against the trust contract.

  Returns `%{violations: [violation], modules: [String.t()]}`. An empty
  `violations` list means every module satisfies T1-T3; T4 is enforced by
  snapshotting the ledger report, not by this function.
  """
  @spec check(Path.t()) :: %{violations: [violation()], modules: [String.t()]}
  def check(root \\ File.cwd!()) do
    sources = trusted_sources(root)

    violations =
      Enum.flat_map(sources, fn path ->
        case parse(path) do
          {:ok, ast, source} -> violations_for(path, ast, source)
          {:error, reason} -> [unreadable(path, reason)]
        end
      end)

    %{
      violations: Enum.sort_by(violations, &{&1.module, &1.rule, &1.detail}),
      modules: sources |> Enum.map(&module_name/1) |> Enum.reject(&is_nil/1) |> Enum.sort()
    }
  end

  @doc "Every `lib/trusted/*.cure` source under `root`, sorted."
  @spec trusted_sources(Path.t()) :: [Path.t()]
  def trusted_sources(root \\ File.cwd!()) do
    root
    |> Path.join("lib/trusted/*.cure")
    |> Path.wildcard()
    |> Enum.sort()
  end

  @doc """
  The declared module name of a `Trusted.*` source, or `nil`.

  Read from the `mod` header rather than the filename, because the two are not
  required to agree (`Trusted.Error` lives in `error.cure`, which happens to
  match, but nothing enforces that).
  """
  @spec module_name(Path.t()) :: String.t() | nil
  def module_name(path) do
    with {:ok, source} <- File.read(path),
         [_, declared] <- Regex.run(~r/^\s*mod\s+([A-Za-z_][\w\.]*)/m, source),
         true <- String.starts_with?(declared, @trusted_prefix) do
      declared
    else
      _ -> nil
    end
  end

  # -- Rules -------------------------------------------------------------------

  @doc """
  Every contract violation for one parsed module.

  Exposed so a test can assert on a synthetic source without touching disk.
  """
  @spec violations_for(Path.t(), term(), String.t()) :: [violation()]
  def violations_for(path, ast, source) do
    module = module_name_from_ast(ast) || module_name(path) || Path.basename(path, ".cure")

    # T1's carrier exception asks which externs return a carrier directly, so the
    # extern table is built once per module and kept process-local.
    _ = put_extern_return_types(ast)

    try do
      t1_untotal_surface(module, ast) ++
        t2_undeclared_boundary(module, ast, source) ++
        t3_proof_claim(module, ast)
    after
      Process.delete({__MODULE__, :extern_return_types})
    end
  end

  # T1 -- no public function returns a bare Tuple or Binary.
  #
  # `Tuple` and `Binary` are the two types whose inhabitant sets the compiler
  # cannot enumerate, so a public function returning one hands the caller a value
  # it must project blind. A `local` function may return either: that is the
  # boundary itself, and the totality obligation is discharged by the public
  # wrapper that decodes it.
  #
  # There is one legitimate exception, and it is narrow: a function whose ENTIRE
  # value is the carrier, produced by an extern that cannot fail. `bytes/1` in
  # `Trusted.Random` is the case -- `:crypto.strong_rand_bytes/1` either returns
  # exactly the requested bytes or raises, so there is no failure to put in a
  # `Result`, and wrapping it would be a lie about what can go wrong. Such a
  # function is recognized structurally: its body is a single call to an extern
  # declared at the same carrier type, with no projection in between. Anything
  # that decodes, projects, or combines is still rejected.
  defp t1_untotal_surface(module, ast) do
    ast
    |> public_functions_with_bodies()
    |> Enum.flat_map(fn {name, return_type, body} ->
      cond do
        not bare_carrier?(return_type) ->
          []

        produces_carrier_directly?(body, return_type) ->
          []

        true ->
          [
            %{
              module: module,
              rule: :t1_untotal_surface,
              detail: "#{name} returns bare #{return_type}"
            }
          ]
      end
    end)
  end

  # A public function whose body IS a single extern call returning the same
  # carrier, with no projection. `bytes(n) = raw_strong_rand_bytes(n)` qualifies;
  # `read(p) = decode(raw_read_file(p))` does not.
  #
  # The exception is deliberately limited to `Binary`. A `Binary` can genuinely
  # BE the value -- entropy, a hash, an encoded payload -- and there is no
  # failure to put in a `Result` when the producer cannot fail. A `Tuple` can
  # never be a terminal value: it is always a foreign reply whose shape the
  # caller must project, so a public `Tuple` return hands out an undecoded
  # reply no matter how it was produced.
  defp produces_carrier_directly?(body, carrier) do
    String.trim(carrier) == "Binary" and
      case call_name(body) do
        nil -> false
        called -> extern_returns_carrier?(called, carrier)
      end
  end

  # The callee name of a body that is exactly one call, or `nil`.
  #
  # A function body arrives as a LIST of expression nodes even when it is a
  # single expression, so the one-element list is unwrapped before the shape is
  # inspected. Anything longer is a block, which is not a pass-through.
  defp call_name([only]), do: call_name(only)
  defp call_name({:function_call, meta, _args}) when is_list(meta), do: Keyword.get(meta, :name)
  defp call_name(_body), do: nil

  # T2 -- every extern a public function reaches carries a `## Trust:` block.
  #
  # The check is deliberately coarse: it asks whether the source contains a
  # `## Trust:` block for each extern *declaration*, not whether some public
  # function transitively reaches it. Reachability is `Cure.Audit.Ledger`'s job;
  # this rule is about the annotation existing at all, which is the part a human
  # reviewer needs in front of them.
  defp t2_undeclared_boundary(module, ast, source) do
    ast
    |> extern_names()
    |> Enum.flat_map(fn name ->
      if trust_block_for?(source, name) do
        []
      else
        [
          %{
            module: module,
            rule: :t2_undeclared_boundary,
            detail: "#{name} has no `## Trust:` block"
          }
        ]
      end
    end)
  end

  # T3 -- no proof claims.
  #
  # `Trusted` must not claim what it cannot prove. A `proof` container, an
  # `Equivalent(...)` return, or a `@reducible` proof term all assert kernel
  # verification this layer does not have.
  defp t3_proof_claim(module, ast) do
    claims =
      proof_containers(ast) ++
        equivalent_returns(ast) ++ reducible_proofs(ast)

    Enum.map(claims, fn detail ->
      %{module: module, rule: :t3_proof_claim, detail: detail}
    end)
  end

  # -- AST helpers -------------------------------------------------------------

  defp parse(path) do
    with {:ok, source} <- File.read(path),
         {:ok, tokens} <- Lexer.tokenize(source, file: path, emit_events: false),
         {:ok, ast} <- Parser.parse(tokens, file: path, emit_events: false) do
      {:ok, ast, source}
    end
  end

  defp unreadable(path, reason) do
    %{
      module: module_name(path) || Path.basename(path, ".cure"),
      rule: :t4_unreadable,
      detail: "cannot parse: #{inspect(reason, limit: 3)}"
    }
  end

  defp module_name_from_ast(ast) do
    ast
    |> flatten()
    |> Enum.find_value(fn
      {:container, meta, _body} when is_list(meta) ->
        if Keyword.get(meta, :container_type) == :module, do: Keyword.get(meta, :name)

      _ ->
        nil
    end)
  end

  # Public `fn` declarations with their rendered return type AND body, for the
  # T1 exception that has to look at what the function actually returns.
  defp public_functions_with_bodies(ast) do
    ast
    |> flatten()
    |> Enum.flat_map(fn
      {:function_def, meta, body} when is_list(meta) ->
        with name when is_binary(name) <- Keyword.get(meta, :name),
             :public <- Keyword.get(meta, :visibility, :public),
             type when not is_nil(type) <- Keyword.get(meta, :return_type) do
          [{name, render(type), body}]
        else
          _ -> []
        end

      _ ->
        []
    end)
  end

  # Does the extern named `name` itself declare the given carrier as its return
  # type? Both `Binary` and `Tuple` are matched, because the exception is about
  # "the carrier IS the value", not about which carrier.
  defp extern_returns_carrier?(name, carrier) do
    extern_return_types()
    |> Enum.any?(fn {extern_name, extern_type} ->
      extern_name == name and String.trim(extern_type) == String.trim(carrier)
    end)
  end

  # Every `@extern` declaration's `{name, rendered_return_type}`.
  #
  # Cached per process because `t1_untotal_surface/2` asks this once per public
  # function and the answer depends only on the module being audited.
  defp extern_return_types do
    Process.get({__MODULE__, :extern_return_types}, [])
  end

  defp put_extern_return_types(ast) do
    types =
      ast
      |> flatten()
      |> Enum.flat_map(fn
        {:function_def, meta, _body} when is_list(meta) ->
          with name when is_binary(name) <- Keyword.get(meta, :name),
               true <- Keyword.get(meta, :extern) != nil,
               type when not is_nil(type) <- Keyword.get(meta, :return_type) do
            [{name, render(type)}]
          else
            _ -> []
          end

        _ ->
          []
      end)

    Process.put({__MODULE__, :extern_return_types}, types)
    types
  end

  defp extern_names(ast) do
    ast
    |> flatten()
    |> Enum.flat_map(fn
      {:function_def, meta, _body} when is_list(meta) ->
        with name when is_binary(name) <- Keyword.get(meta, :name),
             true <- Keyword.get(meta, :extern) != nil do
          [name]
        else
          _ -> []
        end

      _ ->
        []
    end)
  end

  defp proof_containers(ast) do
    ast
    |> flatten()
    |> Enum.flat_map(fn
      {:container, meta, _body} when is_list(meta) ->
        if Keyword.get(meta, :container_type) == :proof do
          ["declares a `proof` container (#{Keyword.get(meta, :name, "?")})"]
        else
          []
        end

      _ ->
        []
    end)
  end

  defp equivalent_returns(ast) do
    ast
    |> public_all_functions()
    |> Enum.flat_map(fn {name, type} ->
      if String.contains?(type, "Equivalent(") do
        ["#{name} claims an `Equivalent(...)` result"]
      else
        []
      end
    end)
  end

  defp reducible_proofs(ast) do
    ast
    |> flatten()
    |> Enum.flat_map(fn
      {:function_def, meta, _body} when is_list(meta) ->
        with name when is_binary(name) <- Keyword.get(meta, :name),
             true <- Keyword.get(meta, :reducible, false),
             type when is_binary(type) <- Keyword.get(meta, :return_type),
             true <- String.contains?(render(type), "Equivalent(") do
          ["#{name} is `@reducible` and returns a proof"]
        else
          _ -> []
        end

      _ ->
        []
    end)
  end

  # Every `fn` (public or local) with a rendered return type.
  defp public_all_functions(ast) do
    ast
    |> flatten()
    |> Enum.flat_map(fn
      {:function_def, meta, _body} when is_list(meta) ->
        with name when is_binary(name) <- Keyword.get(meta, :name),
             type when not is_nil(type) <- Keyword.get(meta, :return_type) do
          [{name, render(type)}]
        else
          _ -> []
        end

      _ ->
        []
    end)
  end

  # Recursively flatten the AST into a list of nodes.
  defp flatten(term) when is_tuple(term), do: [term | term |> Tuple.to_list() |> flatten()]
  defp flatten(term) when is_list(term), do: Enum.flat_map(term, &flatten/1)
  defp flatten(_term), do: []

  # Render a type AST to a comparable string.
  #
  # A type node is `{tag, meta, children}` where the metadata carries source
  # spans; `inspect/1` on the whole node is dominated by that metadata and hides
  # the one thing these rules ask about — the type's NAME. So the renderer walks
  # the node and keeps only the structural shape: atoms and their arguments.
  defp render(type) when is_binary(type), do: type
  defp render(type) when is_atom(type), do: Atom.to_string(type)

  defp render({:variable, _meta, name}) when is_binary(name), do: name
  defp render({:variable, name}) when is_binary(name), do: name

  # A type written as a call: `Equivalent(Int, 1, 1)`, `Tuple(A, B)`.
  #
  # The parser reuses `:function_call` for a type application, with the callee's
  # name in the metadata and the arguments as children. This clause MUST precede
  # the generic `{tag, meta, children}` one below, which would otherwise render
  # it as the literal tag `function_call`.
  defp render({:function_call, meta, args}) when is_list(meta) and is_list(args) do
    render_tagged(Keyword.get(meta, :name, "?"), args)
  end

  # A type application / constructor: `Tuple(...)`, `Result(String, E)`.
  defp render({tag, _meta, children}) when is_atom(tag) and is_list(children) do
    render_tagged(Atom.to_string(tag), children)
  end

  defp render({tag, children}) when is_atom(tag) and is_list(children) do
    render_tagged(Atom.to_string(tag), children)
  end

  defp render(list) when is_list(list), do: list |> Enum.map(&render/1) |> Enum.join(", ")
  defp render(other), do: inspect(other, limit: 5)

  # `Tuple` with no arguments renders as `Tuple`; with arguments, `Tuple(...)`.
  #
  # The parser represents a bare named type either as an atom child or as a node
  # whose children are its arguments, so both shapes are handled: a child that is
  # itself a bare atom name is the type's name, not an argument.
  defp render_tagged(tag, []), do: tag

  defp render_tagged(_tag, [name]) when is_binary(name), do: name

  defp render_tagged(tag, children) do
    args = children |> Enum.map(&render/1) |> Enum.reject(&(&1 in ["", "nil"]))
    if args == [], do: tag, else: "#{tag}(#{Enum.join(args, ", ")})"
  end

  # A return type that IS a bare carrier, rather than one that merely mentions
  # it. `Result(String, FileError)` mentions `String` and is fine; `Tuple` alone
  # is not; `Result(Tuple, E)` is fine because the caller must match the arm.
  defp bare_carrier?(rendered) do
    trimmed = String.trim(rendered)
    trimmed in ["Tuple", "Binary"] or String.starts_with?(trimmed, "Tuple(")
  end

  # Does the source carry a `## Trust:` block naming `name`?
  #
  # A `## Trust:` block belongs to the declaration immediately BELOW it. So the
  # check is: find each `## Trust:` block, then look at the next declaration line
  # after it and ask whether that is `name`. This is the only rule that survives
  # two adjacent externs — a fixed line window would let the first one's block
  # satisfy the second, and skipping decorators would do the same.
  defp trust_block_for?(source, name) do
    lines = String.split(source, "\n")

    lines
    |> Enum.with_index()
    |> Enum.any?(fn {line, index} ->
      String.contains?(line, "## Trust:") and
        next_declaration(lines, index + 1) == name
    end)
  end

  # The function name declared at or after `index`, skipping blank lines, doc
  # lines, and decorators. `nil` when the file ends first.
  defp next_declaration(lines, index) when index >= length(lines), do: nil

  defp next_declaration(lines, index) do
    trimmed = lines |> Enum.at(index) |> String.trim()

    cond do
      trimmed == "" -> next_declaration(lines, index + 1)
      String.starts_with?(trimmed, "##") -> next_declaration(lines, index + 1)
      String.starts_with?(trimmed, "@") -> next_declaration(lines, index + 1)
      true -> declared_name(trimmed)
    end
  end

  # `local fn foo(...)` / `fn foo(...)` -> `"foo"`; anything else -> `nil`.
  defp declared_name(line) do
    case Regex.run(~r/\bfn\s+([A-Za-z_][\w?!]*)\s*\(/, line) do
      [_, name] -> name
      _ -> nil
    end
  end
end
