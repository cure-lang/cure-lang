defmodule Cure.Doc.Extractor do
  @moduledoc """
  Extracts structured documentation from a module AST.

  Takes a parsed MetaAST node (with doc comments attached by the parser)
  and produces a structured map containing the module name, module doc,
  function signatures with docs, interface definitions, and type
  definitions.

  ## Node taxonomy

  The parser emits a different node tag per declaration, and the set is
  not obvious from the surface syntax:

  | Surface form        | Node tag            |
  | ------------------- | ------------------- |
  | `fn name(...)`      | `:function_def`     |
  | `type Name(...)`    | `:indexed_type`     |
  | `type Name = ...`   | `:type_annotation`  |
  | `enum Name`         | `:container` (`:enum`) |
  | `record`/`struct`   | `:container` (`:struct`) |
  | `interface Name`    | `:interface`        |
  | `implementation`    | `:implementation`   |

  Only `:function_def`, `:type_annotation`, and `:container`/`:enum` were
  handled before this module was rewritten; `:indexed_type` (the ADT form
  used throughout the stdlib) and `:interface` were silently dropped.
  `Std.Option`'s `Option` type and `Std.Arithmetic`'s four interfaces both
  vanished from the generated docs as a result.

  ## Source lines

  Every extracted entry carries `:source_line`, taken from the node's
  `Cure.MetaAST.SourceInfo`. Without it no consumer can build a "View
  source" link, which is why `cure doc`'s `source_url` support was
  plumbed through but never actually used.
  """

  alias Cure.Compiler.Printer

  @empty %{
    module: "Unknown",
    module_doc: nil,
    module_line: nil,
    functions: [],
    protocols: [],
    types: []
  }

  @doc """
  Extract documentation from a module AST.

  Returns a map with:

    * `:module` -- module name
    * `:module_doc` -- module-level documentation
    * `:module_line` -- line of the `mod` declaration, or `nil`
    * `:functions` -- list of function doc maps
    * `:protocols` -- list of interface (`interface`) doc maps
    * `:types` -- list of type doc maps
  """
  @spec extract(tuple()) :: map()
  def extract({:container, meta, body}) do
    case Keyword.get(meta, :container_type) do
      :module ->
        %{
          module: Keyword.get(meta, :name, "Unknown"),
          module_doc: Keyword.get(meta, :doc),
          module_line: source_line(meta),
          functions: extract_functions(body),
          protocols: extract_protocols(body),
          types: extract_types(body)
        }

      _ ->
        @empty
    end
  end

  def extract({:block, _, children}) do
    case Enum.find(children, fn
           {:container, m, _} when is_list(m) ->
             Keyword.get(m, :container_type) == :module

           _ ->
             false
         end) do
      {:container, _, _} = mod -> extract(mod)
      nil -> @empty
    end
  end

  def extract(_), do: @empty

  # -- Function Extraction -----------------------------------------------------

  defp extract_functions(stmts) do
    Enum.flat_map(stmts, fn
      {:function_def, meta, _body} ->
        [extract_function(meta)]

      {:container, meta, body} when is_list(meta) ->
        case Keyword.get(meta, :container_type) do
          :trait ->
            Enum.flat_map(body, fn
              {:function_def, m, _} -> [extract_function(m)]
              _ -> []
            end)

          _ ->
            []
        end

      _ ->
        []
    end)
  end

  defp extract_function(meta) do
    name = Keyword.get(meta, :name, "unknown")
    params = Keyword.get(meta, :params, [])
    return_type_ast = Keyword.get(meta, :return_type)
    effects = Keyword.get(meta, :effects)
    visibility = Keyword.get(meta, :visibility, :public)
    doc = Keyword.get(meta, :doc)
    clauses = Keyword.get(meta, :clauses)
    extern = Keyword.get(meta, :extern)
    guards = Keyword.get(meta, :guards)

    param_list =
      Enum.map(params, fn
        {:param, pmeta, pname} ->
          type_ast = Keyword.get(pmeta, :type)
          type_str = if type_ast, do: render_type(type_ast), else: "Any"
          {pname, type_str}

        other ->
          {inspect(other), "Any"}
      end)

    ret_str =
      if return_type_ast do
        render_type(return_type_ast)
      else
        nil
      end

    effect_list =
      if effects do
        Enum.map(effects, &render_effect/1)
      else
        []
      end

    clause_count =
      cond do
        is_list(clauses) -> length(clauses)
        true -> 1
      end

    %{
      name: name,
      arity: length(param_list),
      params: param_list,
      return_type: ret_str,
      effects: effect_list,
      visibility: visibility,
      doc: doc,
      clauses: clause_count,
      extern: extern != nil,
      guards: guards != nil,
      source_line: source_line(meta),
      signature: render_signature(name, param_list, ret_str)
    }
  end

  # `name(a: Int, b: String) -> Bool`, the surface spelling used in the
  # generated docs and in the EEP-48 `Docs` chunk.
  defp render_signature(name, params, ret) do
    args = Enum.map_join(params, ", ", fn {pname, ptype} -> "#{pname}: #{ptype}" end)
    base = "#{name}(#{args})"

    if is_binary(ret) and ret != "" do
      base <> " -> " <> ret
    else
      base
    end
  end

  # -- Interface (protocol) Extraction -----------------------------------------

  # Cure spells these `interface`. The previous implementation looked for a
  # `:protocol` container type, which the parser never emits, so every
  # interface in the stdlib was dropped.
  defp extract_protocols(stmts) do
    Enum.flat_map(stmts, fn
      {:interface, meta, body} when is_list(meta) ->
        [
          %{
            name: Keyword.get(meta, :name, "Unknown"),
            type_params: render_type_params(Keyword.get(meta, :params, [])),
            doc: Keyword.get(meta, :doc),
            methods: extract_interface_methods(body),
            source_line: source_line(meta),
            signature: render_interface_signature(meta)
          }
        ]

      {:container, meta, body} when is_list(meta) ->
        case Keyword.get(meta, :container_type) do
          :protocol ->
            [
              %{
                name: Keyword.get(meta, :name, "Unknown"),
                type_params: render_type_params(Keyword.get(meta, :params, [])),
                doc: Keyword.get(meta, :doc),
                methods: extract_interface_methods(body),
                source_line: source_line(meta),
                signature: render_interface_signature(meta)
              }
            ]

          _ ->
            []
        end

      _ ->
        []
    end)
  end

  defp extract_interface_methods(body) when is_list(body) do
    Enum.flat_map(body, fn
      {:function_def, m, _} -> [extract_function(m)]
      _ -> []
    end)
  end

  defp extract_interface_methods(_), do: []

  defp render_interface_signature(meta) do
    name = Keyword.get(meta, :name, "Unknown")
    params = render_type_params(Keyword.get(meta, :params, []))
    if params == "", do: "interface #{name}", else: "interface #{name}(#{params})"
  end

  # -- Type Extraction ---------------------------------------------------------

  defp extract_types(stmts) do
    Enum.flat_map(stmts, fn
      # `type Name(params) indices (...) = ...` -- the ADT form used by
      # `Std.Option`, `Std.Result`, and most of the dependent stdlib.
      {:indexed_type, meta, ctors} when is_list(meta) ->
        [extract_indexed_type(meta, ctors)]

      # `type Name = ...` -- a plain alias.
      {:type_annotation, meta, _children} ->
        [
          %{
            kind: :alias,
            name: Keyword.get(meta, :name, "Unknown"),
            doc: Keyword.get(meta, :doc),
            type_params: render_type_params(Keyword.get(meta, :params, [])),
            indices: [],
            constructors: [],
            source_line: source_line(meta),
            signature: render_alias_signature(meta)
          }
        ]

      {:container, meta, variants} when is_list(meta) ->
        case Keyword.get(meta, :container_type) do
          :enum -> [extract_enum(meta, variants)]
          :struct -> [extract_struct(meta, variants)]
          _ -> []
        end

      _ ->
        []
    end)
  end

  defp extract_indexed_type(meta, ctors) do
    name = Keyword.get(meta, :name, "Unknown")
    params = render_type_params(Keyword.get(meta, :params, []))
    # `indices` is always present on an `:indexed_type` node. An ADT declared
    # with an explicit empty index list (`indices ()`, as every non-indexed
    # stdlib ADT is) must render that empty list, otherwise the signature
    # silently disagrees with the source it was extracted from.
    indices = render_indices(Keyword.get(meta, :indices, []))

    %{
      kind: :adt,
      name: name,
      doc: Keyword.get(meta, :doc),
      type_params: params,
      indices: indices,
      constructors: Enum.map(ctors, &extract_constructor/1),
      source_line: source_line(meta),
      signature: render_adt_signature(name, params, indices)
    }
  end

  defp extract_enum(meta, variants) do
    name = Keyword.get(meta, :name, "Unknown")

    ctors =
      Enum.map(variants, fn
        {:function_def, m, _} ->
          %{name: Keyword.get(m, :name, "?"), signature: Keyword.get(m, :name, "?"), arity: 0}

        {:variable, _, n} ->
          %{name: n, signature: n, arity: 0}

        _ ->
          %{name: "?", signature: "?", arity: 0}
      end)

    %{
      kind: :enum,
      name: name,
      doc: Keyword.get(meta, :doc),
      type_params: render_type_params(Keyword.get(meta, :params, [])),
      indices: [],
      constructors: ctors,
      source_line: source_line(meta),
      signature: "enum #{name}"
    }
  end

  defp extract_struct(meta, fields) do
    name = Keyword.get(meta, :name, "Unknown")

    rendered =
      Enum.map(fields, fn
        {:function_def, m, _} -> Keyword.get(m, :name, "?")
        {:variable, _, n} -> n
        _ -> "?"
      end)

    %{
      kind: :struct,
      name: name,
      doc: Keyword.get(meta, :doc),
      type_params: render_type_params(Keyword.get(meta, :params, [])),
      indices: [],
      constructors: Enum.map(rendered, &%{name: &1, signature: &1, arity: 0}),
      source_line: source_line(meta),
      signature: "struct #{name}"
    }
  end

  # A GADT constructor is `{:gadt_ctor, meta, [arrow_chain]}`; the chain is
  # `[arg, ..., result_type]`. Rendering it gives `Some : t -> Option(l, t)`,
  # which is what a reader needs in order to use the type.
  defp extract_constructor({:gadt_ctor, meta, [chain | _]}) do
    name = Keyword.get(meta, :name, "?")

    types =
      case chain do
        {:arrow_chain, _, segments} when is_list(segments) -> Enum.map(segments, &render_type/1)
        other -> [render_type(other)]
      end

    {args, result} =
      case Enum.split(types, -1) do
        {args, [result]} -> {args, result}
        {args, []} -> {args, nil}
      end

    signature =
      case args do
        [] -> "#{name} : #{result}"
        _ -> "#{name} : #{Enum.join(args, " -> ")} -> #{result}"
      end

    %{name: name, signature: signature, arity: length(args), source_line: source_line(meta)}
  end

  defp extract_constructor({_tag, meta, _}) when is_list(meta) do
    name = Keyword.get(meta, :name, "?")
    %{name: name, signature: name, arity: 0, source_line: source_line(meta)}
  end

  defp extract_constructor(_), do: %{name: "?", signature: "?", arity: 0, source_line: nil}

  defp render_adt_signature(name, params, indices) do
    base = if params == "", do: "type #{name}", else: "type #{name}(#{params})"
    # Always render the index list, including the empty one: `indices ()` is
    # how the source spells a non-indexed ADT, and dropping it would make the
    # rendered signature disagree with the declaration it came from.
    base <> " indices (" <> indices <> ")"
  end

  defp render_alias_signature(meta) do
    name = Keyword.get(meta, :name, "Unknown")
    params = render_type_params(Keyword.get(meta, :params, []))
    if params == "", do: "type #{name}", else: "type #{name}(#{params})"
  end

  # -- Shared helpers ----------------------------------------------------------

  # `[{:param, meta, "t"}]` -> `"t"`; used for both type and interface params.
  defp render_type_params(params) when is_list(params) do
    params
    |> Enum.map(fn
      {:param, _meta, name} -> to_string(name)
      other when is_binary(other) -> other
      _ -> "_"
    end)
    |> Enum.join(", ")
  end

  defp render_type_params(_), do: ""

  # Index entries are `name: Type` params, exactly like `params` -- see
  # `type Bounded indices (n: Nat)` in `lib/std/bounded.cure`. They must be
  # rendered from the `:param` node rather than handed to `Printer`, which
  # has no clause for that node kind.
  defp render_indices(indices) when is_list(indices) and indices != [] do
    Enum.map_join(indices, ", ", fn
      {:param, pmeta, name} ->
        case Keyword.get(pmeta, :type) do
          nil -> to_string(name)
          type_ast -> "#{name}: #{render_type(type_ast)}"
        end

      other ->
        render_type(other)
    end)
  end

  defp render_indices(_), do: ""

  # The parser records every node's extent in `:source_info`. Only the start
  # line of the whole node is needed for a source link. Callers always pass a
  # meta keyword list, so there is no non-list clause to guard against.
  defp source_line(meta) when is_list(meta) do
    case Keyword.get(meta, :source_info) do
      %{whole: %{start_line: line}} when is_integer(line) -> line
      _ -> nil
    end
  end

  # Render a parser type-annotation AST to its surface string. The classic
  # `Cure.Types.Type.display/1` was removed with the classic pathway (#18); the
  # shared frontend printer renders the same type nodes (`{:variable, _, "Int"}`,
  # `{:function_call, [name: "List"], [...]}`) verbatim.
  defp render_type(type_ast), do: Printer.quoted_to_string(type_ast)

  # Effects are bare atoms on the `:effects` meta key (e.g. `:io`). Present them
  # in the capitalised surface spelling used in `! Io` signatures.
  defp render_effect(effect) when is_atom(effect),
    do: effect |> Atom.to_string() |> Macro.camelize()

  defp render_effect(effect), do: Printer.quoted_to_string(effect)
end
