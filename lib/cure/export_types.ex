defmodule Cure.ExportTypes do
  @moduledoc """
  Cross-language ADT export for Cure projects (v0.32.0).

  Parses `.cure` source files, extracts `type`, `rec`, and `enum`
  container declarations, and emits equivalent schema definitions for a
  target language.

  ## Supported targets

    * `:protobuf` -- proto3 `.proto` files via `Cure.ExportTypes.Protobuf`.
    * `:typescript` -- TypeScript `type` / `interface` declarations via
      `Cure.ExportTypes.TypeScript`.
    * `:rust` -- Rust `struct` / `enum` / `type` declarations via
      `Cure.ExportTypes.Rust`.

  ## Usage

      # Programmatic
      {:ok, [{file, content}, ...]} =
        Cure.ExportTypes.export(".", target: :protobuf, out: "_build/cure/export/protobuf")

  ## Warnings (E068)

  Types that cannot be represented in the target language are replaced by
  a comment in the generated output and an `E068 Export Type Unmappable`
  warning is emitted to stderr. This is a warning, not a hard error:
  partial exports are still useful.
  """

  alias Cure.ExportTypes.{Protobuf, Rust, TypeScript}

  @type target :: :protobuf | :typescript | :rust
  @type type_def :: map()

  @doc """
  Export all type declarations from `.cure` files under `root`.

  ## Options

    * `:target`  -- `:protobuf` (default and only supported target).
    * `:out`     -- output directory. Defaults to `_build/cure/export/<target>`.
    * `:files`   -- explicit list of `.cure` files. When given, overrides the
      automatic `lib/**/*.cure` glob.
    * `:verbose` -- when `true`, prints one line per file processed.

  Returns `{:ok, [{output_path, content}]}` on success. The caller must
  write the returned binaries to disk.
  """
  @spec export(String.t(), keyword()) :: {:ok, [{String.t(), String.t()}]} | {:error, term()}
  def export(root \\ ".", opts \\ []) do
    target = Keyword.get(opts, :target, :protobuf)
    verbose? = Keyword.get(opts, :verbose, false)

    out_dir =
      Keyword.get(opts, :out, Path.join(root, "_build/cure/export/#{target}"))

    files =
      case Keyword.get(opts, :files) do
        nil ->
          root
          |> Cure.Project.source_files_at()
          |> Enum.sort()

        explicit ->
          Enum.sort(explicit)
      end

    if verbose?, do: IO.puts("cure export-types: processing #{length(files)} file(s) -> #{out_dir}")

    type_defs_by_file =
      Enum.flat_map(files, fn file ->
        if verbose?, do: IO.puts("  #{file}")

        case extract_type_defs(file) do
          {:ok, defs} when defs != [] -> [{file, defs}]
          _ -> []
        end
      end)

    outputs =
      Enum.map(type_defs_by_file, fn {source_file, defs} ->
        base = source_file |> Path.basename(".cure") |> Macro.underscore()
        out_file = Path.join(out_dir, emit_filename(target, base))
        content = emit(target, defs, source_file)
        {out_file, content}
      end)

    {:ok, outputs}
  end

  # -- Type extraction -----------------------------------------------------------

  @doc false
  @spec extract_type_defs(String.t()) :: {:ok, [type_def()]} | {:error, term()}
  def extract_type_defs(path) do
    case File.read(path) do
      {:ok, source} ->
        with {:ok, tokens} <-
               Cure.Compiler.Lexer.tokenize(source, file: path, emit_events: false),
             {:ok, ast} <-
               Cure.Compiler.Parser.parse(tokens, file: path, emit_events: false) do
          {:ok, collect_type_defs(ast)}
        else
          {:error, reason} -> {:error, reason}
        end

      {:error, reason} ->
        {:error, {:file_read_error, path, reason}}
    end
  end

  defp collect_type_defs({:block, _, children}) when is_list(children) do
    Enum.flat_map(children, &collect_type_defs/1)
  end

  defp collect_type_defs({:container, meta, body}) when is_list(meta) do
    case Keyword.get(meta, :container_type) do
      :module ->
        Enum.flat_map(body, &collect_type_defs/1)

      :enum ->
        [parse_enum(meta, body)]

      :struct ->
        [parse_record(meta, body)]

      _ ->
        []
    end
  end

  defp collect_type_defs({:type_annotation, meta, body}) when is_list(meta) do
    [parse_type_alias(meta, body)]
  end

  defp collect_type_defs(_), do: []

  # Enum variants are written `type ReplyInference = NoCall | CallContract(List(Syntax), Syntax)`.
  # The parser gives a *bare* variant as `{:variable, _, name}` and a variant
  # *with a payload* as `{:function_call, _, [variant_name, args]}`. The older
  # clause assumed every payload argument was a `{:param, meta, name}` tuple,
  # which is only true for a declaration-shaped payload; a plain type
  # application such as `List(Syntax)` arrives as a `{:variable, _, "Syntax"}`
  # and blew up with a FunctionClauseError that aborted the whole export run.
  # Payloads are therefore read positionally and any non-`param` node is kept
  # verbatim as its own type AST.
  defp parse_enum(meta, variants) do
    name = Keyword.get(meta, :name, "Unknown")
    doc = Keyword.get(meta, :doc)

    variant_defs = Enum.flat_map(variants, &parse_enum_variant/1)

    %{kind: :enum, name: name, doc: doc, variants: variant_defs}
  end

  defp parse_enum_variant({:function_call, _m, [head, args]}) when is_list(args) do
    vname = function_call_name(head)
    payload = if args == [], do: nil, else: payload_of(args)
    [%{name: vname, payload: payload}]
  end

  defp parse_enum_variant({:function_def, m, _}) do
    vname = Keyword.get(m, :name, "?")

    payload =
      case Keyword.get(m, :params, []) do
        [] -> nil
        params -> payload_of(params)
      end

    [%{name: vname, payload: payload}]
  end

  defp parse_enum_variant({:variable, _, vname}) when is_binary(vname), do: [%{name: vname, payload: nil}]

  defp parse_enum_variant(_), do: []

  # One payload argument keeps its own type AST; several become a tuple so the
  # emitter can render a multi-field variant.
  defp payload_of([single]), do: param_type(single)
  defp payload_of(many), do: {:tuple_payload, Enum.map(many, &param_type/1)}

  defp param_type({:param, pm, _pname}) when is_list(pm), do: Keyword.get(pm, :type)
  defp param_type(other), do: other

  defp function_call_name({:variable, _, name}) when is_binary(name), do: name
  defp function_call_name({:function_call, m, _}) when is_list(m), do: Keyword.get(m, :name, "?")
  defp function_call_name(other), do: to_string(other)

  # A `rec` field parses to `{:named_implicit_pat, meta, [type_ast]}` with the
  # field name in `meta[:name]` -- not `{:param, ...}` / `{:field, ...}`, which
  # is what this used to match. Those shapes never appear in a `rec` body, so
  # records exported with **zero fields** and every target emitted an empty
  # struct/interface/message. Both spellings are kept: the old ones in case a
  # declaration-shaped node still reaches here, and the real one.
  defp parse_record(meta, body) do
    name = Keyword.get(meta, :name, "Unknown")
    doc = Keyword.get(meta, :doc)

    fields =
      Enum.flat_map(body, fn
        {:named_implicit_pat, pm, [type_ast]} when is_list(pm) ->
          case Keyword.get(pm, :name) do
            fname when is_binary(fname) -> [%{name: fname, type: type_ast}]
            _ -> []
          end

        {:param, pm, fname} ->
          type_ast = Keyword.get(pm, :type)
          [%{name: fname, type: type_ast}]

        {:field, pm, fname} ->
          type_ast = Keyword.get(pm, :type)
          [%{name: fname, type: type_ast}]

        _ ->
          []
      end)

    %{kind: :record, name: name, doc: doc, fields: fields}
  end

  # A type alias parses to `{:type_annotation, meta, [rhs_ast]}`: the RHS is the
  # node's *children*, not `meta[:rhs]` (which does not exist). Reading the
  # missing key yielded `nil` for every alias, so every target emitted
  # `unknown` / `()` for the right-hand side.
  defp parse_type_alias(meta, body) do
    name = Keyword.get(meta, :name, "Unknown")
    doc = Keyword.get(meta, :doc)

    rhs =
      case body do
        [single] -> single
        many when is_list(many) and many != [] -> many
        _ -> nil
      end

    %{kind: :alias, name: name, doc: doc, rhs: rhs}
  end

  # -- Emission ------------------------------------------------------------------

  defp emit(:protobuf, defs, source_file) do
    Protobuf.emit(defs, source_file: source_file)
  end

  defp emit(:typescript, defs, source_file) do
    TypeScript.emit(defs, source_file: source_file)
  end

  defp emit(:rust, defs, source_file) do
    Rust.emit(defs, source_file: source_file)
  end

  defp emit_filename(:protobuf, base), do: "#{base}.proto"
  defp emit_filename(:typescript, base), do: "#{base}.ts"
  defp emit_filename(:rust, base), do: "#{base}.rs"
end
