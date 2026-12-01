defmodule Cure.Doc.Chunk do
  @moduledoc """
  Builds the EEP-48 `Docs` chunk for a compiled Cure module.

  Cure modules are compiled by `Cure.Compiler.BeamWriter`, which drives
  `:compile.forms/2` directly. That path does not produce documentation,
  so every `Cure.Std.*.beam` used to ship opaque: consumers such as
  `cure doc`, the website's `/stdlib` browser, and the REPL all had to
  re-lex and re-parse the `.cure` sources to recover the docstrings.

  This module closes that gap by assembling the standard EEP-48
  `docs_v1` tuple and handing it to `:compile.forms/2` as an extra
  chunk. Once a beam carries the chunk, `Code.fetch_docs/1` and
  `:beam_lib.chunks(beam, ['Docs'])` return the documentation directly,
  which is exactly what `ex_doc` consumes.

  ## Chunk format

  EEP-48 defines the payload as a single Erlang term:

      {docs_v1, Anno, Language, Format, ModuleDoc, Metadata, Entries}

    * `Anno` -- `:erl_anno` for the module, or `:none`.
    * `Language` -- `:cure`. `Code.fetch_docs/1` returns it verbatim, so
      downstream tooling can dispatch on it.
    * `Format` -- `"text/markdown"`. Cure docstrings are Markdown.
    * `ModuleDoc` -- the module docstring, `:none` when absent, or
      `:hidden` when the module is deliberately undocumented.
    * `Metadata` -- a map; currently `%{}`.
    * `Entries` -- `{ {Kind, Name, Arity}, Anno, Signature, Doc, Metadata }`
      where `Kind` is `:function`, `:type`, or `:callback`.

  ## Attaching the chunk

  `:compile.forms/2` takes the chunk through the `:extra_chunks` option.
  The chunk **id must be a binary**, not a charlist or an atom:
  `beam_asm:chunk/2` guards on `byte_size(Id) =:= 4`, and anything else
  crashes the compiler with `:function_clause` rather than reporting an
  error. The payload is a plain `:erlang.term_to_binary/1` of the tuple;
  no manual compression is needed.

      :compile.forms(forms,
        [:binary, :return_errors, :return_warnings,
         {:extra_chunks, [{"Docs", Cure.Doc.Chunk.encode(doc_map)}]}])

  ## Interface mapping

  Cure spells type classes `interface`. EEP-48 has no such kind, and
  `ex_doc` renders `:callback` entries in a separate "Callbacks" group,
  which is the closest structural match. Interfaces are therefore
  emitted as `:callback`.
  """

  @language :cure
  # EEP-48 specifies `Format :: binary()` (e.g. `<<"text/markdown">>`), and
  # `ExDoc.DocAST.parse!/3` matches strictly on `"text/markdown"`.
  @format "text/markdown"
  @chunk_id "Docs"

  @typedoc "A `docs_v1` entry as defined by EEP-48."
  @type entry ::
          {{:function | :type | :callback, atom(), non_neg_integer()}, term(), [binary()],
           %{optional(String.t()) => binary()} | :none | :hidden, map()}

  @doc """
  Encode an extracted doc map as a `Docs` chunk payload.

  Takes the map produced by `Cure.Doc.Extractor.extract/1` and returns
  the binary to hand to `:compile.forms/2` via `:extra_chunks`.

  Returns `nil` when `doc_map` carries no module name, so callers can
  skip attaching a chunk for an unparsed or anonymous module.
  """
  def encode(%{module: module} = doc_map) when is_binary(module) and module != "Unknown" do
    doc_map
    |> docs_tuple()
    |> :erlang.term_to_binary()
  end

  def encode(_), do: nil

  @doc """
  Build the `docs_v1` tuple (unencoded) for `doc_map`.

  Exposed for tests and for consumers that want the term rather than
  the serialised chunk.
  """
  @spec docs_tuple(map()) :: tuple()
  def docs_tuple(%{module: module} = doc_map) when is_binary(module) do
    {chunk_literal(), module_anno(doc_map), @language, @format, module_doc(doc_map), %{}, entries(doc_map)}
  end

  # The `Anno` slot must be a real `:erl_anno`, not `:none`.
  # `ExDoc.Retriever.anno_file/2` calls `:erl_anno.file/1`, which raises
  # `ArgumentError` on `:none`:
  #
  #     (stdlib) erl_anno.erl: :erl_anno.anno_info(:none, :file)
  #
  # `Code.fetch_docs/1` tolerates `:none`, so this only surfaces through a
  # consumer that reads the raw chunk.
  defp module_anno(doc_map) do
    line = Map.get(doc_map, :module_line) || 1
    :erl_anno.set_line(:erl_anno.new(0), line)
  end

  @doc """
  The chunk id `:compile.forms/2` expects.

  A binary, not a charlist -- see the module docstring.
  """
  @spec chunk_id() :: binary()
  def chunk_id, do: @chunk_id

  @doc """
  Compiler options that attach `payload` as a `Docs` chunk.

  Merged into the option list `BeamWriter` already builds.
  """
  @spec compile_opts(binary()) :: keyword()
  def compile_opts(payload) when is_binary(payload) do
    [extra_chunks: [{@chunk_id, payload}]]
  end

  # -- Assembly ----------------------------------------------------------------

  defp module_doc(doc_map) do
    case Map.get(doc_map, :module_doc) do
      doc when is_binary(doc) and doc != "" -> %{"en" => doc}
      _ -> :none
    end
  end

  defp entries(doc_map) do
    types = Enum.map(Map.get(doc_map, :types, []), &type_entry/1)

    callbacks =
      Enum.map(Map.get(doc_map, :protocols, []), &callback_entry/1) ++
        Enum.flat_map(Map.get(doc_map, :protocols, []), &interface_method_entries/1)

    functions = Enum.map(Map.get(doc_map, :functions, []), &function_entry/1)

    types ++ callbacks ++ functions
  end

  defp function_entry(fn_doc) do
    name = to_atom(Map.get(fn_doc, :name))
    arity = Map.get(fn_doc, :arity) || length(Map.get(fn_doc, :params, []))

    {{:function, name, arity}, anno(fn_doc), signature(fn_doc), doc(fn_doc), metadata(fn_doc)}
  end

  defp type_entry(type_doc) do
    name = to_atom(Map.get(type_doc, :name))
    arity = constructor_arity(type_doc)

    {{:type, name, arity}, anno(type_doc), signature(type_doc), doc(type_doc), metadata(type_doc)}
  end

  defp callback_entry(proto_doc) do
    name = to_atom(Map.get(proto_doc, :name))
    arity = type_param_arity(Map.get(proto_doc, :type_params))

    {{:callback, name, arity}, anno(proto_doc), signature(proto_doc), doc(proto_doc), metadata(proto_doc)}
  end

  # `type_params` is a rendered string (`"t"`, `"t, e"`) as produced by
  # `Cure.Doc.Extractor`. Older callers passed a list, so both shapes are
  # accepted; an empty string means no parameters.
  defp type_param_arity(params) when is_binary(params) do
    case String.trim(params) do
      "" -> 0
      trimmed -> length(String.split(trimmed, ","))
    end
  end

  defp type_param_arity(params) when is_list(params), do: length(params)
  defp type_param_arity(_), do: 0

  # An interface's methods are documented under the interface itself, but
  # surfacing them as `:function` entries keeps them searchable. They are
  # emitted with the interface name in the metadata so a renderer can
  # group them back together.
  defp interface_method_entries(proto_doc) do
    Enum.map(Map.get(proto_doc, :methods, []), fn method ->
      name = to_atom(Map.get(method, :name))
      arity = Map.get(method, :arity) || length(Map.get(method, :params, []))

      {{:function, name, arity}, anno(method), signature(method), doc(method),
       metadata(method) |> Map.put(:interface, Map.get(proto_doc, :name))}
    end)
  end

  defp constructor_arity(type_doc), do: type_param_arity(Map.get(type_doc, :type_params))

  defp signature(doc_map) do
    case Map.get(doc_map, :signature) do
      sig when is_binary(sig) and sig != "" -> [sig]
      _ -> []
    end
  end

  defp doc(doc_map) do
    case Map.get(doc_map, :doc) do
      doc when is_binary(doc) and doc != "" -> %{"en" => doc}
      _ -> :none
    end
  end

  defp metadata(doc_map) do
    %{}
    |> maybe_put(:source_line, Map.get(doc_map, :source_line))
    |> maybe_put(:effects, Map.get(doc_map, :effects))
    |> maybe_put(:visibility, Map.get(doc_map, :visibility))
    |> maybe_put(:constructors, constructor_signatures(doc_map))
    |> maybe_put(:extern, if(Map.get(doc_map, :extern), do: true, else: nil))
    |> maybe_put(:clauses, if((Map.get(doc_map, :clauses) || 1) > 1, do: Map.get(doc_map, :clauses), else: nil))
  end

  defp constructor_signatures(%{constructors: ctors}) when is_list(ctors) and ctors != [] do
    Enum.map(ctors, &Map.get(&1, :signature))
  end

  defp constructor_signatures(_), do: nil

  defp maybe_put(map, _key, nil), do: map
  defp maybe_put(map, _key, []), do: map
  defp maybe_put(map, key, value), do: Map.put(map, key, value)

  # EEP-48 keys entries by atom. Cure declaration names are strings, so they
  # have to be interned. The set is closed -- it is exactly the names declared
  # in the module being compiled -- so this cannot grow unboundedly.
  defp to_atom(name) when is_atom(name), do: name
  defp to_atom(name) when is_binary(name), do: String.to_atom(name)
  defp to_atom(other), do: String.to_atom(inspect(other))

  defp anno(%{source_line: line}) when is_integer(line) and line > 0,
    do: :erl_anno.set_line(:erl_anno.new(0), line)

  defp anno(_), do: :erl_anno.new(0)

  # EEP-48 spells the tag as the *atom* `:docs_v1`. Emitting a charlist here is
  # silently tolerated by `Code.fetch_docs/1`, which normalises it, but
  # `ExDoc.Retriever` passes the raw chunk term straight to
  # `ExDoc.Refs.fetch_entries/2`, whose `case` matches on the atom and raises
  # `CaseClauseError` otherwise.
  defp chunk_literal, do: :docs_v1

  # -- Reading back from a BEAM -----------------------------------------------

  @doc """
  Read the EEP-48 `Docs` chunk from a compiled `.beam` file and reconstruct
  the structured module doc map consumed by `CureSite.Stdlib` and other tools.

  Uses `:beam_lib.chunks/2` directly, so the module does not need to be loaded
  and `:cure` does not need to be started.

  Returns `{:ok, doc_map}` or `{:error, reason}`.
  """
  @spec from_beam(Path.t()) :: {:ok, map()} | {:error, term()}
  def from_beam(beam_path) when is_binary(beam_path) do
    case :beam_lib.chunks(String.to_charlist(beam_path), [~c"Docs"]) do
      {:ok, {mod_atom, [{~c"Docs", bin}]}} when is_binary(bin) ->
        tuple = :erlang.binary_to_term(bin)
        decode_tuple(mod_atom, tuple)

      {:error, :beam_lib, reason} ->
        {:error, reason}

      other ->
        {:error, other}
    end
  end

  @doc """
  Decode a `docs_v1` tuple for `mod_atom` into the structured doc map shape.
  """
  @spec decode_tuple(atom(), tuple()) :: {:ok, map()} | {:error, term()}
  def decode_tuple(mod_atom, {:docs_v1, _anno, :cure, _format, module_doc, _meta, entries}) do
    module_name =
      mod_atom
      |> Atom.to_string()
      |> String.replace_prefix("Cure.", "")

    interface_methods =
      entries
      |> Enum.filter(fn
        {{:function, _, _}, _, _, _, meta} -> is_binary(Map.get(meta, :interface))
        _ -> false
      end)
      |> Enum.group_by(fn {_, _, _, _, meta} -> Map.get(meta, :interface) end, &decode_function/1)

    types =
      for {{:type, _name, _arity}, _anno, _sig, _doc, _meta} = entry <- entries do
        decode_type(entry)
      end

    protocols =
      for {{:callback, name, _arity}, _anno, _sig, _doc, _meta} = entry <- entries do
        proto_name = Atom.to_string(name)
        decode_callback(entry, Map.get(interface_methods, proto_name, []))
      end

    functions =
      for {{:function, _name, _arity}, _anno, _sig, _doc, meta} = entry <- entries,
          not Map.has_key?(meta, :interface) do
        decode_function(entry)
      end

    {:ok,
     %{
       module: module_name,
       module_doc: unwrap_doc(module_doc),
       types: types,
       protocols: protocols,
       functions: functions,
       __source_file: source_basename_for(module_name)
     }}
  end

  def decode_tuple(_mod_atom, other), do: {:error, {:unsupported_chunk, other}}

  defp decode_type({{:type, name, arity}, _anno, sig, doc, meta}) do
    ctors =
      meta
      |> Map.get(:constructors, [])
      |> Enum.map(fn ctor_sig -> %{signature: ctor_sig} end)

    %{
      name: Atom.to_string(name),
      arity: arity,
      signature: unwrap_signature(sig),
      doc: unwrap_doc(doc),
      source_line: Map.get(meta, :source_line),
      constructors: ctors
    }
  end

  defp decode_callback({{:callback, name, arity}, _anno, sig, doc, meta}, methods) do
    %{
      name: Atom.to_string(name),
      arity: arity,
      signature: unwrap_signature(sig),
      doc: unwrap_doc(doc),
      source_line: Map.get(meta, :source_line),
      methods: methods
    }
  end

  defp decode_function({{:function, name, arity}, _anno, sig, doc, meta}) do
    %{
      name: Atom.to_string(name),
      arity: arity,
      signature: unwrap_signature(sig),
      doc: unwrap_doc(doc),
      source_line: Map.get(meta, :source_line),
      effects: Map.get(meta, :effects, []),
      visibility: Map.get(meta, :visibility, :public),
      extern: Map.get(meta, :extern, false),
      clauses: Map.get(meta, :clauses, 1)
    }
  end

  defp unwrap_doc(%{"en" => text}) when is_binary(text), do: text
  defp unwrap_doc(text) when is_binary(text), do: text
  defp unwrap_doc(_), do: nil

  defp unwrap_signature([sig | _]) when is_binary(sig), do: sig
  defp unwrap_signature(sig) when is_binary(sig), do: sig
  defp unwrap_signature(_), do: nil

  defp source_basename_for(module_name) do
    module_name
    |> String.replace_prefix("Std.", "")
    |> String.split(".")
    |> Enum.map_join("_", &Macro.underscore/1)
    |> Kernel.<>(".cure")
  end
end
