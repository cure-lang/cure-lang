defmodule Cure.Doc.ExDoc.Language do
  @moduledoc """
  `ExDoc.Language` implementation for Cure.

  `ex_doc` calls into the `language` module stored on every
  `ExDoc.ModuleNode` -- `autolink_doc/2` before rendering, and
  `highlight_info/0` when highlighting fenced code. The default retriever
  resolves that module through `ExDoc.Language.get/2`, which only knows
  `:elixir` and `:erlang`; Cure therefore needs its own implementation.

  This module is registered by the vendored `ex_doc` patch
  (`vendor/ex_doc/lib/ex_doc/language.ex`), which adds:

      def get(:cure, _module), do: {:ok, Cure.Doc.ExDoc.Language}

  With that clause in place, `ExDoc.Retriever` resolves Cure modules through
  the normal path and no custom retriever is needed.

  ## Scope

  Cure docstrings are Markdown with `cure` fenced blocks, so:

    * `highlight_info/0` points at `Makeup.Lexers.CureLexer`, which
      `makeup_cure` already provides.
    * `autolink_doc/2` is a no-op. `ex_doc`'s autolinker is built around
      Elixir/Erlang reference syntax; Cure cross-references are resolved
      earlier, by `Cure.Doc.Refs`, which rewrites inline-code spans into real
      Markdown links before `ex_doc` ever sees them.
    * The spec/type callbacks return empty results, because Cure's `Docs`
      chunk carries a rendered signature string rather than a typespec AST.

  The remaining callbacks exist to satisfy the behaviour; each returns the
  neutral value its caller already handles.

  ## Compilation without ex_doc

  `ex_doc` is a `:dev`/`:test`-only dependency, so this module is compiled
  only when it is present. Consumers of the `:cure` package never load it.
  """

  if Code.ensure_loaded?(ExDoc.Language) do
    @behaviour ExDoc.Language

    # `ExDoc.Retriever.get_module/2` calls this to build the `ExDoc.ModuleNode`.
    # Returning `false` -- as an earlier revision did -- makes the retriever skip
    # the module entirely, which is why only a handful of stdlib pages appeared.
    #
    # Unlike `ExDoc.Language.Erlang`, no abstract code is required: everything
    # needed is in the `Docs` chunk that `Cure.Doc.Chunk` attaches.
    @impl true
    def module_data(module, docs_chunk, _config) do
      id = Atom.to_string(module)

      %{
        module: module,
        default_groups: ~w(Types Callbacks Functions),
        docs: docs_chunk,
        language: __MODULE__,
        id: id,
        title: id,
        type: :module,
        source_line: 1,
        source_file: source_file_for(module),
        source_basedir: File.cwd!(),
        nesting_info: nil,
        private: %{}
      }
    end

    # `ExDoc.Retriever.generate_node/3` calls `Path.relative_to_cwd/1` on this
    # value, which raises `FunctionClauseError` on `nil`. It must be a real
    # path, and the honest one is the `.cure` source the beam was built from:
    # that is what a "View source" link should point at.
    #
    # `Std.List` -> `lib/std/list.cure`; a namespaced module falls back to its
    # basename, which is the stdlib's on-disk convention.
    defp source_file_for(module) do
      name = module |> Atom.to_string() |> String.replace_prefix("Cure.", "")
      basename = name |> String.split(".") |> List.last() |> String.downcase()

      candidates = [
        Path.join(["lib", "std", basename <> ".cure"]),
        Path.join(["lib", "std", String.downcase(name) <> ".cure"])
      ]

      Enum.find(candidates, hd(candidates), &File.exists?/1)
    end

    # One `ExDoc.DocNode` per `Docs` entry.
    #
    # `signature` here is a **list of segments**, not a binary.
    # `ExDoc.Retriever.get_doc/7` passes it to `signature/1`, which is
    # `defp signature(list) when is_list(list), do: Enum.join(list, " ")`, and
    # the joined binary is what lands on `DocNode.signature`. The *node* field
    # is a binary; this intermediate is not.
    @impl true
    def doc_data(entry, module_data) do
      case entry do
        {{kind, name, arity}, _anno, signature, doc, metadata}
        when kind in [:function, :type, :callback] ->
          if doc == :hidden do
            false
          else
            %{
              id_key: "#{kind}-#{name}-#{arity}",
              default_group: group_for(kind),
              doc_fallback: fn -> nil end,
              extra_annotations: [],
              signature: signature_segments(signature, name, arity),
              source_file: module_data.source_file,
              source_line: Map.get(metadata, :source_line, 1),
              specs: [],
              type: kind
            }
          end

        _ ->
          false
      end
    end

    defp group_for(:function), do: "Functions"
    defp group_for(:type), do: "Types"
    defp group_for(:callback), do: "Callbacks"

    defp signature_segments(sig, _name, _arity) when is_binary(sig) and sig != "", do: [sig]
    defp signature_segments(_sig, name, arity), do: ["#{name}/#{arity}"]

    @impl true
    def autolink_doc(doc, _config), do: doc

    @impl true
    def autolink_spec(_spec, _config), do: []

    @impl true
    def format_spec(_spec), do: []

    @impl true
    def highlight_info do
      %{
        language_name: "cure",
        lexer: Makeup.Lexers.CureLexer,
        opts: []
      }
    end

    @impl true
    def format_spec_attribute(_node), do: ""

    # `Std.Core.map_ok/2` -> `{:remote, Std.Core, :map_ok}`; `map_ok/2` ->
    # `{:local, :map_ok}`. Used by `ex_doc`'s autolinker, which Cure does not
    # rely on, but the callback must still answer correctly.
    @impl true
    def parse_module_function(string) when is_binary(string) do
      case String.split(string, "/") do
        [target, arity] ->
          case Integer.parse(arity) do
            {_n, ""} -> parse_target(target)
            _ -> :error
          end

        _ ->
          :error
      end
    end

    defp parse_target(target) do
      case String.split(target, ".") do
        [single] ->
          {:local, String.to_atom(single)}

        parts ->
          {fun, mod_parts} = List.pop_at(parts, -1)
          {:remote, Module.concat(mod_parts), String.to_atom(fun)}
      end
    end

    @impl true
    def parse_module(string, _mode) when is_binary(string) do
      if String.contains?(string, ".") do
        {:module, Module.concat(String.split(string, "."))}
      else
        :error
      end
    end

    @impl true
    def try_autoimported_function(_name, _arity, _mode, _config, _original_text), do: nil

    @impl true
    def try_builtin_type(_name, _arity, _mode, _config, _original_text), do: nil
  end
end
