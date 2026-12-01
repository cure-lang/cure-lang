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
      title = String.replace_prefix(id, "Cure.", "")

      %{
        module: module,
        default_groups: ~w(Types Callbacks Functions),
        docs: docs_chunk,
        language: __MODULE__,
        id: id,
        title: title,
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
    # `Std.List` -> `lib/std/list.cure`; `Std.Proof.IntMath` ->
    # `lib/std/proof_int_math.cure`; `Std.ActorBehavior` ->
    # `lib/std/actor_behavior.cure`.
    defp source_file_for(module) do
      name = module |> Atom.to_string() |> String.replace_prefix("Cure.", "")
      without_std = String.replace_prefix(name, "Std.", "")

      underscored =
        without_std
        |> String.split(".")
        |> Enum.map_join("_", &Macro.underscore/1)

      basename = name |> String.split(".") |> List.last() |> String.downcase()

      candidates = [
        Path.join(["lib", "std", underscored <> ".cure"]),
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
              id_key: id_key_for(kind),
              default_group: group_for(kind),
              doc_fallback: fn -> nil end,
              extra_annotations: [],
              signature: signature_segments(signature, name, arity),
              source_file: module_data.source_file,
              source_line: Map.get(metadata, :source_line, 1),
              specs: build_specs(kind, signature, metadata),
              type: kind
            }
          end

        _ ->
          false
      end
    end

    defp id_key_for(:function), do: ""
    defp id_key_for(:type), do: "t:"
    defp id_key_for(:callback), do: "c:"

    defp group_for(:function), do: "Functions"
    defp group_for(:type), do: "Types"
    defp group_for(:callback), do: "Callbacks"

    defp signature_segments([sig | _] = sigs, _name, _arity) when is_binary(sig) and sig != "", do: sigs
    defp signature_segments(sig, _name, _arity) when is_binary(sig) and sig != "", do: [sig]
    defp signature_segments(_sig, name, arity), do: ["#{name}/#{arity}"]

    defp build_specs(kind, signature, metadata) do
      base =
        case signature do
          [sig | _] when is_binary(sig) and sig != "" -> sig
          sig when is_binary(sig) and sig != "" -> sig
          _ -> nil
        end

      case {kind, base} do
        {_, nil} ->
          []

        {:type, sig} ->
          ctors = Map.get(metadata, :constructors, [])
          [sig | Enum.map(ctors, &("  " <> &1))]

        {:function, sig} ->
          ["fn " <> sig]

        {:callback, sig} ->
          [sig]
      end
    end

    @impl true
    def autolink_doc(ast, %ExDoc.Autolink{} = config) do
      walk_doc(ast, config)
    end

    def autolink_doc(doc, _config), do: doc

    defp walk_doc(list, config) when is_list(list), do: Enum.map(list, &walk_doc(&1, config))
    defp walk_doc(binary, _config) when is_binary(binary), do: binary
    defp walk_doc({:pre, _, _, _} = ast, _config), do: ast
    defp walk_doc({:a, _, _, _} = ast, _config), do: ast

    defp walk_doc({:code, attrs, [code], meta} = ast, config) when is_binary(code) do
      case resolve_cure_url(code, config) do
        url when is_binary(url) ->
          {:a, [href: url], [{:code, attrs, [code], meta}], %{}}

        nil ->
          ast
      end
    end

    defp walk_doc({tag, attrs, inner, meta}, config) do
      {tag, attrs, walk_doc(inner, config), meta}
    end

    defp walk_doc(other, _config), do: other

    defp resolve_cure_url(code, config) do
      ext = Map.get(config, :ext, ".html")

      case Regex.run(~r{^(.+)/(\d+)$}, code) do
        [_, target, arity_str] ->
          arity = String.to_integer(arity_str)
          resolve_function_url(target, arity, ext, config)

        nil ->
          case parse_module(code, :regular_link) do
            {:module, mod} ->
              if visible_ref?({:module, mod}) do
                "#{Atom.to_string(mod)}#{ext}"
              end

            :error ->
              nil
          end
      end
    end

    defp resolve_function_url(target, arity, ext, config) do
      case parse_target(target) do
        {:local, fun} when not is_nil(config.current_module) ->
          if visible_ref?({:function, config.current_module, fun, arity}) do
            "##{fun}/#{arity}"
          end

        {:remote, mod, fun} ->
          if visible_ref?({:function, mod, fun, arity}) do
            "#{Atom.to_string(mod)}#{ext}##{fun}/#{arity}"
          end

        _ ->
          nil
      end
    end

    defp visible_ref?(ref) do
      # ExDoc returns :limited for modules without docs, but its typespec
      # calls that state :partial. Both mean the reference can be linked.
      ExDoc.Refs.get_visibility(ref) not in [:hidden, :undefined]
    rescue
      _ -> false
    end

    @impl true
    def autolink_spec(spec, _config), do: format_spec(spec)

    @impl true
    def format_spec(spec) when is_binary(spec) do
      highlighted =
        Makeup.highlight_inner_html(spec,
          lexer: Makeup.Lexers.CureLexer,
          formatter_options: [highlight_tag: "span"]
        )

      ~s(<code class="makeup cure">#{highlighted}</code>)
    rescue
      _ -> spec
    end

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

    # `ExDoc.Autolink` strips `/arity` before calling `parse_module_function/1`,
    # while direct callers may pass `"Std.Core.map_ok/2"` or `"map_ok/2"`.
    # Accept both forms.
    @impl true
    def parse_module_function(string) when is_binary(string) do
      case String.split(string, "/") do
        [target] ->
          parse_target(target)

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
          if valid_identifier?(single) do
            {:local, String.to_atom(single)}
          else
            :error
          end

        parts ->
          {fun, mod_parts} = List.pop_at(parts, -1)
          mod_name = Enum.join(mod_parts, ".")

          if valid_identifier?(fun) and valid_module_name?(mod_name) do
            {:remote, cure_module_atom(mod_name), String.to_atom(fun)}
          else
            :error
          end
      end
    end

    @impl true
    def parse_module(string, _mode) when is_binary(string) do
      if valid_module_name?(string) do
        {:module, cure_module_atom(string)}
      else
        :error
      end
    end

    defp cure_module_atom("Cure." <> _ = full), do: String.to_atom(full)
    defp cure_module_atom(name), do: String.to_atom("Cure." <> name)

    defp valid_module_name?(string) do
      String.contains?(string, ".") and
        String.match?(string, ~r/^[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)+$/)
    end

    defp valid_identifier?(string) do
      String.match?(string, ~r/^[a-z_][a-zA-Z0-9_?!]*$/)
    end

    @impl true
    def try_autoimported_function(_name, _arity, _mode, _config, _original_text), do: nil

    @impl true
    def try_builtin_type(_name, _arity, _mode, _config, _original_text), do: nil
  end
end
