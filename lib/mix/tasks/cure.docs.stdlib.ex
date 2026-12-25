defmodule Mix.Tasks.Cure.Docs.Stdlib do
  @moduledoc """
  Generate standalone ExDoc HTML documentation for the Cure standard library
  only (separate from the Elixir compiler modules).

      mix cure.docs.stdlib
      mix cure.docs.stdlib -o doc/stdlib

  The generated site:

    * contains **only** the `Cure.Std.*` modules from the active stdlib
      generation (zero Elixir compiler modules);
    * uses Cure's warm orange ExDoc theme (`Cure.Doc.ExDoc.Theme`);
    * groups modules in the sidebar identically to `https://cure-lang.org/stdlib`
      (`Cure.Doc.StdlibGroups`);
    * highlights Cure keywords (`type`, `proof`, `fn`, `interface`, `indices`,
      etc.) in both fenced code blocks and declaration signatures.
  """

  use Mix.Task

  alias Cure.Doc.ExDoc.Theme
  alias Cure.Doc.StdlibGroups

  @shortdoc "Generate standalone ExDoc HTML for the Cure standard library only"
  @default_output "doc/stdlib"
  @source_url "https://github.com/cure-lang/cure-lang"

  @impl Mix.Task
  def run(args) do
    unless Code.ensure_loaded?(ExDoc) do
      Mix.raise("ex_doc is not loaded; run in MIX_ENV=dev or MIX_ENV=test")
    end

    {opts, _rest, invalid} = OptionParser.parse(args, strict: [output: :string], aliases: [o: :output])

    if invalid != [] do
      Mix.raise("invalid options: #{inspect(invalid)}")
    end

    output = Keyword.get(opts, :output, @default_output)
    beam_dir = active_stdlib_beam_dir!()

    # Start `:ex_doc` (which owns the `ExDoc.Refs` ETS table) and `:makeup_cure`
    # so `Makeup.Lexers.CureLexer` is registered for code and spec highlighting.
    Application.ensure_all_started(:ex_doc)
    Application.ensure_all_started(:makeup_cure)
    :code.add_patha(String.to_charlist(beam_dir))

    version = Cure.version()

    ex_doc_opts = [
      output: output,
      main: "api-reference",
      proglang: Cure.Doc.ExDoc.Language,
      formatters: ["html"],
      source_url: @source_url,
      source_ref: "v#{version}",
      canonical: "https://cure-lang.org/stdlib",
      authors: ["Aleksei Matiushkin"],
      groups_for_modules: StdlibGroups.ex_doc_groups(),
      before_closing_head_tag: &Theme.head_html/1,
      before_closing_body_tag: &Theme.body_html/1
    ]

    Mix.shell().info("Generating Cure Standard Library docs into #{output}...")
    remove_stale_indexes!(output)
    apply(ExDoc, :generate, ["Cure Standard Library", version, [beam_dir], ex_doc_opts])
    Mix.shell().info("View stdlib docs at \"#{Path.join(output, "index.html")}\"")
  end

  defp remove_stale_indexes!(output) do
    # ExDoc discovers these indexes with a wildcard. Phoenix-digested copies
    # left by a previous deployment can sort before the freshly generated file.
    for index <- ~w(sidebar_items search_data),
        path <- Path.wildcard(Path.join([output, "dist", "#{index}-*.js{,.gz}"])) do
      File.rm!(path)
    end
  end

  defp active_stdlib_beam_dir! do
    [Cure.Stdlib.Paths.build_beam_dir(Mix.env(), System.pid()), "_build/cure/ebin", "priv/ebin"]
    |> Enum.uniq()
    |> Enum.map(&Cure.Compiler.Artifacts.Writer.resolve/1)
    |> Enum.find(fn dir ->
      File.dir?(dir) and Path.wildcard(Path.join(dir, "Cure.Std.*.beam")) != []
    end)
    |> case do
      nil ->
        Mix.raise("no compiled Cure.Std.*.beam files found; run `mix cure.compile_stdlib` first")

      dir ->
        dir
    end
  end
end
