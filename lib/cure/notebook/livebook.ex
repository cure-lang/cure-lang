defmodule Cure.Notebook.Livebook do
  @moduledoc """
  Bidirectional converter between Cure notebooks (`.cure.md`) and Elixir
  Livebook notebooks (`.livemd`).

  ## Exporting to Livebook (`to_livemd/2`)

  Turns any `.cure.md` document into a ready-to-open `.livemd` file:

    * Preserves all Markdown prose, headings, lists, and non-Cure fences.
    * Inserts a Livebook Setup cell installing `:cure` and `:kino` and
      calling `use Cure.Livebook, reset: true`.
    * Converts each `cure` fenced block into either:
      * a `Cure.Livebook.SmartCell` (`mode: :smart_cell`, the default) —
        giving you Livebook's collaborative editor and toolbar for cell tags, or
      * an Elixir cell using the `~CURE` sigil (`mode: :sigil`).

  ## Importing from Livebook (`from_livemd/1`)

  Converts a `.livemd` file back into a `.cure.md` notebook:

    * Unwraps `Cure.Livebook.SmartCell` cells and `~CURE` / `Cure.Livebook.eval`
      cells back into ` ```cure [tags] ``` ` fences.
    * Drops Livebook metadata comments (`<!-- livebook:{...} -->`), persisted
      output blocks, and the `Mix.install` setup block.
  """

  alias Cure.Doc.Snippets

  @smart_cell_kind "Elixir.Cure.Livebook.SmartCell"

  @doc """
  Convert a `.cure.md` Markdown string into an Elixir Livebook `.livemd` string.

  Options:

    * `:mode` -- `:smart_cell` (default) or `:sigil`.
    * `:include_setup` -- whether to emit the Livebook `Mix.install` setup
      section (default `true`).
    * `:cure_dep` -- Elixir source string for the `:cure` dependency in
      `Mix.install` (default `"{:cure, \\"~> 0.41\\"}"`).
    * `:kino_dep` -- Elixir source string for `:kino` (default `"{:kino, \\"~> 0.14\\"}"`).
    * `:session` -- default Cure Livebook session name (default `"default"`).
  """
  @spec to_livemd(String.t(), keyword()) :: String.t()
  def to_livemd(markdown, opts \\ []) when is_binary(markdown) do
    mode = Keyword.get(opts, :mode, :smart_cell)
    include_setup? = Keyword.get(opts, :include_setup, true)
    session = Keyword.get(opts, :session, "default")

    {title_line, rest_lines} = split_leading_title(String.split(markdown, "\n"))

    body =
      rest_lines
      |> transform_cure_fences(mode, session)
      |> Enum.join("\n")
      |> String.trim_leading("\n")

    parts =
      [
        title_line || "# Cure Notebook",
        if(include_setup?, do: setup_block(mode, opts), else: nil),
        body
      ]
      |> Enum.reject(&(&1 in [nil, ""]))

    Enum.join(parts, "\n\n") <> "\n"
  end

  @doc """
  Convert an Elixir Livebook `.livemd` string back into a `.cure.md` notebook.
  """
  @spec from_livemd(String.t()) :: String.t()
  def from_livemd(livemd) when is_binary(livemd) do
    livemd
    |> String.split("\n")
    |> parse_livemd_lines([])
    |> Enum.reverse()
    |> Enum.join("\n")
    |> String.replace(~r/\n{3,}/, "\n\n")
    |> String.trim()
    |> Kernel.<>("\n")
  end

  @doc """
  Compute the default `.livemd` output path for a `.cure.md` notebook.

      iex> Cure.Notebook.Livebook.livemd_path_for("examples/tour.cure.md")
      "examples/tour.livemd"
  """
  @spec livemd_path_for(Path.t()) :: Path.t()
  def livemd_path_for(path) when is_binary(path) do
    base =
      case String.replace_suffix(path, ".cure.md", "") do
        ^path -> Path.rootname(path, Path.extname(path))
        stripped -> stripped
      end

    base <> ".livemd"
  end

  @doc """
  Compute the default `.cure.md` output path for a `.livemd` notebook.

      iex> Cure.Notebook.Livebook.cure_md_path_for("examples/tour.livemd")
      "examples/tour.cure.md"
  """
  @spec cure_md_path_for(Path.t()) :: Path.t()
  def cure_md_path_for(path) when is_binary(path) do
    base =
      case String.replace_suffix(path, ".livemd", "") do
        ^path -> Path.rootname(path, Path.extname(path))
        stripped -> stripped
      end

    base <> ".cure.md"
  end

  # -- to_livemd internals -----------------------------------------------------

  defp split_leading_title(lines) do
    case Enum.drop_while(lines, &(String.trim(&1) == "")) do
      ["# " <> _ = title | rest] -> {title, rest}
      other -> {nil, other}
    end
  end

  defp setup_block(mode, opts) do
    cure_dep = Keyword.get(opts, :cure_dep, ~s({:cure, "~> 0.41"}))
    kino_dep = Keyword.get(opts, :kino_dep, ~s({:kino, "~> 0.14"}))

    deps =
      if mode == :smart_cell do
        "  #{cure_dep},\n  #{kino_dep}"
      else
        "  #{cure_dep},\n  #{kino_dep}"
      end

    """
    ```elixir
    Mix.install([
    #{deps}
    ])

    use Cure.Livebook, reset: true
    ```
    """
    |> String.trim_trailing()
  end

  defp transform_cure_fences(lines, mode, session) do
    do_transform(lines, mode, session, [])
    |> Enum.reverse()
  end

  defp do_transform([], _mode, _session, acc), do: acc

  defp do_transform([line | rest], mode, session, acc) do
    case match_cure_fence_open(line) do
      {:ok, fence, info} ->
        {code_lines, remaining} = collect_until_fence_close(rest, fence, [])
        code = Enum.join(code_lines, "\n")
        tags = Snippets.tags(info)
        rendered = render_livebook_cell(code, tags, mode, session)
        do_transform(remaining, mode, session, [rendered | acc])

      :nomatch ->
        do_transform(rest, mode, session, [line | acc])
    end
  end

  defp match_cure_fence_open(line) do
    trimmed = String.trim_leading(line)

    case Regex.run(~r/^(`{3,}|~{3,})\s*cure(?:\s+(.*))?$/, trimmed) do
      [_, fence] -> {:ok, fence, "cure"}
      [_, fence, extra] -> {:ok, fence, "cure " <> String.trim(extra)}
      _ -> :nomatch
    end
  end

  defp collect_until_fence_close([], _fence, acc), do: {Enum.reverse(acc), []}

  defp collect_until_fence_close([line | rest], fence, acc) do
    if String.trim(line) == fence do
      {Enum.reverse(acc), rest}
    else
      collect_until_fence_close(rest, fence, [line | acc])
    end
  end

  defp render_livebook_cell(code, tags, :smart_cell, session) do
    {cell_mode, expect_error} = tags_to_smart_cell_mode(tags)

    attrs = %{
      "assign_to" => "",
      "expect_error" => expect_error,
      "mode" => cell_mode,
      "session" => session,
      "source" => code
    }

    meta = %{
      "attrs" => attrs,
      "chunks" => nil,
      "kind" => @smart_cell_kind,
      "livebook_object" => "smart_cell"
    }

    elixir_src = smart_cell_source(attrs)

    """
    <!-- livebook:#{JSON.encode!(meta)} -->

    ```elixir
    #{elixir_src}
    ```
    """
    |> String.trim_trailing()
  end

  defp render_livebook_cell(code, tags, :sigil, session) do
    elixir_src =
      cond do
        session != "default" ->
          opts =
            [session: session]
            |> then(fn o ->
              tag_list = tags |> MapSet.to_list() |> Enum.sort()
              if tag_list == [], do: o, else: Keyword.put(o, :tags, tag_list)
            end)

          "Cure.Livebook.eval(#{inspect_heredoc(code)}, #{inspect(opts)})"

        expect_code = expected_error_tag(tags) ->
          "Cure.Livebook.eval(#{inspect_heredoc(code)}, tags: [#{inspect(expect_code)}])"

        true ->
          mods =
            ""
            |> then(fn m -> if MapSet.member?(tags, "silent"), do: m <> "s", else: m end)
            |> then(fn m -> if MapSet.member?(tags, "skip"), do: m <> "k", else: m end)

          if String.contains?(code, ~s(""")) do
            tag_list = tags |> MapSet.to_list() |> Enum.sort()

            if tag_list == [] do
              "Cure.Livebook.eval(#{inspect(code)})"
            else
              "Cure.Livebook.eval(#{inspect(code)}, tags: #{inspect(tag_list)})"
            end
          else
            "~CURE\"\"\"\n#{code}\n\"\"\"#{mods}"
          end
      end

    "```elixir\n#{elixir_src}\n```"
  end

  defp tags_to_smart_cell_mode(tags) do
    cond do
      MapSet.member?(tags, "skip") -> {"skip", ""}
      MapSet.member?(tags, "silent") -> {"silent", ""}
      code = expected_error_tag(tags) -> {"expect_error", code}
      true -> {"normal", ""}
    end
  end

  defp expected_error_tag(tags) do
    case tags |> Enum.filter(&Regex.match?(~r/^E\d{3}$/, &1)) |> Enum.sort() do
      [code] -> code
      _ -> nil
    end
  end

  defp smart_cell_source(attrs) do
    if Code.ensure_loaded?(Cure.Livebook.SmartCell) do
      apply(Cure.Livebook.SmartCell, :to_source, [attrs])
    else
      fallback_smart_cell_source(attrs)
    end
  end

  defp fallback_smart_cell_source(attrs) do
    source = attrs["source"] || ""
    session = attrs["session"] || "default"
    mode = attrs["mode"] || "normal"
    expect_error = attrs["expect_error"] || ""

    tags =
      case mode do
        "silent" -> ["silent"]
        "skip" -> ["skip"]
        "expect_error" when expect_error != "" -> [expect_error]
        _ -> []
      end

    opts =
      []
      |> then(fn o -> if session != "default", do: Keyword.put(o, :session, session), else: o end)
      |> then(fn o -> if tags != [], do: Keyword.put(o, :tags, tags), else: o end)

    literal = inspect_heredoc(source)

    if opts == [] do
      "Cure.Livebook.eval(#{literal})"
    else
      "Cure.Livebook.eval(#{literal}, #{inspect(opts)})"
    end
  end

  defp inspect_heredoc(source) do
    if String.contains?(source, "\n") and not String.contains?(source, ~s(""")) do
      escaped = String.replace(source, "\\", "\\\\")
      ~s("""\n#{escaped}\n""")
    else
      inspect(source)
    end
  end

  # -- from_livemd internals ---------------------------------------------------

  defp parse_livemd_lines([], acc), do: acc

  defp parse_livemd_lines([line | rest], acc) do
    trimmed = String.trim(line)

    case parse_livebook_comment(trimmed) do
      {:ok, %{"livebook_object" => "smart_cell", "kind" => @smart_cell_kind, "attrs" => attrs}} ->
        # Skip the generated ```elixir ... ``` block right after the smart cell comment.
        remaining = skip_next_elixir_fence(rest)
        fence = smart_cell_attrs_to_cure_fence(attrs)
        parse_livemd_lines(remaining, [fence | acc])

      {:ok, %{"output" => true}} ->
        # Drop persisted Livebook output block.
        remaining = skip_next_fence(rest)
        parse_livemd_lines(remaining, acc)

      {:ok, _other_meta} ->
        # Drop other Livebook metadata comments (persist_outputs, break_markdown, etc.).
        parse_livemd_lines(rest, acc)

      :nomatch ->
        if Regex.match?(~r/^`{3,}\s*elixir\s*$/, trimmed) do
          {code_lines, remaining} = collect_until_fence_close(rest, "```", [])
          code = Enum.join(code_lines, "\n")

          if setup_cell?(code) do
            parse_livemd_lines(remaining, acc)
          else
            case unwrap_cure_elixir_cell(code) do
              {:ok, cure_fence} ->
                parse_livemd_lines(remaining, [cure_fence | acc])

              :nomatch ->
                parse_livemd_lines(remaining, ["```elixir\n#{code}\n```" | acc])
            end
          end
        else
          parse_livemd_lines(rest, [line | acc])
        end
    end
  end

  defp parse_livebook_comment("<!-- livebook:" <> rest) do
    case String.split(rest, " -->", parts: 2) do
      [json, _] ->
        case JSON.decode(json) do
          {:ok, map} when is_map(map) -> {:ok, map}
          _ -> :nomatch
        end

      _ ->
        :nomatch
    end
  end

  defp parse_livebook_comment(_), do: :nomatch

  defp skip_next_elixir_fence(lines) do
    case Enum.drop_while(lines, &(String.trim(&1) == "")) do
      [open | rest] ->
        if Regex.match?(~r/^`{3,}\s*elixir\s*$/, String.trim(open)) do
          {_code, remaining} = collect_until_fence_close(rest, "```", [])
          remaining
        else
          [open | rest]
        end

      [] ->
        []
    end
  end

  defp skip_next_fence(lines) do
    case Enum.drop_while(lines, &(String.trim(&1) == "")) do
      [open | rest] ->
        case Regex.run(~r/^(`{3,})/, String.trim(open)) do
          [_, fence] ->
            {_code, remaining} = collect_until_fence_close(rest, fence, [])
            remaining

          _ ->
            [open | rest]
        end

      [] ->
        []
    end
  end

  defp smart_cell_attrs_to_cure_fence(attrs) do
    source = attrs["source"] || ""

    tag =
      case attrs["mode"] do
        "silent" ->
          " silent"

        "skip" ->
          " skip"

        "expect_error" ->
          code = String.trim(attrs["expect_error"] || "")
          if code != "", do: " " <> code, else: ""

        _ ->
          ""
      end

    "```cure#{tag}\n#{source}\n```"
  end

  defp setup_cell?(code) do
    String.contains?(code, "Mix.install(") and String.contains?(code, "Cure.Livebook")
  end

  defp unwrap_cure_elixir_cell(code) do
    trimmed = String.trim(code)

    case Regex.run(~r/^~CURE"""\n(.*)\n"""([a-z]*)$/s, trimmed) do
      [_, body, mods] ->
        tags =
          []
          |> then(fn t -> if String.contains?(mods, "s"), do: ["silent" | t], else: t end)
          |> then(fn t -> if String.contains?(mods, "k"), do: ["skip" | t], else: t end)
          |> Enum.reverse()

        tag_suffix = if tags == [], do: "", else: " " <> Enum.join(tags, " ")
        {:ok, "```cure#{tag_suffix}\n#{body}\n```"}

      _ ->
        unwrap_cure_eval_call(trimmed)
    end
  end

  defp unwrap_cure_eval_call(trimmed) do
    case Code.string_to_quoted(trimmed) do
      {:ok, {{:., _, [{:__aliases__, _, [:Cure, :Livebook]}, fun]}, _, args}}
      when fun in [:eval, :eval!] ->
        extract_eval_args(args)

      {:ok, {:=, _, [_, {{:., _, [{:__aliases__, _, [:Cure, :Livebook]}, fun]}, _, args}]}}
      when fun in [:eval, :eval!] ->
        extract_eval_args(args)

      _ ->
        :nomatch
    end
  end

  defp extract_eval_args([source]) when is_binary(source) do
    {:ok, "```cure\n#{String.trim_trailing(source, "\n")}\n```"}
  end

  defp extract_eval_args([source, opts]) when is_binary(source) and is_list(opts) do
    tags =
      case Keyword.get(opts, :tags) do
        list when is_list(list) -> Enum.map(list, &to_string/1)
        _ -> []
      end

    tag_suffix = if tags == [], do: "", else: " " <> Enum.join(tags, " ")
    {:ok, "```cure#{tag_suffix}\n#{String.trim_trailing(source, "\n")}\n```"}
  end

  defp extract_eval_args(_), do: :nomatch
end
