defmodule CureSite.Stdlib do
  @moduledoc """
  Compile-time bundle of the Cure standard and trusted libraries, read directly
  from the EEP-48 `Docs` chunks embedded in `priv/ebin/Cure.Std.*.beam` and
  `priv/ebin/Cure.Trusted.*.beam` via `Cure.Doc.Chunk.from_beam/1`.

  Reading the compiled `Docs` chunks means:

    * `:cure` does not need to be started during `:cure_site` compilation,
      and `.cure` sources are never re-lexed or re-parsed;
    * `mix docs`, `cure doc`, and `/stdlib` all read the same documentation
      artifact emitted by the compiler;
    * a fresh `mix phx.server` has zero I/O cost -- every doc map is a
      module attribute in the finished beam.

  Host integration:

    * `modules/0`  -> list of module doc maps, sorted by name
    * `module/1`   -> fetch a single module doc map (or `nil`)
    * `groups/0`   -> ordered `[{group_name, [module_doc_map, ...]}]`
      list produced by applying `@groups_for_modules` to the extracted
      bundle. Modules that do not appear in any group fall into the
      trailing "Other" bucket.
    * `source_url/2` -> GitHub URL for a module (and optional symbol).
  """

  alias Cure.Doc.{Chunk, StdlibGroups}

  @source_base "https://github.com/cure-lang/cure-lang/blob/main/lib/std/"
  @trusted_source_base "https://github.com/cure-lang/cure-lang/blob/main/lib/trusted/"

  # Curated grouping shared with `mix cure.docs.stdlib` via
  # `Cure.Doc.StdlibGroups` so ExDoc and `/stdlib` stay in sync.
  @groups_for_modules StdlibGroups.groups()

  # Discover the compiled stdlib BEAMs at compile time. `priv/ebin` is
  # populated by `mix cure.bundle_stdlib_beams` (content-addressed under
  # `.cure_generations/<sha>/` with `current` pointing at the active
  # generation); `_build/cure/ebin` is checked as a fallback for checkouts
  # that only ran `mix cure.compile_stdlib`.
  @beam_dir [
              Path.expand("../../../priv/ebin", __DIR__),
              Path.expand("../../../_build/cure/ebin", __DIR__)
            ]
            |> Enum.map(&Cure.Compiler.Artifacts.Writer.resolve/1)
            |> Enum.find(&File.dir?/1)

  @beam_files (if is_binary(@beam_dir) and File.dir?(@beam_dir) do
                 ["Cure.Std.*.beam", "Cure.Trusted.*.beam"]
                 |> Enum.flat_map(&Path.wildcard(Path.join(@beam_dir, &1)))
                 |> Enum.sort()
               else
                 []
               end)

  for file <- @beam_files, do: @external_resource(file)

  @modules (for beam <- @beam_files,
                {:ok, %{module: mod} = doc} <- [Chunk.from_beam(beam)],
                is_binary(mod),
                mod != "Unknown",
                String.starts_with?(mod, "Std.") or String.starts_with?(mod, "Trusted.") do
              doc
            end)
           |> Enum.sort_by(& &1.module)

  @doc "Return every extracted Std.* and Trusted.* module, sorted by name."
  @spec modules() :: [map()]
  def modules, do: @modules

  @doc "Fetch a single module doc map (or `nil` when missing)."
  @spec module(String.t()) :: map() | nil
  def module(name) when is_binary(name) do
    Enum.find(@modules, &(&1.module == name))
  end

  @doc """
  Return the curated grouping used by `/stdlib`. The shape is
  `[{group_name, [module_doc_map, ...]}]`. Modules that do not appear
  in any configured group land in a trailing `"Other"` bucket.
  """
  @spec groups() :: [{String.t(), [map()]}]
  def groups do
    by_name = Map.new(@modules, &{&1.module, &1})

    curated =
      @groups_for_modules
      |> Enum.map(fn {name, mods} ->
        {name, Enum.flat_map(mods, fn m -> List.wrap(Map.get(by_name, m)) end)}
      end)
      |> Enum.reject(fn {_, xs} -> xs == [] end)

    declared = Enum.flat_map(@groups_for_modules, fn {_, xs} -> xs end)
    leftover = Enum.reject(@modules, &(&1.module in declared))

    if leftover == [], do: curated, else: curated ++ [{"Other", leftover}]
  end

  @doc """
  Return the GitHub source URL for a module (optionally focussed on a
  symbol anchor). The URL is stable because it points to the file in
  `lib/std/` on `main`.
  """
  @spec source_url(map() | String.t(), String.t() | nil) :: String.t()
  def source_url(module, symbol \\ nil)

  def source_url(%{module: "Trusted." <> _, __source_file: file}, symbol),
    do: build_source_url(@trusted_source_base, file, symbol)

  def source_url(%{__source_file: file}, symbol),
    do: build_source_url(@source_base, file, symbol)

  def source_url(name, symbol) when is_binary(name) do
    case module(name) do
      %{__source_file: _} = mod -> source_url(mod, symbol)
      _ -> @source_base
    end
  end

  defp build_source_url(base, file, nil), do: base <> file

  defp build_source_url(base, file, symbol),
    do: base <> file <> "#" <> URI.encode_www_form(symbol)

  @doc """
  Render the supplied markdown to HTML using `Cure.Doc.Markdown` (`:md`),
  the same pure-Elixir Markdown engine used by `cure doc`. Accepts `nil`
  so templates can blindly render missing docstrings.
  """
  @spec markdown_to_html(String.t() | nil) :: String.t()
  defdelegate markdown_to_html(body), to: Cure.Doc.Markdown, as: :to_html
end
