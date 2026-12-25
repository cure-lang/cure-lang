defmodule Cure.Livebook.Result do
  @moduledoc """
  The outcome of evaluating a Cure cell inside Elixir Livebook.

  Carries both the formatted REPL output (`:output`) and the underlying
  BEAM runtime value (`:value`) for expressions, along with status,
  classification (`:expression`, `:definitions`, or `:skipped`), optional
  diagnostic code (`:error_code`), and execution time in microseconds
  (`:duration_us`).

  When `Kino` is loaded, implements `Kino.Render` so Livebook displays
  Cure outputs, values, and diagnostics richly.
  """

  @type status :: :ok | :skipped | :error
  @type kind :: :expression | :definitions | :skipped

  @type t :: %__MODULE__{
          status: status(),
          kind: kind(),
          value: term(),
          output: String.t(),
          code: String.t(),
          error_code: String.t() | nil,
          duration_us: non_neg_integer(),
          tags: MapSet.t(String.t())
        }

  defstruct status: :ok,
            kind: :expression,
            value: nil,
            output: "",
            code: "",
            error_code: nil,
            duration_us: 0,
            tags: MapSet.new()

  @doc "Return whether the evaluation succeeded or was skipped."
  @spec ok?(t()) :: boolean()
  def ok?(%__MODULE__{status: status}), do: status in [:ok, :skipped]

  @doc "Return whether this result came from a silent cell."
  @spec silent?(t()) :: boolean()
  def silent?(%__MODULE__{status: :ok, tags: tags}), do: MapSet.member?(tags, "silent")
  def silent?(%__MODULE__{}), do: false
end

defimpl Inspect, for: Cure.Livebook.Result do
  import Inspect.Algebra

  def inspect(%Cure.Livebook.Result{} = res, opts) do
    summary =
      case res.status do
        :skipped ->
          "skipped"

        :error ->
          code = if res.error_code, do: " #{res.error_code}", else: ""
          "error#{code}"

        :ok ->
          case res.kind do
            :definitions ->
              res.output |> String.trim() |> String.replace("\n", "; ")

            :expression ->
              to_doc(res.value, opts)

            :skipped ->
              "skipped"
          end
      end

    concat(["#Cure.Livebook.Result<", summary, ">"])
  end
end

if Code.ensure_loaded?(Kino.Render) do
  defimpl Kino.Render, for: Cure.Livebook.Result do
    alias Cure.Livebook.Result

    def to_livebook(%Result{status: :skipped}) do
      Kino.Markdown.new("_Skipped Cure cell_")
      |> Kino.Render.to_livebook()
    end

    def to_livebook(%Result{status: :error} = res) do
      text = String.trim_trailing(res.output)
      header = if res.error_code, do: "**Cure error (`#{res.error_code}`)**", else: "**Cure error**"

      Kino.Layout.grid(
        [
          Kino.Markdown.new(header),
          Kino.Text.new(text, terminal: true)
        ],
        boxed: true
      )
      |> Kino.Render.to_livebook()
    end

    def to_livebook(%Result{} = res) do
      cond do
        Result.silent?(res) ->
          %{type: :ignored}

        res.kind == :definitions ->
          text = String.trim_trailing(res.output)

          Kino.Text.new(text, terminal: true)
          |> Kino.Render.to_livebook()

        true ->
          output_text = String.trim_trailing(res.output)

          if output_text == "" do
            Kino.Inspect.new(res.value) |> Kino.Render.to_livebook()
          else
            Kino.Layout.tabs(
              Output: Kino.Text.new(output_text, terminal: true),
              Value: Kino.Inspect.new(res.value)
            )
            |> Kino.Render.to_livebook()
          end
      end
    end
  end
end
