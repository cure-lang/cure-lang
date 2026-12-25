defmodule Cure.Livebook do
  @moduledoc """
  Run Cure code natively inside [Elixir Livebook](https://livebook.dev).

  Because Cure compiles and runs directly on the BEAM, any Elixir Livebook
  can install `:cure` (and optionally `:kino`) in its setup cell and
  evaluate Cure cells interactively:

      Mix.install([
        {:cure, "~> 0.41"},
        {:kino, "~> 0.14"}
      ])

      use Cure.Livebook

  ## Two ways to write Cure in Livebook

  1. **Cure Smart Cell** (when `:kino` is installed): click **+ Smart → Cure**
     in Livebook to get a collaborative code editor with cell tags
     (`silent`, `skip`, `E###`), session selection, and optional Elixir
     variable binding.
  2. **`~CURE` sigil or `Cure.Livebook.eval/2`** in regular Elixir cells:

      ```elixir
      ~CURE\"\"\"
      fn add(a: Int, b: Int) -> Int = a + b
      \"\"\"

      # Returns a %Cure.Livebook.Result{} (rendered richly via Kino.Render)
      ~CURE\"\"\"
      add(20, 22)
      \"\"\"

      # Use the `v` modifier (or `eval!/2`) to get the raw BEAM value in Elixir
      42 = ~CURE\"\"\"
      add(20, 22)
      \"\"\"v
      ```

  ### Sigil modifiers

    * *(none)* -- evaluate and return `%Cure.Livebook.Result{}`
    * `v` -- evaluate and return the raw BEAM value (raises on error)
    * `s` -- `silent` tag (evaluate for definitions, suppress output)
    * `k` -- `skip` tag (do not evaluate)
  """

  alias Cure.Livebook.{Result, Session}

  defmacro __using__(opts \\ []) do
    quote do
      import Cure.Livebook, only: [sigil_CURE: 2]
      Cure.Livebook.register_smart_cell()

      if Keyword.get(unquote(opts), :reset, false) do
        Cure.Livebook.reset()
      end
    end
  end

  @doc """
  Register `Cure.Livebook.SmartCell` with `Kino.SmartCell` when `:kino`
  is available. Safe to call repeatedly or when `:kino` is not installed.
  """
  @spec register_smart_cell() :: :ok
  def register_smart_cell do
    if Code.ensure_loaded?(Kino.SmartCell) and Code.ensure_loaded?(Cure.Livebook.SmartCell) do
      apply(Kino.SmartCell, :register, [Cure.Livebook.SmartCell])
    end

    :ok
  end

  @doc """
  Evaluate Cure source code against a stateful Livebook session.

  Returns `%Cure.Livebook.Result{}`.

  Options:

    * `:session` -- session identifier (default `:default`).
    * `:tags` -- list or `MapSet` of cell tags (`"silent"`, `"skip"`, `"E###"`).
    * `:color` -- whether to include ANSI colors in output (default `false`).
    * `:project_dir` -- optional Cure project directory to load modules from.
  """
  @spec eval(String.t(), keyword()) :: Result.t()
  def eval(code, opts \\ []) when is_binary(code) do
    session = Keyword.get(opts, :session, :default)
    Session.eval(session, code, opts)
  end

  @doc """
  Evaluate Cure source code and return the raw BEAM value.

  Raises `RuntimeError` if evaluation fails. For definition-only cells,
  returns `:ok`.
  """
  @spec eval!(String.t(), keyword()) :: term()
  def eval!(code, opts \\ []) when is_binary(code) do
    case eval(code, opts) do
      %Result{status: :ok, kind: :expression, value: value} ->
        value

      %Result{status: :ok} ->
        :ok

      %Result{status: :skipped} ->
        :skipped

      %Result{status: :error, output: output, error_code: code} ->
        prefix = if code, do: "Cure error (#{code})", else: "Cure error"
        raise "#{prefix}:\n#{String.trim_trailing(output)}"
    end
  end

  @doc """
  Reset a Cure Livebook session back to a clean state.
  """
  @spec reset(Session.session_id(), keyword()) :: :ok
  def reset(session \\ :default, opts \\ []) do
    Session.reset(session, opts)
  end

  @doc """
  List the definition labels currently installed in a session.
  """
  @spec defs(Session.session_id()) :: [String.t()]
  def defs(session \\ :default) do
    Session.defs(session)
  end

  @doc """
  Sigil for evaluating Cure code inline inside Elixir / Livebook cells.

  Modifiers:

    * `v` -- return the raw BEAM value (`eval!/2`)
    * `s` -- tag the cell as `"silent"`
    * `k` -- tag the cell as `"skip"`
  """
  @spec sigil_CURE(String.t(), charlist()) :: Result.t() | term()
  def sigil_CURE(code, modifiers) when is_binary(code) do
    tags =
      []
      |> then(fn acc -> if ?s in modifiers, do: ["silent" | acc], else: acc end)
      |> then(fn acc -> if ?k in modifiers, do: ["skip" | acc], else: acc end)

    if ?v in modifiers do
      eval!(code, tags: tags)
    else
      eval(code, tags: tags)
    end
  end
end
