defmodule Cure.Elab.AttemptCache do
  @moduledoc """
  Operation-local cache for untrusted elaboration attempts.

  The cache is deliberately process-local and scoped. It is never published in
  an interface, included in an environment hash, or consulted by the kernel.
  Callers use `scope/1` around one declaration/program operation; nested scopes
  reuse the parent's state and restore it on exit.
  """

  alias Cure.Compiler.Context, as: CompilerContext

  @type kind :: :blocked | :normalize | :defeq
  @type state :: %{optional(kind()) => map()}

  @spec scope((-> result)) :: result when result: term()
  def scope(fun) when is_function(fun, 0) do
    case CompilerContext.get(:attempt_cache) do
      state when is_map(state) ->
        fun.()

      _ ->
        CompilerContext.with_field(:attempt_cache, empty_state(), fun)
    end
  end

  @spec fetch(kind(), term(), (-> value)) :: {:hit, value} | {:miss, value}
        when value: term()
  def fetch(kind, key, fun) when is_atom(kind) and is_function(fun, 0) do
    case CompilerContext.get(:attempt_cache) do
      %{^kind => cache} when is_map(cache) ->
        case Map.fetch(cache, key) do
          {:ok, value} -> {:hit, value}
          :error -> store_and_miss(kind, key, fun.())
        end

      _ ->
        {:miss, fun.()}
    end
  end

  @spec get(kind(), term()) :: {:ok, term()} | :miss
  def get(kind, key) when is_atom(kind) do
    case CompilerContext.get(:attempt_cache) do
      %{^kind => cache} when is_map(cache) -> Map.fetch(cache, key)
      _ -> :miss
    end
  end

  @spec put(kind(), term(), term()) :: :ok
  def put(kind, key, value) when is_atom(kind) do
    case CompilerContext.get(:attempt_cache) do
      %{^kind => cache} = state when is_map(cache) ->
        CompilerContext.put(:attempt_cache, Map.put(state, kind, Map.put(cache, key, value)))
        :ok

      _ ->
        :ok
    end
  end

  @spec active?() :: boolean()
  def active?, do: is_map(CompilerContext.get(:attempt_cache))

  defp empty_state, do: %{blocked: %{}, normalize: %{}, defeq: %{}}

  defp store_and_miss(kind, key, value) do
    put(kind, key, value)
    {:miss, value}
  end
end
