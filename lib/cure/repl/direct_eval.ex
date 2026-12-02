defmodule Cure.REPL.DirectEval do
  @moduledoc """
  Fast-path evaluator for Cure REPL expressions that do not require
  synthesizing and compiling a temporary `repl/Repl.M<N>` wrapper module.

  Handles:

    * Primitive literals (`Int`, `Float`, `String`, `Bool`, `Atom`, `Char`, `nil`)
    * Literal lists and tuples composed of directly-evaluable elements
    * Direct calls to already-loaded Cure BEAM modules, e.g.
      `Day1_2.solve()`, `Std.List.length([1, 2, 3])`, or `Cure.Day1_2.solve()`
    * Unqualified calls to functions exported by the active `Repl.Session`
      module (when no typed holes are pending) or uniquely exported by an
      imported module in `state.uses`

  Any expression that requires type checking, elaboration, erasure,
  operators, `let` bindings, pattern matching, lambdas, constructors,
  labeled arguments, or error diagnostics returns `:fallback` so the
  caller can route it through the full compiler pipeline.
  """

  alias Cure.REPL.Session

  @literal_subtypes [:integer, :float, :string, :boolean, :symbol, :char, :null]

  @type result :: {:ok, term()} | {:raised, atom(), term()} | :fallback

  @doc """
  Attempt to evaluate `src` directly without compiling a `Repl.M<N>` module.

  Returns:

    * `{:ok, value}` -- evaluated directly
    * `{:raised, kind, reason}` -- direct call executed and raised at runtime
    * `:fallback` -- expression needs the full compiler pipeline
  """
  @spec eval(String.t(), map()) :: result()
  def eval(src, state) when is_binary(src) and is_map(state) do
    trimmed = String.trim(src)

    if trimmed == "" do
      :fallback
    else
      case Cure.quote(trimmed, file: "repl") do
        {:ok, ast} -> eval_ast(ast, state)
        {:error, _} -> :fallback
      end
    end
  end

  defp eval_ast({:literal, meta, value}, _state) when is_list(meta) do
    if Keyword.get(meta, :subtype) in @literal_subtypes do
      {:ok, value}
    else
      :fallback
    end
  end

  defp eval_ast({:list, meta, elems}, state) when is_list(meta) and is_list(elems) do
    if Keyword.get(meta, :cons, false) do
      :fallback
    else
      eval_list(elems, state)
    end
  end

  defp eval_ast({:tuple, _meta, elems}, state) when is_list(elems) do
    case eval_list(elems, state) do
      {:ok, values} -> {:ok, List.to_tuple(values)}
      other -> other
    end
  end

  defp eval_ast({:function_call, meta, args}, state) when is_list(meta) and is_list(args) do
    name = Keyword.get(meta, :name)

    cond do
      not is_binary(name) ->
        :fallback

      has_labeled_args?(meta) ->
        :fallback

      true ->
        with {:ok, eval_args} <- eval_list(args, state),
             {:ok, beam_mod, fun_atom} <- resolve_target(name, length(eval_args), state) do
          invoke(beam_mod, fun_atom, eval_args)
        end
    end
  end

  defp eval_ast(_other, _state), do: :fallback

  defp eval_list(elems, state) do
    Enum.reduce_while(elems, {:ok, []}, fn elem, {:ok, acc} ->
      case eval_ast(elem, state) do
        {:ok, val} -> {:cont, {:ok, [val | acc]}}
        {:raised, _, _} = raised -> {:halt, raised}
        :fallback -> {:halt, :fallback}
      end
    end)
    |> case do
      {:ok, rev} -> {:ok, Enum.reverse(rev)}
      other -> other
    end
  end

  defp has_labeled_args?(meta) do
    case Keyword.get(meta, :source_info) do
      %{argument_labels: labels} when is_list(labels) ->
        Enum.any?(labels, &(not is_nil(&1)))

      _ ->
        false
    end
  end

  # Resolve a qualified (`Mod.fun` / `A.B.fun` / `Cure.Mod.fun`) or unqualified
  # (`fun`) call name to an already-loaded BEAM module and exported function atom.
  defp resolve_target(name, arity, state) do
    case split_qualified(name) do
      {:qualified, mod_name, fn_name} ->
        resolve_qualified(mod_name, fn_name, arity, state)

      {:unqualified, fn_name} ->
        resolve_unqualified(fn_name, arity, state)

      :not_callable ->
        :fallback
    end
  end

  defp split_qualified(name) do
    parts = String.split(name, ".")

    case parts do
      [single] ->
        if lowercase_ident?(single), do: {:unqualified, single}, else: :not_callable

      [_ | _] ->
        {mod_parts, [fn_name]} = Enum.split(parts, -1)

        if lowercase_ident?(fn_name) do
          {:qualified, Enum.join(mod_parts, "."), fn_name}
        else
          :not_callable
        end
    end
  end

  defp resolve_qualified(mod_name, fn_name, arity, state) do
    normalized = strip_cure_prefix(mod_name)

    with {:ok, beam_mod} <- find_loaded_beam_module(normalized, state),
         {:ok, fun_atom} <- existing_atom(fn_name),
         true <- function_exported?(beam_mod, fun_atom, arity) do
      {:ok, beam_mod, fun_atom}
    else
      _ -> :fallback
    end
  end

  defp resolve_unqualified(fn_name, arity, state) do
    with {:ok, fun_atom} <- existing_atom(fn_name) do
      case session_target(fun_atom, arity, state) do
        {:ok, _, _} = hit ->
          hit

        :miss ->
          uses_target(fun_atom, arity, state)
      end
    else
      _ -> :fallback
    end
  end

  defp session_target(fun_atom, arity, state) do
    defs = Map.get(state, :defs, [])
    holes = Map.get(state, :holes, [])
    session_mod = Session.module_atom()

    if defs != [] and holes == [] and loaded?(session_mod) and
         function_exported?(session_mod, fun_atom, arity) do
      {:ok, session_mod, fun_atom}
    else
      :miss
    end
  end

  defp uses_target(fun_atom, arity, state) do
    uses = Map.get(state, :uses, [])

    matches =
      uses
      |> Enum.uniq()
      |> Enum.flat_map(fn mod_name ->
        case find_loaded_beam_module(strip_cure_prefix(mod_name), state) do
          {:ok, beam_mod} ->
            if function_exported?(beam_mod, fun_atom, arity), do: [beam_mod], else: []

          :error ->
            []
        end
      end)

    case matches do
      [single] -> {:ok, single, fun_atom}
      _ -> :fallback
    end
  end

  defp find_loaded_beam_module(cure_name, state) do
    loaded_modules = Map.get(state, :loaded_modules, %{})

    case Map.get(loaded_modules, cure_name) do
      %{beam: beam_mod} when is_atom(beam_mod) ->
        if loaded?(beam_mod), do: {:ok, beam_mod}, else: :error

      _ ->
        with {:ok, beam_mod} <- existing_atom("Cure." <> cure_name),
             true <- loaded?(beam_mod) do
          {:ok, beam_mod}
        else
          _ -> :error
        end
    end
  end

  defp invoke(beam_mod, fun_atom, args) do
    try do
      {:ok, apply(beam_mod, fun_atom, args)}
    catch
      kind, reason -> {:raised, kind, reason}
    end
  end

  defp loaded?(mod) when is_atom(mod), do: :code.is_loaded(mod) != false

  defp existing_atom(str) when is_binary(str) do
    {:ok, String.to_existing_atom(str)}
  rescue
    ArgumentError -> :error
  end

  defp strip_cure_prefix("Cure." <> rest), do: rest
  defp strip_cure_prefix(other), do: other

  defp lowercase_ident?(<<c, _::binary>>) when c in ?a..?z or c == ?_, do: true
  defp lowercase_ident?(_), do: false
end
