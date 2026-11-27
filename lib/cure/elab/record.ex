defmodule Cure.Elab.Record do
  @moduledoc """
  Record construction and functional-update desugaring for `Cure.Elab.Elaborator`.

  Desugars named record construction `Point{x: .., y: ..}` and functional update
  `Point{base | x: ..}` into positional constructor applications, checking for
  unknown records, duplicate fields, and field mismatches.
  """

  alias Cure.Core.{Env, Inductive}
  alias Cure.Diagnostic.Span
  alias Cure.MetaAST.Metadata

  @doc """
  Desugar record construction `Point{x: .., y: ..}` into the positional
  constructor application `Point(.., ..)`, ordered by the record constructor's
  field telescope.
  """
  @spec desugar_construction(keyword(), list(), Env.t()) :: {:ok, tuple()} | {:error, term()}
  def desugar_construction(meta, field_pairs, env) do
    name = Keyword.fetch!(meta, :name)
    atom = String.to_atom(name)

    case Inductive.get_ctor(env, atom) do
      nil ->
        {:error, {:unknown_record, atom}}

      ctor ->
        with :ok <- reject_duplicate_fields(field_pairs, atom, :construction) do
          order = Enum.map(ctor.args, fn {n, _t} -> n end)
          defaults = Map.get(ctor, :field_defaults, %{})
          provided = Map.new(field_pairs, fn {:pair, _m, [{:literal, _s, f}, val]} -> {f, val} end)

          cond do
            not Enum.all?(Map.keys(provided), &(&1 in order)) ->
              {:error, field_mismatch(atom, order, defaults, Map.keys(provided))}

            not Enum.all?(order, &(Map.has_key?(provided, &1) or Map.has_key?(defaults, &1))) ->
              {:error, field_mismatch(atom, order, defaults, Map.keys(provided))}

            true ->
              values =
                Enum.map(order, fn f ->
                  case Map.fetch(provided, f) do
                    {:ok, val} -> val
                    :error -> Map.fetch!(defaults, f)
                  end
                end)

              {:ok, {:function_call, [name: name], values}}
          end
        end
    end
  end

  @doc """
  Desugar record update `Point{base | x: ..}` into the positional constructor
  application `Point(.., ..)`, projecting non-overridden fields from `base`.
  """
  @spec desugar_update(keyword(), list(), Env.t()) :: {:ok, tuple()} | {:error, term()}
  def desugar_update(meta, [base | field_pairs], env) do
    name = Keyword.fetch!(meta, :name)
    atom = String.to_atom(name)

    case Inductive.get_ctor(env, atom) do
      nil ->
        {:error, {:unknown_record, atom}}

      ctor ->
        with :ok <- reject_duplicate_fields(field_pairs, atom, :update) do
          order = Enum.map(ctor.args, fn {n, _t} -> n end)
          overrides = Map.new(field_pairs, fn {:pair, _m, [{:literal, _s, f}, val]} -> {f, val} end)

          if Enum.all?(Map.keys(overrides), &(&1 in order)) do
            values =
              Enum.map(order, fn f ->
                case Map.fetch(overrides, f) do
                  {:ok, val} -> val
                  :error -> {:attribute_access, [attribute: Atom.to_string(f)], [base]}
                end
              end)

            {:ok, {:function_call, [name: name], values}}
          else
            {:error, field_mismatch(atom, order, Map.new(order, &{&1, :from_base}), Map.keys(overrides))}
          end
        end
    end
  end

  @doc "Sorted list of record constructor names available in `env`."
  @spec available_names(Env.t()) :: [atom()]
  def available_names(%Env{} = env) do
    env.ctors
    |> Map.keys()
    |> Enum.filter(&(Map.get(env.ctor_to_family, &1) == &1))
    |> Enum.sort_by(&Atom.to_string/1)
  end

  @doc false
  @spec field_mismatch(atom(), [atom()], map(), [atom()]) :: {:record_field_mismatch, map()}
  def field_mismatch(record, declared, defaults, provided) do
    %{
      record: record,
      declared: declared,
      provided: provided,
      unknown: Enum.reject(provided, &(&1 in declared)),
      missing: Enum.reject(declared, &(Enum.member?(provided, &1) or Map.has_key?(defaults, &1)))
    }
    |> then(&{:record_field_mismatch, &1})
  end

  @doc false
  @spec reject_duplicate_fields(list(), atom(), :construction | :update) :: :ok | {:error, term()}
  def reject_duplicate_fields(field_pairs, record, operation) do
    occurrences =
      Enum.map(field_pairs, fn {:pair, meta, [{:literal, _symbol_meta, field}, _value]} ->
        source_info = Metadata.source_info(meta)
        {field, source_info && source_info.name}
      end)

    case Enum.find(occurrences, fn {field, _span} -> Enum.count(occurrences, &(elem(&1, 0) == field)) > 1 end) do
      nil ->
        :ok

      {duplicate, _span} ->
        spans = for {^duplicate, %Span{} = span} <- occurrences, do: span

        {:error, {:duplicate_field, %{name: duplicate, record: record, operation: operation, spans: spans}}}
    end
  end
end
