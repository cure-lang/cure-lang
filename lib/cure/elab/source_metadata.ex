defmodule Cure.Elab.SourceMetadata do
  @moduledoc """
  Ephemeral authored-source metadata for the active elaboration process.

  These ranges support related diagnostic labels but deliberately never enter
  `Cure.Core.Env`, Core terms, caches, hashes, or serialized artifacts.
  """

  alias Cure.Compiler.Context, as: CompilerContext

  def reset do
    CompilerContext.reset(:source_metadata)
  end

  def put_parameter_spans(name, spans) when is_atom(name) and is_list(spans) do
    put_bucket(:parameter_spans, name, spans)
  end

  def parameter_spans(name) when is_atom(name), do: get_bucket(:parameter_spans, name, [])

  def put_parameter_sites(name, sites) when is_atom(name) and is_list(sites) do
    put_bucket(:parameter_sites, name, sites)
  end

  def parameter_sites(name) when is_atom(name), do: get_bucket(:parameter_sites, name, [])

  def put_record_field_sites(name, sites) when is_atom(name) and is_map(sites) do
    put_bucket(:record_field_sites, name, sites)
  end

  def record_field_sites(name) when is_atom(name), do: get_bucket(:record_field_sites, name, %{})

  def put_declaration_span(name, span) when is_atom(name) do
    put_bucket(:declaration_spans, name, span)
  end

  def declaration_span(name) when is_atom(name), do: get_bucket(:declaration_spans, name, nil)

  def put_equation(theorem, metadata) when is_atom(theorem) and is_map(metadata) do
    put_bucket(:equations, theorem, metadata)
  end

  def equation(theorem) when is_atom(theorem), do: get_bucket(:equations, theorem, %{})

  def put_interface_method_span(interface, method, span) when is_atom(interface) and is_atom(method) do
    put_bucket(:interface_method_spans, {interface, method}, span)
  end

  def interface_method_span(interface, method) when is_atom(interface) and is_atom(method),
    do: get_bucket(:interface_method_spans, {interface, method}, nil)

  def put_instance_origin(kind, key, origin) when kind in [:anonymous, :named] and is_map(origin) do
    CompilerContext.update(:source_metadata, fn meta ->
      origins = Map.get(meta, :instance_origins, %{})
      updated = Map.update(origins, {kind, key}, [origin], &(&1 ++ [origin]))
      Map.put(meta, :instance_origins, updated)
    end)

    :ok
  end

  def instance_origins(kind, key) when kind in [:anonymous, :named],
    do: get_bucket(:instance_origins, {kind, key}, [])

  defp put_bucket(bucket, key, value) do
    CompilerContext.update(:source_metadata, fn meta ->
      Map.put(meta, bucket, Map.put(Map.get(meta, bucket, %{}), key, value))
    end)

    :ok
  end

  defp get_bucket(bucket, key, default) do
    CompilerContext.get(:source_metadata, %{})
    |> Map.get(bucket, %{})
    |> Map.get(key, default)
  end
end
