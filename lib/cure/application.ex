defmodule Cure.Application do
  @moduledoc false

  use Application

  @impl Application
  def start(_type, _args) do
    ensure_cache_table(:cure_fixity_harvest_cache, :set)
    ensure_cache_table(:cure_public_reexport_cache, :set)
    ensure_cache_table(:cure_macro_fuzz_cache, :set)
    ensure_cache_table(:cure_journal, :ordered_set)
    ensure_cache_table(:cure_trace_registry, :set)
    ensure_cache_table(:cure_otel_spans, :ordered_set)

    children = [
      {Registry, keys: :duplicate, name: Cure.Pipeline.Events.Registry},
      {Registry, keys: :unique, name: Cure.Livebook.SessionRegistry},
      {DynamicSupervisor, strategy: :one_for_one, name: Cure.Livebook.SessionSupervisor}
    ]

    Cure.Livebook.register_smart_cell()

    opts = [strategy: :one_for_one, name: Cure.Supervisor]
    Supervisor.start_link(children, opts)
  end

  defp ensure_cache_table(name, type) do
    case :ets.whereis(name) do
      :undefined ->
        :ets.new(name, [:named_table, :public, type, read_concurrency: true, write_concurrency: true])

      _tid ->
        name
    end
  end
end
