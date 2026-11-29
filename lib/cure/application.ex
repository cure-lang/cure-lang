defmodule Cure.Application do
  @moduledoc false

  use Application

  @impl Application
  def start(_type, _args) do
    ensure_cache_table(:cure_fixity_harvest_cache)
    ensure_cache_table(:cure_public_reexport_cache)

    children = [
      {Registry, keys: :duplicate, name: Cure.Pipeline.Events.Registry}
    ]

    opts = [strategy: :one_for_one, name: Cure.Supervisor]
    Supervisor.start_link(children, opts)
  end

  defp ensure_cache_table(name) do
    case :ets.whereis(name) do
      :undefined ->
        :ets.new(name, [:named_table, :public, :set, read_concurrency: true, write_concurrency: true])

      _tid ->
        name
    end
  end
end
