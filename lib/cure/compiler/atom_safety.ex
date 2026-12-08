defmodule Cure.Compiler.AtomSafety do
  @moduledoc """
  Guarded atom conversion and BEAM atom-table watermark protection for
  long-running compiler servers (`cure lsp`, `cure mcp`, `cure repl`, `cure watch`).

  ## Design

    * Closed-set keywords, specifiers, and known identifiers convert via
      `to_existing/1` / `to_existing_or_string/1` without ever allocating new
      BEAM atoms.
    * Open-ended user identifiers that still require an atom representation
      (e.g., BEAM module/function names, Erlang AST atoms) pass through
      `intern/1`, which fast-paths existing atoms and checks the BEAM
      atom-table watermark before allocating a new one.
    * Long-running servers can call `check_watermark/0` before parsing untrusted
      or partial keystroke buffers so they fail gracefully instead of hitting
      an unrecoverable `SystemLimitError`.
  """

  @max_atom_bytes 255
  @default_watermark_ratio 0.85

  @doc """
  Convert `binary` to an existing atom, or return `binary` unchanged if no such
  atom exists in the VM. Never allocates a new atom.
  """
  @spec to_existing_or_string(String.t()) :: atom() | String.t()
  def to_existing_or_string(binary) when is_binary(binary) do
    String.to_existing_atom(binary)
  rescue
    ArgumentError -> binary
  end

  @doc """
  Convert a closed-set `binary` to its existing atom, falling back to `default`
  if it is not already an atom in the VM. Never allocates a new atom.
  """
  @spec to_existing(String.t(), atom()) :: atom()
  def to_existing(binary, default) when is_binary(binary) and is_atom(default) do
    String.to_existing_atom(binary)
  rescue
    ArgumentError -> default
  end

  @doc """
  Check whether the BEAM atom table is below the safety watermark (default 85%
  of `:erlang.system_info(:atom_limit)`).
  """
  @spec check_watermark(float()) :: :ok | {:error, {:atom_limit_approaching, non_neg_integer(), non_neg_integer()}}
  def check_watermark(ratio \\ @default_watermark_ratio) when is_float(ratio) do
    count = :erlang.system_info(:atom_count)
    limit = :erlang.system_info(:atom_limit)

    if count / limit >= ratio do
      {:error, {:atom_limit_approaching, count, limit}}
    else
      :ok
    end
  end

  @doc """
  Guarded atom interning for identifiers that must become atoms for Core/BEAM
  emission. Fast-paths existing atoms without allocating, rejects inputs over
  the 255-byte BEAM limit, and enforces the atom-table watermark before
  allocating a new atom.
  """
  @spec intern(String.t()) :: atom()
  def intern(binary) when is_binary(binary) do
    case to_existing_or_string(binary) do
      atom when is_atom(atom) ->
        atom

      _ ->
        if byte_size(binary) > @max_atom_bytes do
          raise ArgumentError, "atom exceeds BEAM 255-byte limit (#{byte_size(binary)} bytes)"
        end

        case check_watermark() do
          :ok ->
            String.to_atom(binary)

          {:error, {:atom_limit_approaching, count, limit}} ->
            raise RuntimeError,
                  "refusing to intern new atom: BEAM atom table at #{count}/#{limit} (>= 85%)"
        end
    end
  end
end
