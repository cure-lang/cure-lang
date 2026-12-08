defmodule Cure.Compiler.Context do
  @moduledoc """
  Explicit, typed compilation-session context (`%Cure.Compiler.Context{}`).

  Replaces scattered ad-hoc `Process.put`/`Process.get` keys across the
  compiler, elaborator, kernel, and artifact pipeline with a single structured
  context value.

  ## Design

    * Every session-scoped slot is a declared struct field on
      `%Cure.Compiler.Context{}` (typos raise `KeyError` instead of silently
      inventing a process-dictionary key).
    * `with_context/2` and `with_field/3` run a function inside a scoped
      context and restore the previous context (deleting the slot completely
      when returning to an empty outer scope, preserving `Process.get/0`
      hygiene in tests and long-lived servers).
    * `snapshot/0` and `with_context/2` let parallel `Task` waves inherit an
      explicit parent context cleanly without leaking mutable state back.
  """

  @context_key :cure_compiler_context

  defstruct source_roots: nil,
            module_index: nil,
            source_resolver_cache: %{},
            buffer_parse: nil,
            body_elaboration_trace: nil,
            interface_session_cache: nil,
            artifact_record_cache: nil,
            artifact_hash_stats: nil,
            artifact_lock_owner: nil,
            printer_fixity_table: nil,
            kernel_branch_details: nil,
            kernel_certificate_timing_sink: nil,
            inductive_alias_index: [],
            inductive_visible_alias_index: [],
            source_metadata: %{},
            guard_lint_warnings: [],
            proof_admission_used: :inactive,
            proof_state: nil,
            attempt_cache: nil,
            call_attempt_profile: nil,
            macro_expand_policy: :compiled,
            macro_expand_callback_cache: nil,
            induction_frame: nil,
            emit_state: %{},
            loader_state: nil,
            public_reexport_cache: %{},
            user_module_cache: %{},
            desugar_gensym: 0,
            retry_guards: %{}

  @type t :: %__MODULE__{}

  @doc "Create a fresh `%Cure.Compiler.Context{}` with optional field overrides."
  @spec new(keyword()) :: t()
  def new(attrs \\ []) when is_list(attrs), do: struct!(__MODULE__, attrs)

  @doc "Return the active `%Cure.Compiler.Context{}` (or a fresh default struct)."
  @spec current() :: t()
  def current do
    case Process.get(@context_key) do
      %__MODULE__{} = ctx -> ctx
      nil -> %__MODULE__{}
    end
  end

  @doc "Snapshot the current context for explicit handoff to a child `Task`."
  @spec snapshot() :: t()
  def snapshot, do: current()

  @doc """
  Run `fun` with `ctx` (a `%Context{}` or keyword overrides on `current/0`) as
  the active context, restoring the previous context on exit.
  """
  @spec with_context(t() | keyword(), (-> result)) :: result when result: var
  def with_context(%__MODULE__{} = ctx, fun) when is_function(fun, 0) do
    previous = Process.get(@context_key)
    Process.put(@context_key, ctx)

    try do
      fun.()
    after
      restore_raw(previous)
    end
  end

  def with_context(attrs, fun) when is_list(attrs) and is_function(fun, 0) do
    had_context? = Process.get(@context_key) != nil
    base = current()
    next = struct!(base, attrs)

    prev_fields =
      attrs
      |> Enum.uniq_by(&elem(&1, 0))
      |> Enum.map(fn {field, _} -> {field, Map.fetch!(base, field)} end)

    Process.put(@context_key, next)

    try do
      fun.()
    after
      restore_fields(prev_fields, had_context?)
    end
  end

  @doc """
  Run `fun` with a single typed field set to `value`, restoring its previous
  value (and deleting `@context_key` if no outer context existed and no other
  fields were modified) on exit.
  """
  @spec with_field(atom(), term(), (-> result)) :: result when result: var
  def with_field(field, value, fun) when is_atom(field) and is_function(fun, 0) do
    had_context? = Process.get(@context_key) != nil
    base = current()
    prev_val = Map.fetch!(base, field)
    Process.put(@context_key, Map.replace!(base, field, value))

    try do
      fun.()
    after
      restore_fields([{field, prev_val}], had_context?)
    end
  end

  @doc "Read a typed field from the active context."
  @spec get(atom()) :: term()
  def get(field) when is_atom(field) do
    Map.fetch!(current(), field)
  end

  @doc "Read a typed field, returning `default` when its value is `nil`."
  @spec get(atom(), term()) :: term()
  def get(field, default) when is_atom(field) do
    case Map.fetch!(current(), field) do
      nil -> default
      value -> value
    end
  end

  @doc "Set a typed field on the active context and return the previous value."
  @spec put(atom(), term()) :: term()
  def put(field, value) when is_atom(field) do
    ctx = current()
    prev = Map.fetch!(ctx, field)
    Process.put(@context_key, Map.replace!(ctx, field, value))
    prev
  end

  @doc "Update a typed field on the active context using `fun`."
  @spec update(atom(), (term() -> term())) :: term()
  def update(field, fun) when is_atom(field) and is_function(fun, 1) do
    ctx = current()
    next = fun.(Map.fetch!(ctx, field))
    Process.put(@context_key, Map.replace!(ctx, field, next))
    next
  end

  @doc "Reset a typed field to its struct default value."
  @spec reset(atom()) :: :ok
  def reset(field) when is_atom(field) do
    default = Map.fetch!(%__MODULE__{}, field)

    case Process.get(@context_key) do
      %__MODULE__{} = ctx ->
        updated = Map.replace!(ctx, field, default)
        if updated == %__MODULE__{}, do: Process.delete(@context_key), else: Process.put(@context_key, updated)

      nil ->
        :ok
    end

    :ok
  end

  @doc """
  Return active source roots, checking the explicit context first and falling
  back to legacy `:cure_source_roots` for callers that set it directly.
  """
  @spec source_roots([String.t()] | nil) :: [String.t()] | nil
  def source_roots(default \\ []) do
    case get(:source_roots) do
      nil -> Process.get(:cure_source_roots, default)
      roots -> roots
    end
  end

  @doc """
  Return active module index, checking the explicit context first and falling
  back to legacy `:cure_module_index`.
  """
  @spec module_index() :: term()
  def module_index do
    case get(:module_index) do
      nil -> Process.get(:cure_module_index)
      index -> index
    end
  end

  defp restore_fields(prev_fields, had_context?) do
    restored =
      Enum.reduce(prev_fields, current(), fn {field, prev_val}, acc ->
        Map.replace!(acc, field, prev_val)
      end)

    if not had_context? and restored == %__MODULE__{} do
      Process.delete(@context_key)
    else
      Process.put(@context_key, restored)
    end
  end

  defp restore_raw(nil), do: Process.delete(@context_key)
  defp restore_raw(%__MODULE__{} = prev), do: Process.put(@context_key, prev)
end
