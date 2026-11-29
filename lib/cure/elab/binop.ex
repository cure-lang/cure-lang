defmodule Cure.Elab.Binop do
  @moduledoc """
  Surface binary-operator and unary-negation lowering to Core builtin-op
  global spines, extracted from `Cure.Elab.Elaborator`.
  """

  alias Cure.Core.{Context, Quote}
  alias Cure.Elab.{Name, Unify}

  @int_binop_globals %{
    add: :int_add,
    sub: :int_sub,
    mul: :int_mul,
    div: :int_div,
    rem: :int_rem,
    lt: :int_lt,
    le: :int_le,
    gt: :int_gt,
    ge: :int_ge,
    band: :int_band,
    bor: :int_bor,
    bxor: :int_bxor,
    bsl: :int_bsl,
    bsr: :int_bsr
  }

  @float_binop_globals %{
    add: :float_add,
    sub: :float_sub,
    mul: :float_mul,
    div: :float_div,
    lt: :float_lt,
    le: :float_le,
    gt: :float_gt,
    ge: :float_ge
  }

  @doc "Map a surface operator atom to its canonical builtin-op key."
  @spec prim_op(atom()) :: {:ok, atom()} | :error
  def prim_op(:+), do: {:ok, :add}
  def prim_op(:-), do: {:ok, :sub}
  def prim_op(:*), do: {:ok, :mul}
  def prim_op(:/), do: {:ok, :div}
  def prim_op(:rem), do: {:ok, :rem}
  def prim_op(:<), do: {:ok, :lt}
  def prim_op(:>), do: {:ok, :gt}
  def prim_op(:<=), do: {:ok, :le}
  def prim_op(:>=), do: {:ok, :ge}
  def prim_op(:band), do: {:ok, :band}
  def prim_op(:bor), do: {:ok, :bor}
  def prim_op(:bxor), do: {:ok, :bxor}
  def prim_op(:bsl), do: {:ok, :bsl}
  def prim_op(:bsr), do: {:ok, :bsr}
  def prim_op(_), do: :error

  @doc "Lower a surface binary operator to a Core application spine."
  @spec build(atom(), term(), term(), term(), Context.t(), function(), function()) ::
          {:ok, term()} | {:error, term()} | :unsupported_op
  def build(:and, l, r, _l_type, _ctx, _kind_fn, _builtin_fn),
    do: {:ok, app2(Name.qualify("Std.Bool", :and), l, r)}

  def build(:or, l, r, _l_type, _ctx, _kind_fn, _builtin_fn),
    do: {:ok, app2(Name.qualify("Std.Bool", :or), l, r)}

  def build(op_sym, l, r, l_type, ctx, kind_fn, builtin_fn) when op_sym in [:==, :!=] do
    case kind_fn.(l_type, Context.signature(ctx)) do
      {:ok, :bool} ->
        name = if(op_sym == :==, do: :eq, else: :ne)
        {:ok, app2(Name.qualify("Std.Bool", name), l, r)}

      {:ok, :int} ->
        {:ok, app2(builtin_fn.(if(op_sym == :==, do: :int_eq, else: :int_ne)), l, r)}

      {:ok, :float} ->
        {:ok, app2(builtin_fn.(if(op_sym == :==, do: :float_eq, else: :float_ne)), l, r)}

      {:ok, :bounded} ->
        struct_eq(op_sym, l, r, l_type, ctx, builtin_fn)

      {:ok, :atom} ->
        struct_eq(op_sym, l, r, l_type, ctx, builtin_fn)

      :error ->
        {:error, {:unsupported_operand_type, op_sym}}
    end
  end

  def build(op_sym, l, r, l_type, ctx, kind_fn, builtin_fn) do
    case prim_op(op_sym) do
      {:ok, op} ->
        case kind_fn.(l_type, Context.signature(ctx)) do
          {:ok, :int} ->
            case Map.fetch(@int_binop_globals, op) do
              {:ok, g} -> {:ok, app2(builtin_fn.(g), l, r)}
              :error -> {:error, {:unsupported_operand_type, op_sym}}
            end

          {:ok, :float} ->
            case Map.fetch(@float_binop_globals, op) do
              {:ok, g} -> {:ok, app2(builtin_fn.(g), l, r)}
              :error -> {:error, {:unsupported_operand_type, op_sym}}
            end

          _ ->
            {:error, {:unsupported_operand_type, op_sym}}
        end

      :error ->
        :unsupported_op
    end
  end

  @doc "Lower structural equality (`struct_eq` / `struct_ne`) for primitive-backed types."
  @spec struct_eq(atom(), term(), term(), term(), Context.t(), function()) ::
          {:ok, term()} | {:error, term()}
  def struct_eq(op_sym, l, r, l_type, ctx, builtin_fn) do
    ty = Quote.reify(l_type, Context.length(ctx), Context.signature(ctx))

    if Unify.has_meta?(ty) do
      {:error, {:unsupported_operand_type, op_sym}}
    else
      g = builtin_fn.(if op_sym == :==, do: :struct_eq, else: :struct_ne)
      {:ok, {:app, app2(g, ty, l), r}}
    end
  end

  @doc "Select the unary negation builtin (`:int_neg` or `:float_neg`) from operand type."
  @spec neg_global(term(), Context.t(), function()) :: {:ok, atom()} | {:error, term()}
  def neg_global(o_type, ctx, kind_fn) do
    case kind_fn.(o_type, Context.signature(ctx)) do
      {:ok, :int} -> {:ok, :int_neg}
      {:ok, :float} -> {:ok, :float_neg}
      _ -> {:error, {:unsupported_operand_type, :-}}
    end
  end

  defp app2(name, l, r), do: {:app, {:app, {:global, name}, l}, r}
end
