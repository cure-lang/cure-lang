defmodule Cure.Core.Inductive do
  alias Cure.Core.Grade

  @moduledoc """
  Representation of indexed inductive families and their constructors
  (design spec §4.4; mirrors Idris `Core/Context/Data.idr` and Lean
  `inductive.cpp`).

  A **family** has a parameter telescope, an index telescope, and a universe
  level. A **constructor** has an argument telescope and a list of *result
  index terms* — the indices of the family value it builds, written over the
  constructor's parameters and arguments (so they may be computed, e.g.
  `and(d1, d2)`). A telescope is `[{var_name, type_term}]`.

  Well-formedness checking (M3.2), strict positivity (M3.3), and constructor
  application typing (M3.4) build on this representation.
  """

  alias Cure.Core.Env

  @type telescope :: [{atom(), Cure.Core.Term.t()}]
  @typedoc """
  A definition's or constructor's per-argument quantity. This is the **grade
  carrier** (`Cure.Core.Grade.t/0`), not a bespoke pair: `:erased` is `0`, and
  the other three inhabitants all denote a runtime-present argument.
  """
  @type quantity :: Grade.t()
  @type family :: %{
          :name => atom(),
          :params => telescope(),
          :indices => telescope(),
          :sort => Cure.Core.Sort.t(),
          # Set (to `true`) only by `opaque_family/4` for postulate families the
          # kernel refuses to eliminate; absent on ordinary inductive families.
          optional(:opaque) => boolean(),
          # Runtime erasure class declared via `@erases(<class>)` on opaque families.
          optional(:erasure) => atom() | nil,
          # Declaration order of constructors, recorded by `declare/3`.
          optional(:ctor_order) => [atom()]
        }
  @typedoc """
  A constructor argument's **plicity** — whether it is supplied *positionally*
  (`:explicit`, written at application and bound positionally in a pattern) or
  *implicitly* (`:implicit`, solved by unification at application and bound by
  name in a pattern). Plicity is orthogonal to `quantity` (`Cure.Core.Grade`):
  an inferred index is `:implicit` + `:erased`, an ordinary field is `:explicit`
  + `:unrestricted`, and a *relevant implicit* (Idris `{k : Nat}`) is `:implicit`
  + `:unrestricted`. The kernel type-checker never reads plicity — it is
  elaboration metadata (argument insertion / pattern binding) riding on the ctor
  record — so it stays outside the soundness core.
  """
  @type plicity :: :implicit | :explicit
  @type ctor :: %{
          name: atom(),
          args: telescope(),
          result_indices: [Cure.Core.Term.t()],
          result_params: [Cure.Core.Term.t()],
          quantities: [quantity()],
          plicities: [plicity()]
        }

  @doc """
  Bind a builtin key to a family-id. Re-binding the key to the SAME family-id is
  an idempotent no-op (the auto-seed + a prelude source's own self-registration
  both target the same canonical family); re-binding to a DIFFERENT family-id is
  a hard error (the single-registration invariant that stops a user module from
  hijacking a builtin key).
  """
  @spec register_builtin(Env.t(), atom(), atom()) :: Env.t()
  def register_builtin(%Env{builtins: b} = env, key, family_id) when is_map_key(b, key) do
    family_id = Env.resolve_key(env, env.families, family_id)

    case Map.fetch!(b, key) do
      ^family_id ->
        env

      other ->
        raise ArgumentError,
              "builtin key #{inspect(key)} already bound to #{inspect(other)} (cannot rebind to #{inspect(family_id)})"
    end
  end

  def register_builtin(%Env{} = env, key, family_id) do
    family_id = Env.resolve_key(env, env.families, family_id)
    %{env | builtins: Map.put(env.builtins, key, family_id)}
  end

  @doc "Resolve a builtin key to its family-id, or nil."
  @spec builtin(Env.t(), atom()) :: atom() | nil
  def builtin(%Env{builtins: b}, key), do: Map.get(b, key)

  @doc "Build a family signature (no registration; see `declare/3`)."
  @spec family(atom(), telescope(), telescope(), Cure.Core.Sort.t()) :: family()
  def family(name, param_tele, index_tele, sort),
    do: %{name: name, params: param_tele, indices: index_tele, sort: sort}

  @doc """
  Build an OPAQUE (postulate) family signature: constructor-less and marked
  `opaque: true` so the kernel refuses to eliminate it (Agda `postulate T :
  Set`). Distinct from a genuinely-empty inductive — which is unmarked and
  remains ex-falso-eliminable. An opaque type carries values (e.g. `@extern`
  BEAM ops) through the TCB to codegen without the kernel ever inspecting or
  unfolding them. Always parameter-only (no indices).

  `erasure` is the runtime class its values take on the BEAM — declared by
  `@erases(<class>)`, since a family with NO constructors has no erasure to infer.
  `nil` means undeclared, which is what every opaque type that never crosses an
  anonymous union wants. The kernel never reads it; it is elaborator metadata riding
  on the family record.
  """
  @spec opaque_family(atom(), telescope(), Cure.Core.Sort.t(), atom() | nil) :: family()
  def opaque_family(name, param_tele, sort, erasure \\ nil),
    do: %{
      name: name,
      params: param_tele,
      indices: [],
      sort: sort,
      opaque: true,
      erasure: erasure
    }

  @doc """
  Build a constructor signature. Every argument defaults to runtime-relevant
  (`:unrestricted`, quantity ω); use `ctor/4` to mark inferred index arguments
  `:erased` (quantity 0) so they are dropped by erasure (M8.3 / M9).
  """
  @spec ctor(atom(), telescope(), [Cure.Core.Term.t()]) :: ctor()
  def ctor(name, arg_tele, result_indices),
    do: ctor(name, arg_tele, result_indices, List.duplicate(:unrestricted, length(arg_tele)))

  @doc "Build a constructor signature with explicit {0,ω} argument quantities."
  @spec ctor(atom(), telescope(), [Cure.Core.Term.t()], [quantity()]) :: ctor()
  def ctor(name, arg_tele, result_indices, quantities),
    do: ctor(name, arg_tele, result_indices, quantities, [])

  @doc """
  Build a constructor signature carrying its result *parameter* terms (the
  uniform parameter prefix of the family value it builds) separately from its
  result *index* terms. The parameter-free forms (`ctor/3`, `ctor/4`) default
  `result_params` to `[]`.
  """
  @spec ctor(atom(), telescope(), [Cure.Core.Term.t()], [quantity()], [Cure.Core.Term.t()]) ::
          ctor()
  def ctor(name, arg_tele, result_indices, quantities, result_params),
    do: ctor(name, arg_tele, result_indices, quantities, result_params, derive_plicities(quantities))

  @doc """
  Build a constructor signature carrying explicit per-argument **plicities**
  (`:implicit`/`:explicit`) alongside quantities. The `ctor/5` form derives
  plicity from quantity (`:erased` ⇒ `:implicit`, else `:explicit`), reproducing
  the pre-plicity behavior where every erased argument was an inferred index and
  every runtime-relevant argument was positional. Only a *relevant implicit*
  (`:implicit` + `:unrestricted`, Idris `{k : Nat}`) needs the explicit form.
  """
  @spec ctor(
          atom(),
          telescope(),
          [Cure.Core.Term.t()],
          [quantity()],
          [Cure.Core.Term.t()],
          [plicity()]
        ) :: ctor()
  def ctor(name, arg_tele, result_indices, quantities, result_params, plicities),
    do: %{
      name: name,
      args: arg_tele,
      result_indices: result_indices,
      result_params: result_params,
      quantities: quantities,
      plicities: plicities
    }

  # Back-compat plicity default: an erased argument was always an inferred index
  # (implicit); everything runtime-relevant was positional (explicit).
  defp derive_plicities(quantities),
    do:
      Enum.map(quantities, fn
        :erased -> :implicit
        _ -> :explicit
      end)

  @doc "Register a family and its constructors in the env."
  @spec declare(Env.t(), family(), [ctor()]) :: Env.t()
  def declare(%Env{} = env, %{name: fname} = family, ctors) do
    # Declaration order, recorded once here because it is unrecoverable
    # afterwards: `env.ctors` is a map, so the order constructors arrived in is
    # gone the moment they are stored. See `ctors_of/2`.
    family =
      %{family | name: fname}
      |> Map.put(:ctor_order, Enum.map(ctors, fn %{name: cname} -> cname end))

    env = %{env | families: Env.put_table_entry(env.families, fname, family)}

    Enum.reduce(ctors, env, fn %{name: cname} = c, acc ->
      c = %{c | name: cname}

      %{
        acc
        | ctors: Env.put_table_entry(acc.ctors, cname, c),
          ctor_to_family: Env.put_table_entry(acc.ctor_to_family, cname, fname)
      }
    end)
  end

  # -- accessors --------------------------------------------------------------

  @doc "Is `name` a registered family?"
  @spec family?(Env.t(), atom()) :: boolean()
  def family?(%Env{} = env, name), do: Map.has_key?(env.families, Env.resolve_key(env, env.families, name))

  @doc """
  Is `name` an OPAQUE (postulate) family? The `opaque: true` marker — not the
  constructor count — is what makes a type non-eliminable, so a genuinely-empty
  inductive answers `false` here while `opaque type Effect` answers `true`.
  """
  @spec opaque?(Env.t(), atom()) :: boolean()
  def opaque?(%Env{} = env, name), do: opaque_family?(get_family(env, name))

  @doc "Is `family` (a family map or nil) marked opaque?"
  @spec opaque_family?(family() | nil) :: boolean()
  def opaque_family?(%{opaque: true}), do: true
  def opaque_family?(_), do: false

  @doc "The family signature for `name`, or nil."
  @spec get_family(Env.t(), atom()) :: family() | nil
  def get_family(%Env{} = env, name), do: Map.get(env.families, Env.resolve_key(env, env.families, name))

  @doc "The constructor signature for `name`, or nil."
  @spec get_ctor(Env.t(), atom()) :: ctor() | nil
  def get_ctor(%Env{} = env, name), do: Map.get(env.ctors, Env.resolve_key(env, env.ctors, name))

  @doc "The family a constructor belongs to."
  @spec ctor_family(Env.t(), atom()) :: atom() | nil
  def ctor_family(%Env{} = env, cname),
    do: Map.get(env.ctor_to_family, Env.resolve_key(env, env.ctor_to_family, cname))

  @doc "A constructor's result index terms."
  @spec ctor_result_indices(Env.t(), atom()) :: [Cure.Core.Term.t()] | nil
  def ctor_result_indices(env, cname) do
    case get_ctor(env, cname) do
      nil -> nil
      %{result_indices: ris} -> ris
    end
  end

  @doc "A constructor's argument telescope."
  @spec arg_telescope(Env.t(), atom()) :: telescope() | nil
  def arg_telescope(env, cname) do
    case get_ctor(env, cname) do
      nil -> nil
      %{args: args} -> args
    end
  end

  @doc """
  A constructor's field count (the length of its argument telescope), or nil when
  the constructor is unknown. This is the single authority for "how many of a
  ctor value's spine slots are FIELDS" — the count both `Eval`'s ι-rule (via the
  branch arity) and `Conv`'s params-on-spine coercion strip down to.
  """
  @spec field_count(Env.t(), atom()) :: non_neg_integer() | nil
  def field_count(env, cname) do
    case arg_telescope(env, cname) do
      tele when is_list(tele) -> length(tele)
      _ -> nil
    end
  end

  @doc "A constructor's per-argument {0,ω} quantities (`:erased` / `:unrestricted`)."
  @spec ctor_quantities(Env.t(), atom()) :: [quantity()] | nil
  def ctor_quantities(env, cname) do
    case get_ctor(env, cname) do
      nil -> nil
      %{quantities: qs} -> qs
      _ -> nil
    end
  end

  @doc """
  Quantities for an exact fields-only or uniform-parameters-plus-fields application.

  Constructor declarations record field quantities only. The existing K6 Core
  spelling may additionally carry every uniform family parameter before those
  fields; that exact prefix has quantity zero. No prefix is inferred for a
  partial, over-applied, already-erased or unknown spine, or malformed metadata.
  A nil result leaves the consumer's existing conservative fallback in force.

  This classifies representation, not typing or permission to erase effects.
  Callers must retain independent admission and pre-erasure validation.
  """
  @spec ctor_application_quantities(Env.t(), atom(), non_neg_integer()) :: [quantity()] | nil
  def ctor_application_quantities(env, cname, arity) when is_integer(arity) and arity >= 0 do
    with %{args: fields, quantities: quantities} when is_list(fields) and is_list(quantities) <-
           get_ctor(env, cname),
         true <- length(fields) == length(quantities) do
      if arity == length(fields) do
        quantities
      else
        with family when is_atom(family) and not is_nil(family) <- ctor_family(env, cname),
             %{params: [_ | _] = params} when is_list(params) <- get_family(env, family),
             true <- arity == length(params) + length(fields) do
          List.duplicate(Grade.zero(), length(params)) ++ quantities
        else
          _ -> nil
        end
      end
    else
      _ -> nil
    end
  end

  def ctor_application_quantities(_env, _cname, _arity), do: nil

  @doc """
  A constructor's per-argument **plicities** (`:implicit` / `:explicit`). Older
  ctor records built before the field existed derive it from quantity (`:erased`
  ⇒ `:implicit`), so this is total for every constructor with a telescope.
  """
  @spec ctor_plicities(Env.t(), atom()) :: [plicity()] | nil
  def ctor_plicities(env, cname) do
    case get_ctor(env, cname) do
      %{plicities: ps} when is_list(ps) -> ps
      %{quantities: qs} when is_list(qs) -> derive_plicities(qs)
      _ -> nil
    end
  end

  @doc """
  A constructor's plicity list, defaulting to derived-from-quantity when the
  record predates the field. `arg_tele` is used only for its length when neither
  is present (all-`:explicit`). The single authority elaboration consults to tell
  positional fields from solved-implicit ones.
  """
  @spec plicities_of(ctor()) :: [plicity()]
  def plicities_of(%{plicities: ps}) when is_list(ps), do: ps
  def plicities_of(%{quantities: qs}) when is_list(qs), do: derive_plicities(qs)
  def plicities_of(%{args: tele}), do: List.duplicate(:explicit, length(tele))

  @doc "How many of a constructor's arguments are supplied positionally (`:explicit`)."
  @spec explicit_arity(ctor()) :: non_neg_integer()
  def explicit_arity(ctor), do: Enum.count(plicities_of(ctor), &(&1 == :explicit))

  @doc """
  Align two checked spines of the same constructor.

  Core admits a fully explicit inference spelling and a shorter spelling whose
  leading inferred slots are recovered from the expected indexed family. The
  alignment is deliberately pairwise: when both sides retain an implicit field
  it remains available to dependent conversion and GADT index refinement.
  """
  @spec align_ctor_spines(Env.t() | nil, atom(), [term()], [term()]) ::
          {[term()], [term()]}
  def align_ctor_spines(nil, _cname, left, right), do: {left, right}

  def align_ctor_spines(env, cname, left, right) do
    cond do
      length(left) > length(right) and trimmable_ctor_prefix?(env, cname, left, right) ->
        {Enum.drop(left, length(left) - length(right)), right}

      length(right) > length(left) and trimmable_ctor_prefix?(env, cname, right, left) ->
        {left, Enum.drop(right, length(right) - length(left))}

      true ->
        {left, right}
    end
  end

  defp trimmable_ctor_prefix?(env, cname, longer, shorter) do
    case get_ctor(env, cname) do
      nil ->
        false

      ctor ->
        plicities = plicities_of(ctor)
        omitted = length(longer) - length(shorter)

        k6_prefix? =
          length(longer) > length(plicities) and length(shorter) == length(plicities)

        inferred_prefix? =
          length(longer) == length(plicities) and
            length(shorter) == explicit_arity(ctor) and
            Enum.all?(Enum.take(plicities, omitted), &(&1 == :implicit))

        omitted > 0 and (k6_prefix? or inferred_prefix?)
    end
  end

  @doc "A family's index telescope."
  @spec index_telescope(Env.t(), atom()) :: telescope() | nil
  def index_telescope(env, fname) do
    case get_family(env, fname) do
      nil -> nil
      %{indices: idx} -> idx
    end
  end

  @doc "A family's parameter telescope."
  @spec param_telescope(Env.t(), atom()) :: telescope() | nil
  def param_telescope(env, fname) do
    case get_family(env, fname) do
      nil -> nil
      %{params: params} -> params
    end
  end

  @doc "A family's parameter arity (0 if none / unknown)."
  @spec param_count(Env.t(), atom()) :: non_neg_integer()
  def param_count(env, fname), do: length(param_telescope(env, fname) || [])

  @doc "A constructor's result *parameter* terms (the param prefix of its result)."
  @spec ctor_result_params(Env.t(), atom()) :: [Cure.Core.Term.t()] | nil
  def ctor_result_params(env, cname) do
    case get_ctor(env, cname) do
      nil -> nil
      %{result_params: rps} -> rps
      _ -> []
    end
  end

  @doc """
  All constructors registered for the family `fname`, in **declaration order**.

  Declaration order is the canonical order for a family's constructors, as it is
  in Agda, Idris and Lean: it fixes the eliminator's argument order, and it is
  the order a reader expects to see them listed back. It is recorded on the
  family at `declare/3` (`:ctor_order`).

  Filtering `env.ctors` instead — as this did — orders by map iteration, which is
  a hash of the constructor keys. That is stable for a given set of names and
  meaningless to a reader, so `type Left = L1 | L2` could suggest "use one of
  `L2`, `L1`" and an anonymous `Int | Bool` could print as `Bool | Int`, with the
  answer changing whenever an unrelated rename shifted the hash. The filter
  remains as the fallback for family records predating the recorded order.
  """
  @spec ctors_of(Env.t(), atom()) :: [ctor()]
  def ctors_of(%Env{} = env, fname) do
    fname = Env.resolve_key(env, env.families, fname)

    case Map.get(env.families, fname) do
      %{ctor_order: [_ | _] = order} ->
        for name <- order, ctor = Map.get(env.ctors, name), do: ctor

      _family ->
        env.ctors
        |> Map.values()
        |> Enum.filter(fn %{name: n} -> Map.get(env.ctor_to_family, n) == fname end)
    end
  end

  # -- strict positivity ------------------------------------------------------

  @doc """
  Strict positivity check (design spec §4.4; mirrors Agda `Positivity.hs` /
  Idris `Positivity.idr`): the family name may appear in a constructor field
  only strictly positively — never to the left of an arrow (a negative /
  contravariant position), which would break the well-foundedness that makes
  the eliminator and totality sound.
  """
  @spec positive?(Env.t(), family()) :: :ok | {:error, {:non_strictly_positive, atom()}}
  def positive?(env, %{name: fname}) do
    Enum.reduce_while(ctors_of(env, fname), :ok, fn %{name: cname, args: args}, :ok ->
      if Enum.all?(args, fn {_n, ty} -> strictly_positive?(env, fname, ty, MapSet.new()) end) do
        {:cont, :ok}
      else
        {:halt, {:error, {:non_strictly_positive, cname}}}
      end
    end)
  end

  # A field type is strictly positive in `fname` when, at every function arrow,
  # `fname` does not occur in the domain — not even hidden behind another
  # declared family's constructor fields (the through-constructor rule) — and
  # the codomain stays strictly positive. Σ is covariant in both components. A
  # field headed by ANOTHER family is checked by expanding that family's
  # constructor fields (`seen` breaks family cycles). When `fname` occurs inside
  # another family's ARGUMENTS (nested positivity — `Node (List Rose)`), the
  # other family's constructor fields are INSTANTIATED with those arguments and
  # re-checked: a strictly-positive parameter (`List`, `Option`) keeps `fname`
  # positive, a negative one (`Neg t = t -> Empty`) drops it left of an arrow and
  # is rejected. An opaque/constructorless carrier has unknowable polarity and is
  # conservatively rejected.
  defp strictly_positive?(env, fname, {:pi, _g, dom, cod}, seen),
    do: not occurs_deep?(env, fname, dom, seen) and strictly_positive?(env, fname, cod, seen)

  # Instantiating a covariant higher-order parameter (Sigma/Tuple's second
  # component is the common case) can expose a beta-redex in a constructor
  # field. Positivity is a property of the normalized type, not its unreduced
  # spelling: `((fn _ => Json) x)` must be recognized as the positive `Json`
  # occurrence rather than rejected as an opaque application.
  defp strictly_positive?(env, fname, {:app, {:lam, _g, _dom, body}, argument}, seen) do
    argument = Cure.Core.Term.shift(argument, 1, 0)

    normalized =
      body
      |> Cure.Core.Term.subst(0, argument)
      |> Cure.Core.Term.shift(-1, 0)

    strictly_positive?(env, fname, normalized, seen)
  end

  # A recursive occurrence of the family itself is strictly positive ONLY when
  # `fname` does not also occur inside its own parameter/index arguments — the
  # same guard the other-family clause below applies. Without it a negative
  # occurrence buried in the family's own arguments (`Bad ((Bad Unit) -> Empty)`)
  # would be admitted, breaking well-foundedness.
  defp strictly_positive?(env, fname, {:data, fname, ps, is}, _seen),
    do: not Enum.any?(ps ++ is, &occurs?(env, fname, &1))

  defp strictly_positive?(env, fname, {:data, other, ps, is}, seen) do
    args = ps ++ is
    fname_in_args = Enum.any?(args, &occurs?(env, fname, &1))

    cond do
      # Re-entering a family already on the expansion stack — a recursive or
      # mutual occurrence. Greatest-fixpoint: accept (its fields are being
      # verified further up the stack). This is what makes a nested self-call
      # like `Lst(Rose(a))` terminate and admit.
      MapSet.member?(seen, other) ->
        true

      # `fname` is not passed into `other`. Only a direct/mutual reference to
      # `fname` inside `other`'s OWN fields could break positivity; expand and
      # check them (parameters stay bound variables — no instantiation needed).
      not fname_in_args ->
        seen2 = MapSet.put(seen, other)

        env
        |> ctors_of(other)
        |> Enum.all?(fn %{args: fields} ->
          Enum.all?(fields, fn {_n, ty} -> strictly_positive?(env, fname, ty, seen2) end)
        end)

      # `fname` flows into `other`'s arguments, but `other` is opaque
      # (postulate) or constructorless: its parameter polarity is unknowable,
      # so no positive certificate can be issued. Reject (soundly incomplete).
      opaque_or_ctorless?(env, other) ->
        false

      # NESTED positivity (Agda `Positivity.hs` / Coq's "check the instantiated
      # constructors" rule): instantiate `other`'s constructor fields with the
      # ACTUAL arguments and require `fname` to remain strictly positive in each.
      # This drops `fname` into exactly the structural slots where `other` uses
      # each parameter — a negative parameter (`Neg t = t -> Empty`) lands
      # `fname` left of an arrow and is rejected; a positive parameter (`List`,
      # `Option`) keeps it positive.
      true ->
        nt =
          length(param_telescope(env, other) || []) + length(index_telescope(env, other) || [])

        if nt == length(args) do
          seen2 = MapSet.put(seen, other)

          env
          |> ctors_of(other)
          |> Enum.all?(fn ctor ->
            ctor
            |> instantiate_fields(nt, args)
            |> Enum.all?(&strictly_positive?(env, fname, &1, seen2))
          end)
        else
          # Argument arity does not match the declared telescope — the term is
          # malformed for this family; cannot align args to binders. Reject.
          false
        end
    end
  end

  # Any other shape: a type-level application (`Neg Bad`), a type-level λ, a
  # `case`, a bare variable, etc. The kernel has no polarity analysis for these
  # heads, so the family occurring inside one CANNOT be certified strictly
  # positive — `Neg := λt. t -> Empty` makes `Neg Bad` a hidden negative
  # occurrence. The only sound answer is: strictly positive iff the family does
  # not occur at all, mirroring the `:data`-other clause's conservatism (a
  # false-open here admits `False`). An occurrence in a genuinely positive but
  # unanalyzable spot is rejected — soundly incomplete, never unsound.
  defp strictly_positive?(env, fname, other, _seen), do: not occurs?(env, fname, other)

  # An opaque (postulate) or constructorless carrier exposes no constructor
  # fields, so the polarity of its parameters cannot be established. Conservative.
  defp opaque_or_ctorless?(env, other),
    do: opaque?(env, other) or ctors_of(env, other) == []

  # Instantiate a constructor's field telescope by substituting the family's
  # `nt` parameter/index binders with the ACTUAL arguments. Parameters are the
  # outermost binders, so at field position `i` the binder for argument `t`
  # (0-indexed, outermost = 0) sits at de Bruijn index `i + (nt - 1 - t)`; the
  # argument is shifted over the `i` preceding-field binders. `Term.subst` is
  # targeted (it does not renumber the untouched binders) — exactly what the
  # positivity predicates, which match `fname` by head and inspect arrow
  # structure (index-insensitive), require.
  defp instantiate_fields(%{args: field_tele}, nt, args) do
    field_tele
    |> Enum.with_index()
    |> Enum.map(fn {{_n, ty}, i} ->
      Enum.reduce(0..(nt - 1)//1, ty, fn t, acc ->
        j = i + (nt - 1 - t)
        Cure.Core.Term.subst(acc, j, Cure.Core.Term.shift(Enum.at(args, t), i, 0))
      end)
    end)
  end

  # Does `fname` occur anywhere in `ty`, including inside the constructor fields
  # of other families referenced by `ty`? Used for arrow DOMAINS, where any
  # reachable occurrence is a negative position.
  defp occurs_deep?(env, fname, ty, seen) do
    occurs?(env, fname, ty) or
      Enum.any?(data_heads(env, ty), fn other ->
        other != fname and not MapSet.member?(seen, other) and
          env
          |> ctors_of(other)
          |> Enum.any?(fn %{args: args} ->
            Enum.any?(args, fn {_n, t} ->
              occurs_deep?(env, fname, t, MapSet.put(seen, other))
            end)
          end)
      end)
  end

  # Every family name appearing as a `{:data, …}` head anywhere in the term,
  # looking THROUGH `{:global, _}` type synonyms — a field written as the bare
  # alias `Wrap` (where `typealias Wrap = W`) must still expose `W` as a head, or
  # `occurs_deep?`'s through-constructor rule never inspects `W`'s fields.
  defp data_heads(env, term),
    do: term |> gather_data_heads(env, MapSet.new(), MapSet.new()) |> MapSet.to_list()

  defp gather_data_heads({:data, n, ps, is}, env, acc, seen),
    do: Enum.reduce(ps ++ is, MapSet.put(acc, n), &gather_data_heads(&1, env, &2, seen))

  defp gather_data_heads({:global, g}, env, acc, seen) do
    if MapSet.member?(seen, g) do
      acc
    else
      case Env.get_def(env, g) do
        %{body: body} when not is_nil(body) ->
          gather_data_heads(body, env, acc, MapSet.put(seen, g))

        _ ->
          acc
      end
    end
  end

  defp gather_data_heads({tag, _} = term, env, acc, seen) when tag in [:type, :level_value],
    do: Enum.reduce(Cure.Core.Term.level_atoms(term), acc, &gather_data_heads(&1, env, &2, seen))

  defp gather_data_heads(t, env, acc, seen) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.reduce(acc, &gather_data_heads(&1, env, &2, seen))

  defp gather_data_heads(l, env, acc, seen) when is_list(l),
    do: Enum.reduce(l, acc, &gather_data_heads(&1, env, &2, seen))

  defp gather_data_heads(_t, _env, acc, _seen), do: acc

  # Does the family name `fname` occur anywhere in `term` (as an applied family)?
  #
  # This walker is FAIL-CLOSED: its catch-all descends into any unrecognized
  # tuple/list rather than answering "does not occur". Its callers
  # (`strictly_positive?`, `occurs_deep?`) read `false` as "safe to admit", so a
  # fail-OPEN catch-all here is a soundness hole, not a missing optimization —
  # any Core node shape it failed to enumerate would silently smuggle a negative
  # occurrence past the positivity check. The structural descent makes the
  # enumeration total by construction; it is the same over-approximating pattern
  # `Cure.Core.Kernel.occurs_index?/2` uses. Constructor/family NAMES are atoms,
  # which are leaves, so `fname` is only ever matched against a `{:data, …}` head
  # — never against a name that merely happens to be spelled the same.
  #
  # `{:global, g}` is δ-unfolded before the decision. Agda (`Positivity.hs`),
  # Lean 4 (the `inductive` elaborator) and Idris 2 (`Positivity.idr`) all run
  # the positivity walk over the alias-EXPANDED type, precisely so that
  # `typealias Neg = Bad -> Int` cannot smuggle a negative occurrence of `Bad`
  # into `MkBad : Neg -> Bad` — the classic `MkBad : (Bad -> Nat) -> Bad` paradox
  # constructor, which inhabits `False`.
  #
  # Read the question as: does `fname` occur in `term`'s δ-NORMAL FORM? Then an
  # OPAQUE global (no body, or absent from the signature) normalizes to itself
  # and demonstrably contains no occurrence — `false` is the correct answer, not
  # a fail-open one. This is what keeps `{:app, {:global, :Neg}, Empty}` admitted
  # while `{:app, {:global, :Neg}, Bad}` is still rejected: `Bad` is found in the
  # ARGUMENT by the structural walk, not in the opaque head. On a cyclic global,
  # the first traversal has already inspected the complete finite body syntax;
  # revisiting that same body cannot reveal a previously unseen occurrence.
  defp occurs?(env, fname, term), do: occurs?(env, fname, term, MapSet.new())

  defp occurs?(_env, fname, {:data, fname, _ps, _is}, _seen), do: true

  # Defensive: a family is normally referenced as `{:data, fname, _, _}`, never as
  # a bare global, but if the two name spaces ever collide, treat it as an occurrence.
  defp occurs?(_env, fname, {:global, fname}, _seen), do: true

  defp occurs?(env, fname, {:global, g}, seen) do
    if MapSet.member?(seen, g) do
      # We have already inspected this global's body on the current expansion
      # path. Re-entering it cannot reveal a new syntactic occurrence of
      # `fname`; any such occurrence was visited before the recursive edge.
      # Treating every value-level recursion cycle as an occurrence invents a
      # dependency on the family under review and rejects unrelated constructor
      # fields (notably proof indices containing recursive machine functions).
      false
    else
      case Env.get_def(env, g) do
        %{body: body} when not is_nil(body) -> occurs?(env, fname, body, MapSet.put(seen, g))
        _ -> false
      end
    end
  end

  defp occurs?(env, fname, {tag, _} = term, seen) when tag in [:type, :level_value],
    do: Enum.any?(Cure.Core.Term.level_atoms(term), &occurs?(env, fname, &1, seen))

  defp occurs?(env, fname, t, seen) when is_tuple(t),
    do: t |> Tuple.to_list() |> Enum.any?(&occurs?(env, fname, &1, seen))

  defp occurs?(env, fname, l, seen) when is_list(l),
    do: Enum.any?(l, &occurs?(env, fname, &1, seen))

  defp occurs?(_env, _fname, _leaf, _seen), do: false
end
