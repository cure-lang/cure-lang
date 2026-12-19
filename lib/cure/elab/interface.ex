defmodule Cure.Elab.Interface do
  @moduledoc """
  Elaborate a compile-time `interface` (typeclass) declaration.

  An interface `interface Eqs(a)` with methods `eqs : a -> a -> Bool` is the
  successor to the runtime `proto`. Conceptually it denotes a dependent record
  type former `Eqs : Π(h : K). Type` — `Eqs(h) ≙ record{ eqs : h -> h -> Bool }`
  — whose head kind `K` is inferred from how the head variable is used across the
  method signatures (`:type` when it appears bare, `{:arrow, :type, :type}` when
  it appears applied, e.g. `Functor`'s `f(a)`).

  This module registers the *descriptor* (elaborator-level metadata: head var,
  head kind, per-method surface signatures, default bodies) in the env under the
  interface's name atom. The Core record type former and the dictionary values
  that inhabit it are built by `Cure.Elab.Implementation` (Task 3) and consumed by
  `Cure.Elab.Resolve` (Tasks 4/5) — an interface with no implementations needs no
  Core type, so building the former lazily keeps a bare `interface` cheap and
  side-steps method-level generics until an instance actually forces the issue.
  """

  alias Cure.Elab.Env
  alias Cure.MetaAST.Metadata

  @doc """
  Register the interface descriptor for `{:interface, meta, methods}` in `env`.
  Returns `{:error, {:inconsistent_head_kind, name}}` if the head variable is
  used both bare and applied across the method signatures.
  """
  @spec elaborate(tuple(), Env.t()) :: {:ok, Env.t()} | {:error, term()}
  def elaborate({:interface, meta, methods}, env) do
    name = Keyword.fetch!(meta, :name)
    name_atom = String.to_atom(name)
    head_vars = Keyword.get(meta, :params, [])
    head_var = List.first(head_vars)
    defaults = Keyword.get(meta, :defaults, %{})
    {assoc_types, assoc_defaults} = extract_assoc_types(methods)
    # Superinterface names from the `requires` clause, normalized to atoms. An
    # interface with no `requires` clause gets `super: []`, so the obligation
    # check at instance registration is a no-op for it.
    super_interfaces =
      meta |> Keyword.get(:requires, []) |> Enum.map(&String.to_atom/1)

    with :ok <- reject_reserved_family_name(name_atom),
         {:ok, head_kind} <- infer_head_kind(name_atom, head_var, methods, meta) do
      desc =
        Metadata.strip_diagnostics(%{
          name: name_atom,
          owner: Env.owner(env),
          head_var: head_var,
          head_vars: head_vars,
          head_kind: head_kind,
          assoc_types: assoc_types,
          assoc_defaults: assoc_defaults,
          methods: build_method_map(methods),
          method_order: method_order(methods),
          defaults: defaults,
          super: super_interfaces
        })

      object_safe = object_safety(desc)
      dyn_atom = dyn_family_atom(desc.name)

      desc =
        desc
        |> Map.put(:object_safe, object_safe)
        |> Map.put(:dyn_family, if(object_safe == :ok, do: Env.owned_name(env, dyn_atom), else: nil))

      with {:ok, env1} <- declare_dictionary_former(desc, env) do
        register_method_spans(desc.name, methods)
        {:ok, Env.put_interface(env1, name_atom, desc)}
      end
    end
  end

  # An `interface` declares a type name like any `type` or `typealias` does, so
  # the generated-family namespace (`Union<…>` / `Disjoint<…>`, reachable through
  # backtick-quoted identifiers) has to be reserved against it too — the same
  # guard `Cure.Elab.Declarations` applies to every other type-name declaration.
  #
  # It runs FIRST, before head-kind inference and before method registration.
  # A reserved name is not a declaration at all, so nothing about its members
  # should be diagnosed: registering them first meant a reserved interface whose
  # method collided with an ambient one (`combine`, from the `@prelude`
  # `Std.Semigroup`) reported the collision and never reached this check.
  defp reject_reserved_family_name(name) do
    if Cure.Elab.Union.reserved_name?(name),
      do: {:error, {:reserved_union_type_name, name}},
      else: :ok
  end

  defp register_method_spans(interface, methods) do
    Enum.each(methods, fn
      {:function_def, meta, _body} ->
        method = meta |> Keyword.fetch!(:name) |> String.to_atom()
        :ok = Cure.Elab.SourceMetadata.put_interface_method_span(interface, method, method_span(meta))

      _other ->
        :ok
    end)
  end

  defp method_span(meta) when is_list(meta) do
    case Metadata.source_info(meta) do
      %Cure.MetaAST.SourceInfo{name: span} when not is_nil(span) -> span
      %Cure.MetaAST.SourceInfo{whole: span} -> span
      _ -> nil
    end
  end

  # The interface's dictionary type former: a single-constructor record family
  # `Iface(head) ≙ Iface{ method : field-type, … }`. For a kind-`Type` interface
  # this is a plain parameterized record; the higher-kinded former (a `f : Type ->
  # Type` parameter) is built by the HKT resolution step and skipped here.
  defp declare_dictionary_former(%{head_kind: :type} = desc, env) do
    fields =
      Enum.map(desc.method_order, fn m ->
        info = Map.fetch!(desc.methods, m)

        param_meta =
          if Map.get(info, :law, false) do
            [type: info.type_ast, grade: Cure.Core.Grade.zero()]
          else
            [type: info.type_ast]
          end

        {:param, param_meta, info.name}
      end)

    record_params =
      Map.get(desc, :head_vars, [desc.head_var]) ++
        Enum.map(Map.get(desc, :assoc_types, []), &Atom.to_string/1)

    with {:ok, env1} <- Cure.Elab.Declarations.declare_record(desc.name, record_params, fields, env) do
      if desc.object_safe == :ok do
        Cure.Elab.Declarations.declare_dyn_existential(dyn_family_atom(desc.name), desc.name, env1)
      else
        {:ok, env1}
      end
    end
  end

  defp declare_dictionary_former(_desc, env), do: {:ok, env}

  @doc false
  def dyn_family_atom(iface_name) when is_atom(iface_name), do: :"__dyn_#{iface_name}"

  @doc "Return the interface descriptor whose `dyn` existential family is `family_atom`, or nil."
  @spec for_dyn_family(Env.t() | Cure.Core.Env.t(), atom()) :: map() | nil
  def for_dyn_family(%Env{interfaces: ifaces}, family_atom) when is_atom(family_atom) do
    Enum.find_value(ifaces, fn {_name, desc} ->
      if Map.get(desc, :dyn_family) == family_atom, do: desc
    end)
  end

  def for_dyn_family(%Cure.Core.Env{}, family_atom) when is_atom(family_atom), do: nil

  @doc "Resolve a bare (`Show`) or module-qualified (`Std.Show.Show`) interface name."
  @spec resolve_interface(Env.t(), String.t()) :: {:ok, map()} | :error
  def resolve_interface(%Env{interfaces: ifaces}, name) when is_binary(name) do
    resolve_interface_prefix(ifaces, String.split(name, "."))
  end

  @doc """
  Resolve an associated-type projection such as `"Collection.Item"` or
  `"Mod.Collection.Item"` to `{:ok, desc, assoc_atom}` when the prefix names an
  in-scope interface declaring that associated type, or `:error` otherwise.
  """
  @spec resolve_assoc_type(Env.t(), String.t()) :: {:ok, map(), atom()} | :error
  def resolve_assoc_type(%Env{interfaces: ifaces}, name) when is_binary(name) do
    if String.contains?(name, ".") do
      parts = String.split(name, ".")
      assoc_str = List.last(parts)
      prefix_parts = Enum.drop(parts, -1)
      assoc_atom = String.to_atom(assoc_str)

      case resolve_interface_prefix(ifaces, prefix_parts) do
        {:ok, desc} ->
          if assoc_atom in Map.get(desc, :assoc_types, []),
            do: {:ok, desc, assoc_atom},
            else: :error

        :error ->
          :error
      end
    else
      :error
    end
  end

  @doc """
  Check whether an interface is object-safe for `dyn Interface` existentials:
    * `head_kind == :type` (not higher-kinded)
    * single head parameter and no associated types
    * every runtime (non-law) method mentions `head_var` bare in exactly one
      parameter (the receiver), never in other parameters or the return type.
  """
  @spec object_safety(map()) :: :ok | {:error, term()}
  def object_safety(%{head_kind: kind}) when kind != :type, do: {:error, :higher_kinded}
  def object_safety(%{head_var: nil}), do: {:error, :no_head_parameter}
  def object_safety(%{head_vars: vars}) when is_list(vars) and length(vars) > 1, do: {:error, :multi_parameter}
  def object_safety(%{assoc_types: assocs}) when is_list(assocs) and assocs != [], do: {:error, :has_associated_types}

  def object_safety(%{head_var: head_var, method_order: order, methods: methods}) do
    Enum.reduce_while(order, :ok, fn method, :ok ->
      info = Map.fetch!(methods, method)

      if Map.get(info, :law, false) do
        {:cont, :ok}
      else
        case method_object_safety(method, info, head_var) do
          :ok -> {:cont, :ok}
          {:error, _} = err -> {:halt, err}
        end
      end
    end)
  end

  defp method_object_safety(method, info, head_var) do
    bare_receiver_count =
      Enum.count(info.params, fn {:param, pm, _} ->
        match?({:variable, _, ^head_var}, Keyword.get(pm, :type))
      end)

    non_bare_param_mention? =
      Enum.any?(info.params, fn {:param, pm, _} ->
        type = Keyword.get(pm, :type)
        not match?({:variable, _, ^head_var}, type) and ast_mentions_any?(type, [head_var])
      end)

    return_mention? = ast_mentions_any?(info.return_type, [head_var])

    cond do
      bare_receiver_count == 0 ->
        {:error, {:method_missing_receiver, method}}

      bare_receiver_count > 1 or non_bare_param_mention? ->
        {:error, {:method_multiple_head_positions, method}}

      return_mention? ->
        {:error, {:method_returns_head_type, method}}

      true ->
        :ok
    end
  end

  @doc "All interface descriptors in scope whose method set contains `method`."
  @spec owners_for_method(Env.t(), atom()) :: [map()]
  def owners_for_method(%Env{interface_methods: methods}, method), do: Map.get(methods, method, [])

  @doc "The unique interface descriptor whose method set contains `method`, or nil."
  @spec for_method(Env.t(), atom()) :: map() | nil
  def for_method(%Env{interface_methods: methods}, method) do
    case Map.get(methods, method) do
      [desc] -> desc
      _ -> nil
    end
  end

  @doc """
  Resolve a qualified interface method call such as `"Show.show"` or
  `"Std.Show.Show.show"` to `{:ok, desc, method_atom}` when the prefix names an
  in-scope interface owning that method, or `:error` otherwise.
  """
  @spec resolve_qualified_method(Env.t(), String.t()) :: {:ok, map(), atom()} | :error
  def resolve_qualified_method(%Env{interfaces: ifaces}, name) when is_binary(name) do
    if String.contains?(name, ".") do
      parts = String.split(name, ".")
      method_str = List.last(parts)
      prefix_parts = Enum.drop(parts, -1)
      method_atom = String.to_atom(method_str)

      case resolve_interface_prefix(ifaces, prefix_parts) do
        {:ok, desc} ->
          if Map.has_key?(desc.methods, method_atom),
            do: {:ok, desc, method_atom},
            else: :error

        :error ->
          :error
      end
    else
      :error
    end
  end

  defp resolve_interface_prefix(ifaces, [iface_name]) do
    case Map.get(ifaces, String.to_atom(iface_name)) do
      nil -> :error
      desc -> {:ok, desc}
    end
  end

  defp resolve_interface_prefix(ifaces, prefix_parts) when length(prefix_parts) > 1 do
    iface_atom = prefix_parts |> List.last() |> String.to_atom()
    mod_prefix = prefix_parts |> Enum.drop(-1) |> Enum.join(".")

    case Map.get(ifaces, iface_atom) do
      %{owner: ^mod_prefix} = desc -> {:ok, desc}
      _ -> :error
    end
  end

  @doc false
  @spec merge_tables(map(), map()) :: {:ok, map()} | {:error, term()}
  def merge_tables(left, right) when is_map(left) and is_map(right) do
    {:ok, Map.merge(left, right)}
  end

  defp extract_assoc_types(body) do
    Enum.reduce(body, {[], %{}}, fn
      {:assoc_type, meta, _}, {names, defaults} ->
        atom = meta |> Keyword.fetch!(:name) |> String.to_atom()
        default = Keyword.get(meta, :default)
        defaults1 = if default != nil, do: Map.put(defaults, atom, default), else: defaults
        {names ++ [atom], defaults1}

      _, acc ->
        acc
    end)
  end

  # -- descriptor construction ------------------------------------------------

  # method_map: %{method_atom => %{name, params, return_type, type_ast}} where
  # `type_ast` is the synthesized surface function-type `T1 -> ... -> Tn -> R`
  # (the interface record's field type for this method).
  defp build_method_map(methods) do
    methods
    |> Enum.flat_map(fn
      {:function_def, m, _body} ->
        mname = Keyword.fetch!(m, :name)
        params = Keyword.get(m, :params, [])
        return_type = Keyword.get(m, :return_type)
        law? = law_method?(m)

        [
          {String.to_atom(mname),
           %{
             name: mname,
             params: params,
             return_type: return_type,
             law: law?,
             grade: if(law?, do: Cure.Core.Grade.zero(), else: Cure.Core.Grade.unrestricted()),
             type_ast: method_type_ast(params, return_type, law?)
           }}
        ]

      _ ->
        []
    end)
    |> Map.new()
  end

  defp law_method?(meta) when is_list(meta) do
    meta
    |> Keyword.get_values(:decorator)
    |> Enum.any?(fn
      {:decorator, dm, _args} -> Keyword.get(dm, :name) in [:law, :erased]
      _ -> false
    end)
  end

  defp method_order(methods) do
    methods
    |> Enum.flat_map(fn
      {:function_def, m, _body} -> [String.to_atom(Keyword.fetch!(m, :name))]
      _ -> []
    end)
  end

  # Fold a method's parameter types + return type into a surface function-type
  # AST `T1 -> ... -> Tn -> R`, the shape `idx_to_core` lowers to a Pi chain
  # (`{:function_call, [function_type: true], [doms..., result]}`).
  # For dependent laws (or any method whose return type mentions parameter names),
  # preserve parameter names as `{:named_dom, [name: pname], [type]}` so `arrow_to_pi`
  # builds a dependent Π telescope.
  defp method_type_ast(params, return_type, law?) do
    param_names = Enum.map(params, fn {:param, _pm, pname} -> to_string(pname) end)
    dependent? = law? or ast_mentions_any?(return_type, param_names)

    dom_asts =
      Enum.map(params, fn {:param, pm, pname} ->
        type = Keyword.fetch!(pm, :type)

        if dependent? do
          {:named_dom, [name: to_string(pname)], [type]}
        else
          type
        end
      end)

    {:function_call, [function_type: true], dom_asts ++ [return_type]}
  end

  defp ast_mentions_any?({:variable, _meta, name}, names), do: name in names

  defp ast_mentions_any?({_tag, _meta, children}, names) when is_list(children),
    do: Enum.any?(children, &ast_mentions_any?(&1, names))

  defp ast_mentions_any?(list, names) when is_list(list),
    do: Enum.any?(list, &ast_mentions_any?(&1, names))

  defp ast_mentions_any?(_other, _names), do: false

  # -- head-kind inference ----------------------------------------------------

  # Scan every method signature (param types + return type) for uses of the head
  # variable. A bare occurrence (`a`) contributes `:type`; an applied occurrence
  # (`a(...)`, i.e. `f(x)`) contributes `:arrow`. Both present ⇒ inconsistent.
  defp infer_head_kind(_name, nil, _methods, _meta), do: {:ok, :type}

  defp infer_head_kind(name, head_var, methods, interface_meta) do
    uses =
      methods
      |> Enum.flat_map(&method_type_asts/1)
      |> Enum.reduce(MapSet.new(), fn ast, acc -> collect_head_uses(ast, head_var, acc) end)

    cond do
      MapSet.member?(uses, :bare) and MapSet.member?(uses, :applied) ->
        sites = head_use_sites(methods, head_var)
        primary = Enum.find(sites, &(&1.kind == :applied)) || List.first(sites)
        interface_info = Metadata.source_info(interface_meta)

        {:error,
         {:source_context, {:inconsistent_head_kind, name},
          %{
            span: primary && primary.span,
            interface: name,
            head_parameter: head_var,
            head_uses: sites,
            declaration_span: interface_info && interface_info.whole,
            declaration_name_span: interface_info && interface_info.name,
            checking: name,
            expectation_origin: :interface_head_kind,
            expression_category: :interface_type
          }}}

      MapSet.member?(uses, :applied) ->
        {:ok, {:arrow, :type, :type}}

      true ->
        {:ok, :type}
    end
  end

  defp method_type_asts({:function_def, m, _body}) do
    param_types = m |> Keyword.get(:params, []) |> Enum.map(fn {:param, pm, _} -> Keyword.fetch!(pm, :type) end)

    case Keyword.get(m, :return_type) do
      nil -> param_types
      rt -> param_types ++ [rt]
    end
  end

  defp method_type_asts(_), do: []

  # Walk a type AST accumulating {:bare, :applied} head-var uses.
  defp collect_head_uses({:variable, _meta, name}, head_var, acc) do
    if name == head_var, do: MapSet.put(acc, :bare), else: acc
  end

  defp collect_head_uses({:function_call, fmeta, args}, head_var, acc) do
    acc =
      cond do
        Keyword.get(fmeta, :function_type) -> acc
        Keyword.get(fmeta, :name) == head_var -> MapSet.put(acc, :applied)
        true -> acc
      end

    Enum.reduce(args, acc, fn a, inner -> collect_head_uses(a, head_var, inner) end)
  end

  defp collect_head_uses(_other, _head_var, acc), do: acc

  defp head_use_sites(methods, head_var) do
    Enum.flat_map(methods, fn
      {:function_def, meta, _body} ->
        method = Keyword.get(meta, :name)

        meta
        |> Keyword.get(:params, [])
        |> Enum.map(fn {:param, parameter_meta, _name} -> Keyword.get(parameter_meta, :type) end)
        |> then(fn types -> List.wrap(Keyword.get(meta, :return_type)) ++ types end)
        |> Enum.flat_map(&collect_head_use_sites(&1, head_var, method))

      _other ->
        []
    end)
  end

  defp collect_head_use_sites({:variable, meta, name}, head_var, method) do
    if name == head_var,
      do: [%{kind: :bare, method: method, span: ast_role_span(meta, :name)}],
      else: []
  end

  defp collect_head_use_sites({:function_call, meta, arguments}, head_var, method) do
    own =
      if Keyword.get(meta, :function_type) != true and Keyword.get(meta, :name) == head_var do
        [%{kind: :applied, method: method, span: ast_role_span(meta, :callee)}]
      else
        []
      end

    own ++ Enum.flat_map(arguments, &collect_head_use_sites(&1, head_var, method))
  end

  defp collect_head_use_sites({_tag, _meta, children}, head_var, method) when is_list(children),
    do: Enum.flat_map(children, &collect_head_use_sites(&1, head_var, method))

  defp collect_head_use_sites(list, head_var, method) when is_list(list),
    do: Enum.flat_map(list, &collect_head_use_sites(&1, head_var, method))

  defp collect_head_use_sites(_other, _head_var, _method), do: []

  defp ast_role_span(meta, role) do
    case Metadata.source_info(meta) do
      %Cure.MetaAST.SourceInfo{} = info -> Map.get(info, role) || info.name || info.whole
      _ -> nil
    end
  end
end
