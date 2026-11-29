defmodule Cure.Elab.TotalityClosureTest do
  use ExUnit.Case, async: false
  alias Cure.Core.{Inductive, Env}
  alias Cure.Elab.TotalityClosure

  @dec {:data, :Dec, [], []}
  @dcoupled {:ctor, :Dcoupled, []}
  @causal {:ctor, :Causal, []}
  @svdesc {:data, :SVDesc, [], []}
  @dec_motive {:lam, Cure.Core.Grade.unrestricted(), @dec, @dec}

  defp and_type, do: {:pi, Cure.Core.Grade.unrestricted(), @dec, {:pi, Cure.Core.Grade.unrestricted(), @dec, @dec}}

  defp and_body do
    inner = {:case, {:var, 0}, @dec_motive, [{:Dcoupled, 0, @dcoupled}, {:Causal, 0, @causal}]}

    {:lam, Cure.Core.Grade.unrestricted(), @dec,
     {:lam, Cure.Core.Grade.unrestricted(), @dec,
      {:case, {:var, 1}, @dec_motive, [{:Dcoupled, 0, @dcoupled}, {:Causal, 0, inner}]}}}
  end

  # SF's seq has result index and(d1,d2); `and` is registered with body `and_b`.
  defp env_with(and_b) do
    and_term = {:app, {:app, {:global, :and}, {:var, 3}}, {:var, 2}}

    seq =
      Inductive.ctor(
        :seq,
        [
          {:as, @svdesc},
          {:bs, @svdesc},
          {:cs, @svdesc},
          {:d1, @dec},
          {:d2, @dec},
          {:l, {:data, :SF, [], [{:var, 4}, {:var, 3}, {:var, 1}]}},
          {:r, {:data, :SF, [], [{:var, 4}, {:var, 3}, {:var, 1}]}}
        ],
        [{:var, 6}, {:var, 4}, and_term]
      )

    sf = Inductive.family(:SF, [], [{:as, @svdesc}, {:bs, @svdesc}, {:d, @dec}], Cure.Core.Sort.finite_closed(0))

    Env.empty()
    |> Inductive.declare(Inductive.family(:SVDesc, [], [], Cure.Core.Sort.finite_closed(0)), [])
    |> Inductive.declare(Inductive.family(:Dec, [], [], Cure.Core.Sort.finite_closed(0)), [
      Inductive.ctor(:Dcoupled, [], []),
      Inductive.ctor(:Causal, [], [])
    ])
    |> Inductive.declare(sf, [seq])
    |> Env.add_def(:and, and_type(), and_b)
  end

  test "and is reached as a type-level function via seq's index expression" do
    assert MapSet.member?(TotalityClosure.type_level_fns(env_with(and_body())), :and)
  end

  test "certifying type-level functions succeeds for a total and" do
    assert {:ok, env2} = TotalityClosure.certify_type_level(env_with(and_body()))
    assert Env.certified?(env2, :and)
    assert map_size(env2.totality_components) == 1
    assert is_binary(env2.totality_component_of.and)
  end

  test "a non-total function used in a type raises :totality_required naming it" do
    # and = and (non-terminating) but used in seq's index
    assert {:error, {:totality_required, :and}} =
             TotalityClosure.certify_type_level(env_with({:global, :and}))
  end

  test "a partial runtime-only def is not required to be total" do
    env = env_with(and_body()) |> Env.add_def(:rt, @dec, {:global, :rt})
    refute MapSet.member?(TotalityClosure.type_level_fns(env), :rt)
    assert {:ok, _env2} = TotalityClosure.certify_type_level(env)
  end

  test "a missing type-level callee reports its exact canonical closure path" do
    assert {:error, {:totality_closure_unresolved, %{definition: :missing, closure_path: [:and, :missing], root: :and}}} =
             TotalityClosure.certify_type_level_detailed(env_with({:global, :missing}))
  end

  test "a missing compile-time root is not silently filtered from certification" do
    assert {:error, {:totality_closure_unresolved, %{definition: :missing, closure_path: [:missing], root: :missing}}} =
             TotalityClosure.certify_roots(Env.empty(), [:missing])
  end

  test "a warm component cache hit performs no closure composition" do
    :ok = Cure.Pipeline.Events.subscribe(:type_checker, :totality_metric)
    env = env_with(and_body())

    certified = TotalityClosure.certify_available(env, :and)
    assert Env.total?(certified, :and)

    assert_receive {Cure.Pipeline.Events, :type_checker, :totality_metric, %{operation: :scc_proposal}, _metadata}

    # `and` is an acyclic singleton. Like Agda's non-recursive definitions it
    # certifies from the verified partition alone and generates no matrix closure.
    refute_receive {Cure.Pipeline.Events, :type_checker, :totality_metric,
                    %{operation: :closure_generation, members: [:and]}, _metadata},
                   20

    drain_totality_metrics()

    again = TotalityClosure.certify_available(certified, :and)
    assert Env.total?(again, :and)

    refute_receive {Cure.Pipeline.Events, :type_checker, :totality_metric,
                    %{operation: :closure_generation, members: [:and]}, _metadata},
                   20
  end

  test "certify_type_level and certify_roots skip already-sealed recursive components" do
    :ok = Cure.Pipeline.Events.subscribe(:type_checker, :totality_metric)

    nat = {:data, :Nat, [], []}
    nat_motive = {:lam, Cure.Core.Grade.unrestricted(), nat, nat}
    nat_id_type = {:pi, Cure.Core.Grade.unrestricted(), nat, nat}

    nat_id_body =
      {:lam, Cure.Core.Grade.unrestricted(), nat,
       {:case, {:var, 0}, nat_motive,
        [
          {:Z, 0, {:ctor, :Z, []}},
          {:S, 1, {:ctor, :S, [{:app, {:global, :nat_id}, {:var, 0}}]}}
        ]}}

    tag_family = Inductive.family(:Tag, [], [{:n, nat}], Cure.Core.Sort.finite_closed(0))
    tag_ctor = Inductive.ctor(:MkTag, [{:n, nat}], [{:app, {:global, :nat_id}, {:var, 0}}])

    env =
      Env.empty()
      |> Inductive.declare(
        Inductive.family(:Nat, [], [], Cure.Core.Sort.finite_closed(0)),
        [Inductive.ctor(:Z, [], []), Inductive.ctor(:S, [{:prev, nat}], [])]
      )
      |> Inductive.declare(tag_family, [tag_ctor])
      |> Env.add_def(:nat_id, nat_id_type, nat_id_body)

    assert {:ok, certified} = TotalityClosure.certify_type_level(env)
    assert Env.total?(certified, :nat_id)

    assert_receive {Cure.Pipeline.Events, :type_checker, :totality_metric,
                    %{operation: :closure_generation, members: [:nat_id]}, _metadata}

    drain_totality_metrics()

    assert {:ok, ^certified} = TotalityClosure.certify_type_level(certified)
    assert {:ok, ^certified} = TotalityClosure.certify_roots(certified, [:nat_id])

    refute_receive {Cure.Pipeline.Events, :type_checker, :totality_metric, %{operation: :closure_generation},
                    _metadata},
                   20

    refute_receive {Cure.Pipeline.Events, :type_checker, :totality_metric, %{operation: :scc_proposal}, _metadata}, 20
  end

  defp drain_totality_metrics do
    receive do
      {Cure.Pipeline.Events, :type_checker, :totality_metric, _payload, _metadata} ->
        drain_totality_metrics()
    after
      0 -> :ok
    end
  end
end
