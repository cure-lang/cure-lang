defmodule Cure.Core.G2ProducerCorrespondenceTest do
  @moduledoc """
  G2 (M2 obligation 2) Elixir-producer correspondence conformance suite.

  Cross-checks `Cure.Core.ProofSnapshot.capture/1` against every universal
  invariant proved in `proof/Core/ProducerCorrespondence.agda` and
  `proof/Core/G2Admission.agda`:
    * family and global key preservation (bijective lookup agreement)
    * constructor declaration order preservation (`ctor_order`)
    * certification & totality subset invariants (`certified ⊆ totality ⊆ defs`)
    * fail-closed rejection of builtins, primitives, aliases, opaque families,
      unknown owners, dropped certified globals, and inconsistent certification.
  """
  use ExUnit.Case, async: true

  alias Cure.Core.{Inductive, ProofSnapshot}
  alias Cure.Test.ProofSnapshotFixture

  @u0 {:finite, Cure.Core.UniverseLevel.closed(0)}

  setup do
    {:ok, env: ProofSnapshotFixture.environment()}
  end

  test "capture/1 preserves every family key, global key, and constructor order", %{env: env} do
    assert {:ok, snapshot} = ProofSnapshot.capture(env)

    captured_family_names =
      snapshot["families"] |> Enum.map(& &1["name"]) |> MapSet.new()

    host_family_names =
      env.families |> Map.keys() |> Enum.map(&Atom.to_string/1) |> MapSet.new()

    assert captured_family_names == host_family_names

    captured_global_names =
      snapshot["globals"] |> Enum.map(& &1["name"]) |> MapSet.new()

    host_global_names =
      env.defs |> Map.keys() |> Enum.map(&Atom.to_string/1) |> MapSet.new()

    assert captured_global_names == host_global_names

    for fam_snap <- snapshot["families"] do
      host_fam = Map.fetch!(env.families, String.to_existing_atom(fam_snap["name"]))
      expected_order = Enum.map(host_fam.ctor_order, &Atom.to_string/1)
      actual_order = Enum.map(fam_snap["constructors"], & &1["name"])
      assert actual_order == expected_order
    end
  end

  test "capture/1 discharges certification and hidden-body invariants", %{env: env} do
    assert {:ok, %{"globals" => globals}} = ProofSnapshot.capture(env)

    for g <- globals do
      if g["certified"] do
        assert g["totality_certified"]
      end

      assert Map.has_key?(g, "body")
    end
  end

  test "capture/1 fails closed on every M2 obligation (2) violation", %{env: env} do
    assert {:error, %{reason: :unsupported_builtins}} =
             ProofSnapshot.capture(%{env | builtins: %{:"Std#Nat" => %{}}})

    assert {:error, %{reason: :unsupported_primitives}} =
             ProofSnapshot.capture(%{env | primitives: %{:"Std#add" => %{}}})

    assert {:error, %{reason: :unsupported_aliases}} =
             ProofSnapshot.capture(%{env | qualified_aliases: %{:"Alias#x" => :"Boundary#answer"}})

    assert {:error, %{reason: :unknown_certified_global}} =
             ProofSnapshot.capture(%{
               env
               | certified: MapSet.put(env.certified, :"Boundary#missing")
             })

    assert {:error, %{reason: :inconsistent_certification}} =
             ProofSnapshot.capture(%{env | totality_certified: MapSet.new()})

    assert {:error, %{reason: :unknown_owner}} =
             ProofSnapshot.capture(%{
               env
               | ctors: Map.put(env.ctors, :"Boundary#Ghost", %{name: :"Boundary#Ghost"}),
                 ctor_to_family: Map.put(env.ctor_to_family, :"Boundary#Ghost", :"Boundary#NoFam")
             })

    opaque_env = Inductive.declare(env, Inductive.opaque_family(:OpaqueCarrier, [], @u0), [])

    assert {:error, %{reason: :unsupported_opaque_family}} =
             ProofSnapshot.capture(opaque_env)
  end

  test "capture/1 is deterministic and immutable across repeated observations", %{env: env} do
    assert {:ok, snap1} = ProofSnapshot.capture(env)
    assert {:ok, snap2} = ProofSnapshot.capture(env)
    assert snap1 == snap2
  end
end
