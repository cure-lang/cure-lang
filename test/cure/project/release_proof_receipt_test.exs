defmodule Cure.Project.ReleaseProofReceiptTest do
  use ExUnit.Case, async: true

  alias Cure.Project.Proof

  setup do
    tmp =
      Path.join(
        System.tmp_dir!(),
        "cure_release_receipt_#{System.unique_integer([:positive])}"
      )

    ebin = Path.join([tmp, "lib", "demo-0.1.0", "ebin"])
    File.mkdir_p!(ebin)
    beam_a = Path.join(ebin, "Elixir.Demo.A.beam")
    beam_b = Path.join(ebin, "Elixir.Demo.B.beam")
    File.write!(beam_a, "FOR1_FAKE_BEAM_A")
    File.write!(beam_b, "FOR1_FAKE_BEAM_B")

    on_exit(fn -> File.rm_rf!(tmp) end)
    %{root: tmp, ebin: ebin, beam_a: beam_a, beam_b: beam_b}
  end

  test "builds, serializes, and offline-verifies a release proof receipt", %{root: root} do
    receipt = Proof.build_release_receipt("demo", "0.1.0", root)
    assert receipt.kind == :release_receipt
    assert receipt.witness.beam_count == 2

    bytes = Proof.serialize([receipt])
    assert {:ok, [decoded]} = Proof.deserialize(bytes)
    assert {:ok, 1} = Proof.verify([decoded], root: root, strict: true)
  end

  test "fails closed when a BEAM artifact is tampered, missing, or unexpectedly added", %{
    root: root,
    ebin: ebin,
    beam_a: beam_a
  } do
    receipt = Proof.build_release_receipt("demo", "0.1.0", root)

    # 1. Tamper with one byte of beam_a
    File.write!(beam_a, "FOR1_TAMPERED_A!")

    assert {:error, [{"demo", _, {:beam_digest_mismatch, "lib/demo-0.1.0/ebin/Elixir.Demo.A.beam"}}]} =
             Proof.verify([receipt], root: root, strict: true)

    # 2. Delete beam_a
    File.rm!(beam_a)

    assert {:error, [{"demo", _, {:missing_beam, "lib/demo-0.1.0/ebin/Elixir.Demo.A.beam"}}]} =
             Proof.verify([receipt], root: root, strict: true)

    # 3. Restore beam_a and inject an unrecorded BEAM file
    File.write!(beam_a, "FOR1_FAKE_BEAM_A")
    extra = Path.join(ebin, "Elixir.Demo.Injected.beam")
    File.write!(extra, "FOR1_INJECTED")

    assert {:error, [{"demo", _, {:unexpected_beams, ["lib/demo-0.1.0/ebin/Elixir.Demo.Injected.beam"]}}]} =
             Proof.verify([receipt], root: root, strict: true)
  end

  test "strict mode refuses permissive unverified SMT and totality fallback stubs" do
    smt_stub = %{module: "M", kind: :smt, statement: %{query: "q"}, witness: %{model: "m"}}
    totality_stub = %{module: "M", kind: :totality, statement: :raw, witness: :none}

    # Backwards-compatible non-strict mode
    assert {:ok, 2} = Proof.verify([smt_stub, totality_stub])

    # Fail-closed strict mode
    assert {:error, [{"M", _, :unverified_strict}, {"M", _, :unverified_strict}]} =
             Proof.verify([smt_stub, totality_stub], strict: true)
  end
end
