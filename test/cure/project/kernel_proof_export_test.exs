defmodule Cure.Project.KernelProofExportTest do
  use ExUnit.Case, async: false

  alias Cure.Project.Proof

  setup do
    tmp =
      Path.join(
        System.tmp_dir!(),
        "cure_kernel_proof_export_#{System.unique_integer([:positive])}"
      )

    lib_dir = Path.join(tmp, "lib")
    File.mkdir_p!(lib_dir)

    File.write!(Path.join(tmp, "Cure.toml"), """
    [project]
    name = "kernel_proof_demo"
    version = "0.1.0"
    edition = "2026"
    """)

    File.write!(Path.join(lib_dir, "first_proof.cure"), """
    proof Demo.FirstProof
      use Std.Equivalent
      use Std.Nat

      fn zero_plus(n: Nat) -> Equivalent(Nat, plus(Z(), n), n) = reflexive(n)
    """)

    File.write!(Path.join(lib_dir, "second_proof.cure"), """
    proof Demo.SecondProof
      use Std.Equivalent
      use Std.Nat

      fn one_plus_one() -> Equivalent(Nat, plus(S(Z()), S(Z())), S(S(Z()))) = proof chain
        plus(S(Z()), S(Z())) == S(S(Z()))
        because simplify
    """)

    on_exit(fn -> File.rm_rf!(tmp) end)
    %{root: tmp, lib_dir: lib_dir}
  end

  test "collects multiple proof modules without clobbering, serializes, and replays in kernel", %{
    root: root
  } do
    assert {:ok, certs} = Proof.collect(root)
    assert length(certs) == 2

    modules = certs |> Enum.map(& &1.module) |> Enum.sort()
    assert modules == ["Demo.FirstProof", "Demo.SecondProof"]
    assert Enum.all?(certs, &(&1.kind == :kernel_proof))

    bytes = Proof.serialize(certs)
    assert {:ok, decoded} = Proof.deserialize(bytes)
    assert {:ok, 2} = Proof.verify(decoded, strict: true)
  end

  test "rejects tampered proof bodies, mismatched statements, holes, and non-total proofs", %{
    root: root
  } do
    assert {:ok, [first | _]} = Proof.collect(root)
    [%{name: thm_name}] = first.statement.theorems

    # 1. Tamper with the proof body so it does not type-check against the theorem type
    tampered_body =
      put_in(first, [:witness, :env, Access.key!(:defs), thm_name, :body], {:ctor, :"Std.Nat#Z", []})

    assert {:error, [{_, _, _reason}]} = Proof.verify([tampered_body], strict: true)

    # 2. Tamper with the recorded theorem statement
    tampered_stmt = put_in(first.statement.theorems, [%{name: thm_name, type: {:type, 0}}])

    assert {:error, [{_, _, {:statement_mismatch, ^thm_name}}]} =
             Proof.verify([tampered_stmt], strict: true)

    # 3. Inject a development hole into the proof body
    hole_cert =
      put_in(first, [:witness, :env, Access.key!(:defs), thm_name, :body], {:hole, "todo"})

    assert {:error, [{_, _, {:incomplete_proof_body, ^thm_name}}]} =
             Proof.verify([hole_cert], strict: true)

    # 4. Strip totality certification from the theorem
    non_total_env = %{
      first.witness.env
      | totality_certified: MapSet.delete(first.witness.env.totality_certified, thm_name)
    }

    non_total_cert = put_in(first.witness.env, non_total_env)

    assert {:error, [{_, _, {:proof_not_total, ^thm_name}}]} =
             Proof.verify([non_total_cert], strict: true)

    # 5. Remove the theorem from the carried env
    missing_env = %{first.witness.env | defs: Map.delete(first.witness.env.defs, thm_name)}
    missing_cert = put_in(first.witness.env, missing_env)

    assert {:error, [{_, _, {:missing_theorem, ^thm_name}}]} =
             Proof.verify([missing_cert], strict: true)
  end

  test "collect/1 propagates compile errors instead of suppressing them", %{
    root: root,
    lib_dir: lib_dir
  } do
    File.write!(Path.join(lib_dir, "broken_proof.cure"), """
    proof Demo.BrokenProof
      use Std.Equivalent
      use Std.Nat

      fn bogus() -> Equivalent(Nat, Z(), S(Z())) = reflexive(Z())
    """)

    assert {:error, _reason} = Proof.collect(root)
  end

  test "collect/1 resolves cross-root imports from proofs/ into lib/ during parsing", %{
    root: root,
    lib_dir: lib_dir
  } do
    proofs_dir = Path.join(root, "proofs")
    File.mkdir_p!(proofs_dir)

    File.write!(Path.join(lib_dir, "helper.cure"), """
    mod Demo.Helper
      use Std.Nat

      @reducible
      fn id_nat(n: Nat) -> Nat = n
    """)

    File.write!(Path.join(proofs_dir, "cross_root_proof.cure"), """
    proof Demo.CrossRootProof
      use Std.Equivalent
      use Std.Nat
      use Demo.Helper

      fn id_refl(n: Nat) -> Equivalent(Nat, id_nat(n), n) = reflexive(n)
    """)

    assert {:ok, certs} = Proof.collect(root)
    modules = certs |> Enum.map(& &1.module) |> Enum.sort()
    assert "Demo.CrossRootProof" in modules
    assert {:ok, 3} = Proof.verify(certs, strict: true)
  end
end
