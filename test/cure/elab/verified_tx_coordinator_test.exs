defmodule Cure.Elab.VerifiedTxCoordinatorTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler
  alias Cure.Core.Kernel
  alias Cure.Elab.Program

  test "compiles, kernel-checks, and executes the unified verified concurrency showcase" do
    source = File.read!(Path.expand("../../../examples/verified_tx_coordinator.cure", __DIR__))

    assert {:ok, env} = Program.elaborate(source)

    for name <- [
          :"VerifiedTxCoordinator#redeem_lease",
          :"VerifiedTxCoordinator#replica_converge",
          :"VerifiedTxCoordinator#replica_replay_safe",
          :"VerifiedTxCoordinator#record_commit"
        ] do
      assert :ok = Kernel.check_def(Cure.Elab.Env.to_core(env), name)
    end

    assert {:ok, mod} =
             Compiler.compile_and_load("""
             mod VerifiedTxCoordinator.Runtime
               use Std.Nat
               use Std.CRDT.Proof

               type CommitLease = Lease(Nat)

               @total true
               fn redeem_lease(@linear lease: CommitLease) -> Nat = match lease
                 Lease(tx_id) -> tx_id

               @total true
               fn record_commit(replica: GCounter2, @linear lease: CommitLease) -> GCounter2 = match lease
                 Lease(tx_id) -> gcounter2_merge(replica, GCounter2(tx_id, Z()))
             end
             """)

    assert 42 == mod.redeem_lease({:Lease, 42})
    assert {:GCounter2, 5, 2} == mod.record_commit({:GCounter2, 3, 2}, {:Lease, 5})
    assert {:GCounter2, 5, 2} == mod.record_commit({:GCounter2, 5, 2}, {:Lease, 2})
  end

  test "QTT linearity rejects leaking or duplicating a CommitLease" do
    leak_source = """
    mod VerifiedTxCoordinator.Leak
      use Std.Nat
      type CommitLease = Lease(Nat)
      fn bad_leak(@linear lease: CommitLease) -> Nat = Z()
    end
    """

    dup_source = """
    mod VerifiedTxCoordinator.Dup
      use Std.Nat
      type CommitLease = Lease(Nat)
      fn consume(@linear lease: CommitLease) -> Nat = match lease
        Lease(n) -> n
      fn bad_dup(@linear lease: CommitLease) -> Nat = plus(consume(lease), consume(lease))
    end
    """

    assert {:error, _} = Program.elaborate(leak_source)
    assert {:error, _} = Program.elaborate(dup_source)
  end
end
