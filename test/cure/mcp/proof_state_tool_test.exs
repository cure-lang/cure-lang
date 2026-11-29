defmodule Cure.MCP.ProofStateToolTest do
  use ExUnit.Case, async: true

  alias Cure.MCP.Server

  test "tools/list advertises get_proof_state" do
    resp = Server.handle_request(%{"jsonrpc" => "2.0", "id" => 1, "method" => "tools/list"})
    names = Enum.map(resp["result"]["tools"], & &1["name"])
    assert "get_proof_state" in names
  end

  test "get_proof_state reports open hole goal and hypotheses" do
    source = """
    mod McpProof.Hole
      use Std.Equivalent

      fn later(x: Int) -> Equivalent(Int, x, x) = ?goal
    end
    """

    resp =
      Server.handle_request(%{
        "jsonrpc" => "2.0",
        "id" => 2,
        "method" => "tools/call",
        "params" => %{"name" => "get_proof_state", "arguments" => %{"source" => source}}
      })

    result = resp["result"]
    refute result["isError"]
    assert [%{"goal" => goal_str, "context" => ctx} | _] = result["structuredContent"]["goals"]
    assert goal_str =~ "Equivalent"
    assert Enum.any?(ctx, &(&1 =~ "x"))
  end

  test "get_proof_state reports no open goals for a closed proof" do
    source = """
    mod McpProof.Closed
      use Std.Equivalent

      fn same(x: Int) -> Equivalent(Int, x, x) = reflexive(x)
    end
    """

    resp =
      Server.handle_request(%{
        "jsonrpc" => "2.0",
        "id" => 3,
        "method" => "tools/call",
        "params" => %{"name" => "get_proof_state", "arguments" => %{"source" => source}}
      })

    result = resp["result"]
    refute result["isError"]
    assert result["structuredContent"]["status"] == "checked"
    assert result["structuredContent"]["goals"] == []
  end

  test "try_tactic closes a Nat ring hole and rejects a false tactic" do
    source = """
    mod McpProof.TryRing
      use Std.Equivalent
      use Std.Nat
      use Std.Proof

      fn swap(a: Nat, b: Nat) -> Equivalent(Nat, plus(a, b), plus(b, a)) = ?goal
    end
    """

    ok_resp =
      Server.handle_request(%{
        "jsonrpc" => "2.0",
        "id" => 4,
        "method" => "tools/call",
        "params" => %{"name" => "try_tactic", "arguments" => %{"source" => source, "tactic" => "by ring"}}
      })

    assert ok_resp["result"]["structuredContent"]["closed"] == true
    assert ok_resp["result"]["structuredContent"]["remaining_goals"] == []

    bad_resp =
      Server.handle_request(%{
        "jsonrpc" => "2.0",
        "id" => 5,
        "method" => "tools/call",
        "params" => %{"name" => "try_tactic", "arguments" => %{"source" => source, "tactic" => "by assumption"}}
      })

    assert bad_resp["result"]["structuredContent"]["closed"] == false
    assert is_binary(bad_resp["result"]["structuredContent"]["diagnostic"])
  end

  test "try_tactic captures simp? rule traces" do
    source = """
    mod McpProof.SimpTrace
      use Std.Equivalent

      type Nat = Z | S(Nat)

      fn plus(a: Nat, b: Nat) -> Nat = match a
        Z() -> b
        S(k) -> S(plus(k, b))

      @simp
      fn plus_z(n: Nat) -> Equivalent(Nat, plus(n, Z()), n) = induction n
        case Z => reflexive(Z())
        case S(k, ih) => rewrite ih in reflexive(S(k))

      fn theorem(n: Nat) -> Equivalent(Nat, plus(n, Z()), n) = proof chain
        plus(n, Z()) == n
        because
          ?step
    end
    """

    resp =
      Server.handle_request(%{
        "jsonrpc" => "2.0",
        "id" => 6,
        "method" => "tools/call",
        "params" => %{
          "name" => "try_tactic",
          "arguments" => %{"source" => source, "hole" => "?step", "tactic" => "simp?"}
        }
      })

    structured = resp["result"]["structuredContent"]
    assert structured["closed"] == true
    assert [%{"lemmas" => lemmas} | _] = structured["simp_trace"]
    assert Enum.any?(lemmas, &String.contains?(&1, "plus_z"))
  end
end
