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
end
