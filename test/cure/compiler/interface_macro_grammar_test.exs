defmodule Cure.Compiler.InterfaceMacroGrammarTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler.ModulePipeline
  alias Cure.Compiler.ModulePipeline.Interface

  @tag :tmp_dir
  test "consumer imports syntax and tactic macro grammars from compiled .cureinterface without provider source", %{
    tmp_dir: tmp_dir
  } do
    provider_path = Path.join(tmp_dir, "provider.cure")
    consumer_path = Path.join(tmp_dir, "consumer.cure")
    iface_root = Path.join(tmp_dir, "interfaces")

    File.write!(provider_path, """
    mod IfaceMacro.Provider
      macro Macros
        syntax twice <n: Code> becomes n + n
        tactic close_eq becomes simplify
    end
    """)

    assert {:ok, provider_result} = ModulePipeline.check([provider_path])
    assert :ok = ModulePipeline.write_interfaces(provider_result, iface_root)

    # Confirm the serialized interface carries the exported macro rules.
    assert {:ok, iface_path} = ModulePipeline.interface_path(iface_root, "IfaceMacro.Provider")
    assert {:ok, loaded_interface} = Interface.read(iface_path)
    rules = Interface.macro_rules(loaded_interface)
    assert Map.has_key?(rules, "twice")
    assert Map.has_key?(rules, "close_eq")

    # Delete the provider source so the consumer MUST rely solely on the compiled interface.
    File.rm!(provider_path)
    refute File.exists?(provider_path)

    File.write!(consumer_path, """
    mod IfaceMacro.Consumer
      use IfaceMacro.Provider

      fn double_21() -> Int = twice 21

      fn id(x: Int) -> Int = x

      fn proof_id(x: Int) -> Equivalent(Int, id(x), x) = proof chain
        id(x) == x
        because close_eq
    end
    """)

    assert {:ok, consumer_result} =
             ModulePipeline.check([consumer_path],
               interface_roots: [iface_root]
             )

    assert Map.has_key?(consumer_result.interfaces, {"root", "IfaceMacro.Consumer"})
  end
end
