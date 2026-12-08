defmodule Cure.Elab.DeclarationsTest do
  use ExUnit.Case, async: true
  alias Cure.Compiler.{Lexer, Parser}
  alias Cure.Elab.Env
  alias Cure.Elab.Declarations

  defp decls(src) do
    {:ok, toks} = Lexer.tokenize(src, emit_events: false)
    {:ok, ast} = Parser.parse(toks, emit_events: false)

    case ast do
      {:block, _, items} -> items
      single -> [single]
    end
  end

  defp elaborate_all(src) do
    Enum.reduce_while(decls(src), {:ok, Env.empty()}, fn decl, {:ok, env} ->
      case Declarations.elaborate(decl, env) do
        {:ok, env2} -> {:cont, {:ok, env2}}
        err -> {:halt, err}
      end
    end)
  end

  test "elaborates a nullary ADT to a Core family at level 0" do
    assert {:ok, env} = elaborate_all("type Dec = Dcoupled | Causal\n")
    assert Cure.Elab.Env.family?(env, :Dec)
    assert Cure.Elab.Env.get_family(env, :Dec).sort == Cure.Core.Sort.finite_zero()
    assert Cure.Elab.Env.ctor_family(env, :Causal) == :Dec
    assert Cure.Elab.Env.ctor_family(env, :Dcoupled) == :Dec
  end

  test "a constructor field of type Type forces the family to level 1" do
    assert {:ok, env} = elaborate_all("type Sig = C(Type) | E(Type)\n")
    assert Cure.Elab.Env.get_family(env, :Sig).sort == Cure.Core.Sort.finite_closed(1)
  end

  test "elaborates a recursive ADT (SVDesc) and accepts it (strictly positive)" do
    src = "type Sig = C(Type) | E(Type)\ntype SVDesc = SVNil | SVCons(Sig, SVDesc)\n"
    assert {:ok, env} = elaborate_all(src)
    assert Cure.Elab.Env.family?(env, :SVDesc)
    assert length(Cure.Elab.Env.arg_telescope(env, :SVCons)) == 2
  end
end
