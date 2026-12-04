defmodule Cure.Elab.PublishCheckedInterfaceTest do
  @moduledoc """
  `publish_checked_interface/1` decides whether a checked module is the
  canonical interface for its `source_path`. Living under a stdlib source
  directory is not enough to establish that, because a path is also the
  *documentation* home of every fence in its `##` comments: `mix cure.check.docs`
  compiles those fences with `file:` set to the file they were written in, so
  diagnostics anchor to the right line of the right document.

  Such a snippet is a different module with different content at the same path.
  Publishing it as canonical overwrites the interface memo with an entry keyed
  by the snippet's hash -- which no lookup for the real module can ever match --
  and writes the snippet's interface into the real module's on-disk artifact.
  """
  use ExUnit.Case, async: false

  alias Cure.Elab.Program

  @stdlib_path Path.expand("lib/std/core.cure")

  @tag :tmp_dir
  test "published interfaces retain requested installed-source paths", %{tmp_dir: root} do
    installed = Path.join(root, "std")
    File.cp_r!("lib/std", installed)
    previous = Application.fetch_env(:cure, :stdlib_source_dir)

    on_exit(fn ->
      case previous do
        {:ok, value} -> Application.put_env(:cure, :stdlib_source_dir, value)
        :error -> Application.delete_env(:cure, :stdlib_source_dir)
      end
    end)

    original = Path.expand("lib/std/string.cure")
    assert {:ok, published} = Program.module_interface("Std.String", original)
    Application.put_env(:cure, :stdlib_source_dir, installed)
    requested = Path.join(installed, "string.cure")

    for _attempt <- 1..2 do
      assert {:ok, relocated} = Program.module_interface("Std.String", requested)
      assert relocated.path == requested
      assert relocated.source_path == requested
      assert relocated.source_hash == published.source_hash
      assert relocated.interface_hash == published.interface_hash
      assert :ok = Cure.Compiler.ModuleInterface.validate(relocated)
    end

    assert {:ok, _env} =
             Cure.Compiler.check_source("""
             mod InstalledInterfaces
               use Std.String
               use Std.Char
               use Std.Binary
               fn keep(value: String) -> String = value
             end
             """)

    # Model an older path-keyed memo whose checked semantics are still valid,
    # but whose location predates installation. A comment-only version ensures
    # no published artifact matches, so this exercises the persistent fallback.
    content = File.read!(requested) <> "\n# installed cache version\n"
    File.write!(requested, content)
    hash = :crypto.hash(:sha256, content)
    cache_key = {Program, :module_interface, requested, Program.module_interface_cache_identity()}
    :persistent_term.put(cache_key, {:cached, hash, {:ok, %{published | source_hash: hash}}})

    try do
      assert {:ok, cached} = Program.module_interface("Std.String", requested)
      assert cached.path == requested
      assert cached.source_path == requested
      assert cached.source_hash == hash
      assert cached.interface_hash == published.interface_hash
    after
      :persistent_term.erase(cache_key)
    end
  end

  test "a documentation snippet does not publish itself as the module it is documented in" do
    cache_key = {Program, :module_interface, @stdlib_path, Program.module_interface_cache_identity()}
    real_hash = :crypto.hash(:sha256, File.read!(@stdlib_path))

    assert {:ok, _} = Program.module_interface("Std.Core", @stdlib_path)

    assert {:cached, ^real_hash, _} = :persistent_term.get(cache_key, :missing),
           "the premise of this test: the memo is keyed by the real file's hash"

    # Exactly what the doc gate does with a fence written in `lib/std/core.cure`:
    # compile it as its own module, attributed to the file that documents it.
    snippet = """
    mod DocSnippetProbe
      use Std.Core

      fn probe(x: Int) -> Int = x + 1
    """

    Cure.Compiler.compile_string(snippet, file: @stdlib_path)

    assert {:cached, ^real_hash, _} = :persistent_term.get(cache_key, :missing),
           "a snippet attributed to #{@stdlib_path} must not replace that path's canonical interface"
  end
end
