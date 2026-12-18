defmodule Cure.Elab.InterfaceMethodConflictDiagnosticTest do
  use ExUnit.Case, async: true

  alias Cure.Compiler.Errors
  alias Cure.Diagnostic.Renderer
  alias Cure.Elab.Program

  @moduletag :tmp_dir

  setup %{tmp_dir: dir} do
    previous = Process.get(:cure_source_roots)
    Process.put(:cure_source_roots, [dir])

    on_exit(fn ->
      if previous,
        do: Process.put(:cure_source_roots, previous),
        else: Process.delete(:cure_source_roots)
    end)

    :ok
  end

  test "an unqualified call to a shared interface method labels the call and both declarations" do
    source =
      "mod M\n  interface Eqs(a)\n    fn size(x: a) -> Int\n  interface Ord(a)\n    fn size(x: a) -> Bool\n  implementation Eqs for Int\n    fn size(x: Int) -> Int = x\n  implementation Ord for Int\n    fn size(x: Int) -> Bool = true\n  fn bad(x: Int) -> Int = size(x)\nend\n"

    {diagnostic, registry, error} = diagnostic(source, "method_conflict.cure")

    assert {:ambiguous_method, :size, [:Eqs, :Ord]} = Program.semantic_error(error)

    rendered = Renderer.plain(diagnostic, registry, width: 80)
    assert rendered =~ "METHOD `SIZE` IS DECLARED BY MULTIPLE INTERFACES [E089]"
    assert rendered =~ "Eqs.size(...)"
    assert rendered =~ "Ord.size(...)"

    lsp = Renderer.lsp(diagnostic, registry)

    assert lsp["data"]["payload"] == %{
             "declarations" => [%{"interface" => "Eqs"}, %{"interface" => "Ord"}],
             "interfaces" => ["Eqs", "Ord"],
             "kind" => "ambiguous_method",
             "method" => "size"
           }

    assert [%{"applicability" => "manual", "edits" => []}] = lsp["data"]["suggestions"]

    fixed = String.replace(source, "size(x)", "Eqs.size(x)")
    assert {:ok, _environment} = Program.elaborate(fixed, file: "method_conflict_fixed.cure")
  end

  test "interfaces that become co-visible through separate modules may be disambiguated by qualification", %{
    tmp_dir: dir
  } do
    File.write!(
      Path.join(dir, "left.cure"),
      "mod Conflict.Left\n  interface Left(a)\n    fn size(value: a) -> Int\n  implementation Left for Int\n    fn size(value: Int) -> Int = value\n"
    )

    File.write!(
      Path.join(dir, "right.cure"),
      "mod Conflict.Right\n  interface Right(a)\n    fn size(value: a) -> Bool\n  implementation Right for Int\n    fn size(value: Int) -> Bool = true\n"
    )

    assert {:ok, _env} =
             Program.elaborate("""
             mod Conflict.Consumer
               use Conflict.Left
               use Conflict.Right
               fn a(x: Int) -> Int = Left.size(x)
               fn b(x: Int) -> Bool = Right.size(x)
             """)

    assert {:error, {:source_context, {:ambiguous_method, :size, [:Left, :Right]}, context} = error} =
             Program.elaborate("""
             mod Conflict.ConsumerBad
               use Conflict.Left
               use Conflict.Right
               fn bad(x: Int) -> Int = size(x)
             """)

    assert Program.semantic_error(error) == {:ambiguous_method, :size, [:Left, :Right]}
    assert context.expectation_origin == :interface_call

    assert Enum.map(context.method_declarations, fn declaration ->
             {declaration.interface, declaration.span.path, declaration.span.start_line}
           end) == [
             {:Left, Path.join(dir, "left.cure"), 3},
             {:Right, Path.join(dir, "right.cure"), 3}
           ]
  end

  defp diagnostic(source, file) do
    assert {:error, error} = Program.elaborate(source, file: file)
    {diagnostic, registry} = Errors.to_diagnostic(error, file, source)
    {diagnostic, registry, error}
  end
end
