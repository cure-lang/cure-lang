defmodule Cure.Compiler.CanonicalModulePipelineStdlibTest do
  # Cold-checking the entire stdlib + regex universe uses DAG wave parallelism
  # (`Task.async_stream`) and takes ~6 minutes unloaded on 3-core macOS CI
  # runners. Running `async: false` avoids competing with other async test
  # suites for CPU and memory, preventing spurious timeouts.
  use ExUnit.Case, async: false

  alias Cure.Compiler.ModulePipeline

  @moduletag :canonical_module_pipeline

  # Checking every stdlib module from cold is minutes of real work, not a hang.
  # Forward filename order is already exercised by `mix cure.compile_stdlib`;
  # checking reversed order once verifies order-independence, nominal `String`,
  # regex compilation, and prelude body-elaboration isolation together.
  @tag timeout: :timer.minutes(15)
  test "the real stdlib universe compiles in reversed filename order with nominal String and isolated prelude scope" do
    paths =
      (Path.wildcard("lib/std/**/*.cure") ++ Path.wildcard("lib/std_deps/regex/*.cure"))
      |> Enum.sort()
      |> Enum.reverse()

    assert {:ok, checked} =
             ModulePipeline.check(paths, module_pipeline: :canonical, package: "stdlib", kind: :stdlib)

    refute ModulePipeline.body_elaboration_edge?(checked, "Std.Bool", "Std.Binary")
    assert ModulePipeline.provider_body_elaboration_count(checked, "Std.Binary", :during_prelude_bootstrap) == 0
    assert ModulePipeline.type_representation(checked, "Std.String", "String") == :nominal
    assert ModulePipeline.checked?(checked, "Std.Regex.Syntax.Model")
    assert ModulePipeline.diagnostics(checked) == []
  end
end
