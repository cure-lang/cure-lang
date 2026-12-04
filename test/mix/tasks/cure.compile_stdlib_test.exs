defmodule Mix.Tasks.Cure.CompileStdlibTest do
  use ExUnit.Case, async: false

  import ExUnit.CaptureIO

  test "reports standard and trusted module counts separately" do
    standard_count =
      length(Path.wildcard("lib/std/*.cure")) + length(Cure.Stdlib.Packages.regex_sources())

    trusted_count = length(Cure.Stdlib.Packages.trusted_sources())

    output = capture_io(fn -> Mix.Tasks.Cure.CompileStdlib.run([]) end)

    assert output =~
             "Compiling Cure standard and trusted libraries (#{standard_count}+#{trusted_count} modules)"
  end
end
