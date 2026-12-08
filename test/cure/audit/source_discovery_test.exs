defmodule Cure.Audit.SourceDiscoveryTest do
  use ExUnit.Case, async: false

  alias Cure.Audit.Source

  setup do
    root = Path.join(System.tmp_dir!(), "cure_audit_install_#{System.unique_integer([:positive])}")
    std = Path.join([root, "priv", "std"])
    trusted = Path.join([root, "priv", "trusted"])
    File.mkdir_p!(std)
    File.mkdir_p!(trusted)

    previous = Map.new([:stdlib_source_dir, :trusted_source_dir], &{&1, Application.fetch_env(:cure, &1)})
    previous_lib = System.get_env("CURE_LIB")
    Application.put_env(:cure, :stdlib_source_dir, std)
    Application.delete_env(:cure, :trusted_source_dir)
    System.delete_env("CURE_LIB")

    on_exit(fn ->
      Enum.each(previous, fn
        {key, {:ok, value}} -> Application.put_env(:cure, key, value)
        {key, :error} -> Application.delete_env(:cure, key)
      end)

      if previous_lib, do: System.put_env("CURE_LIB", previous_lib), else: System.delete_env("CURE_LIB")
      File.rm_rf!(root)
    end)

    {:ok, root: root, std: std, trusted: trusted}
  end

  test "configured bundled sources win over the build checkout", %{std: std, trusted: trusted} do
    standard_path = Path.join(std, "unusual_name.cure")
    trusted_path = Path.join(trusted, "another_name.cure")
    File.write!(standard_path, "mod Std.List\n  fn value() -> Int = 1\n")
    File.write!(trusted_path, "mod Trusted.File\n  fn value() -> Int = 1\n")

    assert Source.locate("Std.List") == {:ok, standard_path}
    assert Source.locate("Trusted.File") == {:ok, trusted_path}
    assert Source.trusted_dir() == trusted
  end

  test "audit dependency expansion ignores stale checkout spans", %{std: std, trusted: trusted} do
    standard_path = Path.join(std, "string.cure")
    trusted_path = Path.join(trusted, "env.cure")
    File.write!(standard_path, "mod Std.String\n  fn value() -> Int = 1\n")
    File.write!(trusted_path, "mod Trusted.Env\n  fn value() -> Int = 1\n")

    stale = %{
      "Std.String" => Path.expand("lib/std/string.cure"),
      "Trusted.Env" => Path.expand("lib/trusted/env.cure")
    }

    assert Cure.Audit.TrustClosure.source_path("Std.String", stale) == {:ok, standard_path}
    assert Cure.Audit.TrustClosure.source_path("Trusted.Env", stale) == {:ok, trusted_path}
  end

  test "CURE_LIB selects trusted sources from the same installation", %{root: root, trusted: trusted} do
    Application.delete_env(:cure, :stdlib_source_dir)
    System.put_env("CURE_LIB", Path.join([root, "priv", "ebin"]))
    path = Path.join(trusted, "file.cure")
    File.write!(path, "mod Trusted.File\n  fn value() -> Int = 1\n")

    assert Source.locate("Trusted.File") == {:ok, path}
    assert Source.trusted_dir() == trusted
  end

  test "duplicate identities in the selected tree fail closed", %{trusted: trusted} do
    paths = Enum.map(["a.cure", "b.cure"], &Path.join(trusted, &1))
    Enum.each(paths, &File.write!(&1, "mod Trusted.Duplicate\n  fn value() -> Int = 1\n"))

    assert Source.locate("Trusted.Duplicate") ==
             {:error, {:duplicate_module_identity, "Trusted.Duplicate", paths}}
  end

  test "module names inside documentation are not declarations", %{trusted: trusted} do
    File.write!(Path.join(trusted, "example.cure"), """
    mod Trusted.Actual
      ## mod Trusted.Documented
      fn value() -> Int = 1
    """)

    assert Source.locate("Trusted.Documented") == {:error, :not_found}
  end

  test "the default gate checks bundled baselines, not the checkout", %{std: std, trusted: trusted} do
    assert {:ok, _} = Mix.Tasks.Cure.BundleStdlib.bundle("lib/std", std)
    assert {:ok, _} = Mix.Tasks.Cure.BundleStdlib.bundle("lib/trusted", trusted)

    assert {:ok, report} = Cure.Audit.CLI.check_trusted()
    assert report =~ "7 module(s)"
    assert Source.locate("Trusted.Env") == {:ok, Path.join(trusted, "env.cure")}

    baseline = Path.join(trusted, "env.trust")
    File.write!(baseline, "unreviewed installed boundary\n")
    assert {:violations, changed} = Cure.Audit.CLI.check_trusted()
    assert changed =~ "baseline differs"

    File.rm!(baseline)
    assert {:violations, missing} = Cure.Audit.CLI.check_trusted()
    assert missing =~ "baseline is missing"
  end
end
