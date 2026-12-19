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

  test "locates and audits nested project modules under lib/ without --path", %{root: root} do
    project_dir = Path.join(root, "nested_project")
    provider_path = Path.join([project_dir, "lib", "demo", "model.cure"])
    consumer_path = Path.join([project_dir, "lib", "demo", "sub", "worker.cure"])
    File.mkdir_p!(Path.dirname(provider_path))
    File.mkdir_p!(Path.dirname(consumer_path))

    File.write!(Path.join(project_dir, "Cure.toml"), """
    [project]
    name = "demo"
    version = "0.1.0"
    """)

    File.write!(provider_path, """
    mod Demo.Model
      fn base() -> Int = 42
    """)

    File.write!(consumer_path, """
    mod Demo.Sub.Worker
      use Demo.Model
      fn answer() -> Int = base()
    """)

    previous_project_dir = Application.fetch_env(:cure, :project_source_dir)
    Application.delete_env(:cure, :project_source_dir)

    try do
      File.cd!(project_dir, fn ->
        assert Source.locate("Demo.Sub.Worker") == {:ok, Path.expand("lib/demo/sub/worker.cure")}
        assert Source.locate("Demo.Model") == {:ok, Path.expand("lib/demo/model.cure")}
        assert {:ok, report} = Cure.Audit.CLI.run("Demo.Sub.Worker", strict: true)
        assert report =~ "UNAUDITED (0)"
      end)
    after
      case previous_project_dir do
        {:ok, value} -> Application.put_env(:cure, :project_source_dir, value)
        :error -> Application.delete_env(:cure, :project_source_dir)
      end
    end
  end

  test "locates nested modules with --path and ignores duplicate copies under _build/", %{root: root} do
    project_dir = Path.join(root, "path_project")
    nested = Path.join([project_dir, "deep", "sub", "worker.cure"])
    File.mkdir_p!(Path.dirname(nested))
    File.write!(nested, "mod Nested.Worker\n  fn id(x: Int) -> Int = x\n")

    assert Source.locate_in([project_dir], "Nested.Worker") == {:ok, nested}

    build_dup = Path.join([project_dir, "_build", "deps", "foo", "worker.cure"])
    File.mkdir_p!(Path.dirname(build_dup))
    File.write!(build_dup, "mod Nested.Worker\n  fn id(x: Int) -> Int = x\n")

    assert Source.locate_in([project_dir], "Nested.Worker") == {:ok, nested}

    File.cd!(project_dir, fn ->
      assert Source.locate_in([project_dir], "Nested.Worker") == {:ok, nested}
    end)
  end

  test "trusted check_dir traverses nested subdirectories", %{root: root} do
    trusted_root = Path.join([root, "nested_trusted", "lib", "trusted"])
    nested_path = Path.join([trusted_root, "sys", "probe.cure"])
    File.mkdir_p!(Path.dirname(nested_path))

    File.write!(nested_path, """
    mod Trusted.Sys.Probe
      ## Trust: `:erlang.length/1` counts elements of a proper list.
      @extern(:erlang, :length, 1)
      fn count(xs: List(Int)) -> Int
    """)

    result = Cure.Audit.Trusted.check_dir(trusted_root)
    assert result.violations == []
    assert result.modules == ["Trusted.Sys.Probe"]
  end

  test "BundleStdlib.bundle preserves nested subdirectories", %{root: root} do
    src = Path.join(root, "bundle_src")
    dst = Path.join(root, "bundle_dst")
    nested = Path.join([src, "sub", "mod.cure"])
    File.mkdir_p!(Path.dirname(nested))
    File.write!(nested, "mod Std.Sub.Mod\n  fn one() -> Int = 1\n")

    assert {:ok, %{copied: 1, skipped: 0}} = Mix.Tasks.Cure.BundleStdlib.bundle(src, dst)
    assert File.regular?(Path.join([dst, "sub", "mod.cure"]))
  end
end
