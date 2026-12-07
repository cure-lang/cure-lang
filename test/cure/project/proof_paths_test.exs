defmodule Cure.Project.ProofPathsTest do
  @moduledoc """
  Tests for the `proofs/` source-root tier: `[project] proof_paths` parsing,
  root discovery, legacy `lib/**/*_proof.cure` discovery during the deprecation
  window, and the `cure migrate --proofs` codemod.

  The invariant under test throughout is that proof modules are ordinary
  importable modules -- they must be discovered, compiled and shipped exactly
  like `lib/` sources, from whichever root they live in.
  """

  use ExUnit.Case, async: true

  alias Cure.Project

  setup do
    tmp =
      Path.join(
        System.tmp_dir!(),
        "cure_proof_paths_#{System.unique_integer([:positive])}"
      )

    File.mkdir_p!(tmp)
    on_exit(fn -> File.rm_rf!(tmp) end)
    %{root: tmp}
  end

  defp write_manifest(root, extra \\ "") do
    File.write!(Path.join(root, "Cure.toml"), """
    [project]
    name = "demo_app"
    version = "0.1.0"
    #{extra}
    """)
  end

  defp write_cure(root, rel, body \\ "mod Demo.M\n  fn f() -> Int = 1\n") do
    path = Path.join(root, rel)
    File.mkdir_p!(Path.dirname(path))
    File.write!(path, body)
    path
  end

  defp load!(root) do
    {:ok, project} = Project.load(root)
    project
  end

  describe "proof_paths parsing" do
    test "defaults to [\"proofs\"] when the key is absent", %{root: root} do
      write_manifest(root)
      assert {:ok, project} = Project.load(root)
      assert project.proof_paths == ["proofs"]
    end

    test "reads an explicit proof_paths array", %{root: root} do
      write_manifest(root, ~s(proof_paths = ["proofs", "certified"]))
      assert {:ok, project} = Project.load(root)
      assert project.proof_paths == ["proofs", "certified"]
    end

    test "keeps source_paths and proof_paths independent", %{root: root} do
      write_manifest(root, ~s(source_paths = ["src"]\nproof_paths = ["theorems"]))
      assert {:ok, project} = Project.load(root)
      assert project.source_paths == ["src"]
      assert project.proof_paths == ["theorems"]
    end
  end

  describe "root discovery" do
    test "proof_roots/1 returns only existing directories", %{root: root} do
      write_manifest(root)
      File.mkdir_p!(Path.join(root, "lib"))

      # `proofs/` does not exist yet -> filtered out.
      assert Project.proof_roots(load!(root)) == []

      File.mkdir_p!(Path.join(root, "proofs"))
      assert Project.proof_roots(load!(root)) == [Path.join(root, "proofs")]
    end

    test "compile_roots/1 lists source roots before proof roots", %{root: root} do
      write_manifest(root)
      File.mkdir_p!(Path.join(root, "lib"))
      File.mkdir_p!(Path.join(root, "proofs"))

      assert Project.compile_roots(load!(root)) == [
               Path.join(root, "lib"),
               Path.join(root, "proofs")
             ]
    end

    test "source_files/1 finds files in both roots", %{root: root} do
      write_manifest(root)
      lib_file = write_cure(root, "lib/a.cure")
      proof_file = write_cure(root, "proofs/b.cure")

      files = Project.source_files(load!(root))
      assert lib_file in files
      assert proof_file in files
    end

    test "source_files/1 honours a non-lib source_paths (the pre-existing bug)", %{root: root} do
      write_manifest(root, ~s(source_paths = ["src"]))
      src_file = write_cure(root, "src/a.cure")

      assert Project.source_files(load!(root)) == [src_file]
    end
  end

  describe "legacy proof discovery" do
    test "legacy_proof_files/1 finds lib/**/*_proof.cure", %{root: root} do
      write_manifest(root)
      legacy = write_cure(root, "lib/std/thing_proof.cure")

      assert Project.legacy_proof_files(load!(root)) == [legacy]
    end

    test "legacy glob does not sweep up foundation modules like lib/std/proof.cure",
         %{root: root} do
      write_manifest(root)
      write_cure(root, "lib/std/proof.cure")
      write_cure(root, "lib/std/proof_math.cure")

      assert Project.legacy_proof_files(load!(root)) == []
    end

    test "source_files/1 includes legacy proof files so nothing is compiled twice",
         %{root: root} do
      write_manifest(root)
      legacy = write_cure(root, "lib/old_proof.cure")

      files = Project.source_files(load!(root))
      assert legacy in files
      assert Enum.count(files, &(&1 == legacy)) == 1
    end

    test "legacy_proof_warning/1 is nil once proofs have moved", %{root: root} do
      write_manifest(root)
      write_cure(root, "proofs/moved_proof.cure")

      assert Project.legacy_proof_warning(load!(root)) == nil
    end

    test "legacy_proof_warning/1 is a single consolidated message", %{root: root} do
      write_manifest(root)
      write_cure(root, "lib/a_proof.cure")
      write_cure(root, "lib/b_proof.cure")
      write_cure(root, "lib/c_proof.cure")

      warning = Project.legacy_proof_warning(load!(root))
      assert is_binary(warning)
      assert warning =~ "3 proof module(s)"
      assert warning =~ "cure migrate --proofs"
      assert warning =~ ~s(proof_paths = ["lib"])
    end
  end

  describe "migrate_proofs/2" do
    test "moves legacy proofs into proofs/ preserving subpaths", %{root: root} do
      write_manifest(root)
      write_cure(root, "lib/std/order_proof.cure")
      project = load!(root)

      assert {:ok, [{from, to}]} = Project.migrate_proofs(project)
      assert Path.relative_to(from, root) == "lib/std/order_proof.cure"
      assert Path.relative_to(to, root) == "proofs/std/order_proof.cure"
      assert File.exists?(to)
      refute File.exists?(from)
    end

    test "dry_run leaves the filesystem untouched", %{root: root} do
      write_manifest(root)
      legacy = write_cure(root, "lib/x_proof.cure")
      project = load!(root)

      assert {:ok, [{^legacy, _to}]} = Project.migrate_proofs(project, dry_run: true)
      assert File.exists?(legacy)
    end

    test "an empty migration is a success, not an error", %{root: root} do
      write_manifest(root)
      File.mkdir_p!(Path.join(root, "lib"))

      assert {:ok, []} = Project.migrate_proofs(load!(root))
    end
  end

  describe "ensure_proof_paths/1" do
    test "inserts proof_paths under [project] when absent", %{root: root} do
      write_manifest(root)
      manifest = Path.join(root, "Cure.toml")

      assert :ok = Project.ensure_proof_paths(manifest)
      assert {:ok, project} = Project.load(root)
      assert project.proof_paths == ["proofs"]
    end

    test "is idempotent", %{root: root} do
      write_manifest(root)
      manifest = Path.join(root, "Cure.toml")

      assert :ok = Project.ensure_proof_paths(manifest)
      assert :ok = Project.ensure_proof_paths(manifest)

      # Count the KEY, not the substring: the fixture's project name
      # ("proof_paths_demo") contains "proof_paths" too, so a naive
      # String.split would report a false duplicate.
      body = File.read!(manifest)
      key_lines = Regex.scan(~r/^\s*proof_paths\s*=/m, body)
      assert length(key_lines) == 1
    end

    test "does not overwrite a deliberate override", %{root: root} do
      write_manifest(root, ~s(proof_paths = ["lib"]))
      manifest = Path.join(root, "Cure.toml")

      assert :ok = Project.ensure_proof_paths(manifest)
      assert {:ok, project} = Project.load(root)
      assert project.proof_paths == ["lib"]
    end
  end
end
