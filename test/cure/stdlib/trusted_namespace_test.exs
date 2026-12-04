defmodule Cure.Stdlib.TrustedNamespaceTest do
  @moduledoc """
  Phase 0 gate for the trusted (unproved) second-level standard library.

  `Trusted.*` modules live in `lib/trusted/*.cure` and are deliberately NOT
  kernel-checked the way `Std.*` is. What must still hold mechanically is that
  the namespace is wired end to end:

    * `lib/trusted/` is on the `use` resolution path (`Paths.all_source_dirs/0`);
    * `Trusted.*` resolves to a source file exactly like `Std.*` does;
    * the trusted sources are swept into the same `kind: :stdlib` artifact set,
      so `Cure.Trusted.*.beam` rides along with every release;
    * `Cure.Trusted.*.beam` is *claimed* by the stdlib manifest, not reported
      as an unclaimed orphan;
    * `:trusted` is a real preload group.

  These assertions are about plumbing, not about semantics. The trust contract
  itself (totality, declared boundaries, no proof claims, reviewable axiom set)
  is Phase 3's subject.
  """
  use ExUnit.Case, async: false

  alias Cure.Stdlib.{Packages, Paths, Preload}

  @trusted_dir Path.expand("../../../lib/trusted", __DIR__)

  describe "source layout" do
    test "lib/trusted exists and holds Cure sources" do
      assert File.dir?(@trusted_dir)
      assert Path.wildcard(Path.join(@trusted_dir, "*.cure")) != []
    end

    test "trusted_source_dir/0 points at the checkout directory" do
      assert Path.expand(Packages.trusted_source_dir()) == @trusted_dir
    end

    test "trusted_sources/0 is non-empty, sorted, and absolute" do
      sources = Packages.trusted_sources()

      assert sources != []
      assert sources == Enum.sort(sources)
      assert Enum.all?(sources, &(Path.type(&1) == :absolute))
      assert Enum.all?(sources, &String.ends_with?(&1, ".cure"))
    end
  end

  describe "use resolution" do
    test "all_source_dirs/0 includes the trusted checkout directory" do
      assert @trusted_dir in Enum.map(Paths.all_source_dirs(), &Path.expand/1)
    end

    test "trusted_source_dirs/0 resolves the checkout directory" do
      assert @trusted_dir in Enum.map(Paths.trusted_source_dirs(), &Path.expand/1)
    end

    test "a Trusted.* module resolves to its source file" do
      assert {:ok, path} = Cure.Compiler.SourceResolver.module_path("Trusted.Probe")
      assert Path.expand(path) == Path.join(@trusted_dir, "probe.cure")
    end

    test "an unknown Trusted.* module does not resolve" do
      assert Cure.Compiler.SourceResolver.module_path("Trusted.NoSuchModule") == :not_found
    end

    test "a trusted-only module does not resolve through the Std namespace" do
      assert Cure.Compiler.SourceResolver.module_path("Std.Probe") == :not_found
      assert Cure.Compiler.SourceResolver.module_path("Std.File") == :not_found
    end

    test "a Trusted.* module whose stem matches a Std.* module resolves to the TRUSTED file" do
      # `Trusted.Time` and `Std.Time` share the stem `time`. Before the namespace
      # split, `all_source_dirs/0` was searched for both, and `lib/std` comes
      # first -- so `use Trusted.Time` silently resolved to the STANDARD LIBRARY
      # module. That is a namespace escape: the caller asked for the trusted
      # layer and got a different module with different types.
      assert {:ok, trusted_path} = Cure.Compiler.SourceResolver.module_path("Trusted.Time")
      assert Path.expand(trusted_path) == Path.join(@trusted_dir, "time.cure")

      assert {:ok, std_path} = Cure.Compiler.SourceResolver.module_path("Std.Time")
      assert Path.expand(std_path) == Path.expand(Path.join([File.cwd!(), "lib", "std", "time.cure"]))

      refute Path.expand(trusted_path) == Path.expand(std_path)
    end

    test "every Trusted.* module resolves inside lib/trusted" do
      for module <- ["Trusted.Env", "Trusted.Error", "Trusted.File", "Trusted.Probe", "Trusted.Random", "Trusted.Time"] do
        assert {:ok, path} = Cure.Compiler.SourceResolver.module_path(module)

        assert String.starts_with?(Path.expand(path), @trusted_dir <> "/"),
               "#{module} resolved outside lib/trusted: #{path}"
      end
    end

    test "Std.* resolution is unaffected by the trusted layer" do
      assert {:ok, path} = Cure.Compiler.SourceResolver.module_path("Std.String")
      assert Path.basename(path) == "string.cure"
    end
  end

  describe "preload groups" do
    test ":trusted is a known group" do
      assert :trusted in Preload.known_groups()
    end

    test "the trusted module is tagged :trusted, not :core" do
      assert Map.get(Preload.module_groups(), :"Cure.Trusted.Probe") == :trusted
    end

    test "stdlib_modules(:trusted) selects only trusted modules" do
      modules = Preload.stdlib_modules(:trusted)

      assert :"Cure.Trusted.Probe" in modules
      assert Enum.all?(modules, &String.starts_with?(Atom.to_string(&1), "Cure.Trusted."))
    end

    test ":all includes the trusted layer" do
      assert :"Cure.Trusted.Probe" in Preload.stdlib_modules(:all)
    end

    test "selecting a Std group does not drag in the trusted layer" do
      refute :"Cure.Trusted.Probe" in Preload.stdlib_modules(:core)
      refute :"Cure.Trusted.Probe" in Preload.stdlib_modules(:text)
    end
  end

  describe "artifact set" do
    test "the stdlib generation claims the trusted beam" do
      root = Application.fetch_env!(:cure, :stdlib_beam_dir)

      assert {:ok, set} =
               Cure.Compiler.Artifacts.open_verified_set(root, verification: :full)

      assert Map.has_key?(set.modules, "Trusted.Probe")

      # The beam is claimed by the manifest, so the orphan check (which now
      # discovers `Cure.Trusted.*.beam` as well as `Cure.Std.*.beam`) passes.
      assert set.modules["Trusted.Probe"].artifacts
             |> Enum.map(& &1.path)
             |> Enum.any?(&(&1 == "Cure.Trusted.Probe.beam"))
    end

    test "the trusted module is loadable and callable" do
      module = :"Cure.Trusted.Probe"
      assert {:module, ^module} = :code.ensure_loaded(module)
      assert module.namespace() == {:String, ~c"Trusted"}
      assert module.is_trusted() == true
    end
  end
end
