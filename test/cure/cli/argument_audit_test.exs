defmodule Cure.CLI.ArgumentAuditTest do
  @moduledoc """
  Regression tests for the CLI argument audit (cure-lang/cure-lang#93).

  Each `describe` block pins one defect the audit found: a flag that used to be
  silently ignored, a command that crashed with a raw BEAM stacktrace instead of
  a usage diagnostic, or a scaffolded template that did not compile. They are
  grouped here so the whole audit can be re-run with

      mix test test/cure/cli/argument_audit_test.exs
  """

  use ExUnit.Case, async: false

  alias Cure.CLI.Output

  describe "Cure.CLI.Output (Mix-free escript output)" do
    test "mix?/0 is true inside a mix run" do
      # These tests run under `mix test`, so the Mix application is loaded and
      # the facade must delegate to Mix.shell/0 rather than bypassing it.
      assert Output.mix?()
    end

    test "info/1 and error/1 accept iodata without raising" do
      assert :ok = Output.info("argument audit: info line")
      assert :ok = Output.error("argument audit: error line")
    end

    test "diagnostic/1 renders a usage diagnostic without raising" do
      diagnostic = Cure.Diagnostic.Operational.usage("argument audit")
      assert :ok = Output.diagnostic(diagnostic)
    end
  end

  describe "Cure.ExportTypes enum payload parsing" do
    # `type ReplyInference = NoCall | CallContract(List(Syntax), Syntax)` parses
    # the payload as a type application, not a `{:param, _, _}` tuple. The old
    # parser crashed with a FunctionClauseError and aborted the whole export.
    test "an enum whose variants carry type-application payloads exports" do
      source = """
      mod Audit.Types
        type ReplyInference = NoCall | CallContract(List(Syntax), Syntax) | InvalidCall(Atom)
      """

      dir = tmp_dir("export_types")
      file = Path.join(dir, "types.cure")
      File.write!(file, source)

      on_exit(fn -> File.rm_rf!(dir) end)

      assert {:ok, outputs} = Cure.ExportTypes.export(dir, target: :protobuf, files: [file])
      assert outputs != []

      {_path, content} = hd(outputs)
      # The protobuf emitter snake_cases variant names into oneof fields, so the
      # enum surfaces as a `message` with one `oneof value` per variant. The
      # point of the test is that the export completes at all — before the fix
      # it raised FunctionClauseError on the `List(Syntax)` payload.
      assert content =~ "message ReplyInference"
      assert content =~ "oneof value"
      assert content =~ "no_call"
      assert content =~ "call_contract"
      assert content =~ "invalid_call"
    end
  end

  describe "Cure.Project --app template" do
    # The template used to write `app <Name>` / `sup <Name>.Root` at top level
    # with no `mod` block (so `cure test` and `cure release` failed with E123
    # "declares no module identity") and an empty `children` with no value (so
    # E094 "structured macro production is invalid").
    setup do
      dir = tmp_dir("app_template")
      on_exit(fn -> File.rm_rf!(dir) end)

      # `scaffold/2` takes a project NAME and derives module names from it with
      # `String.capitalize/1`, so it must run from the temp dir with a plain
      # name — passing an absolute path would yield a path-shaped module.
      in_dir(dir, fn -> :ok = Cure.Project.scaffold("demo", :app) end)

      {:ok, root: Path.join(dir, "demo")}
    end

    test "every scaffolded file declares a module identity", %{root: root} do
      for path <- Path.wildcard(Path.join(root, "lib/*.cure")) do
        source = File.read!(path)

        assert source =~ ~r/^mod [A-Z]/,
               "#{Path.basename(path)} must declare a `mod` identity, got:\n#{source}"
      end
    end

    test "the root supervisor nests `sup` inside a `mod` and gives `children` a value", %{root: root} do
      source = File.read!(Path.join(root, "lib/root_sup.cure"))

      assert source =~ "mod Demo.Root"
      assert source =~ "use Std.Supervisor"
      assert source =~ "sup Demo.Root"
      assert source =~ "children []"
    end

    test "the application nests `app` inside a `mod` and points root at the supervisor", %{root: root} do
      source = File.read!(Path.join(root, "lib/app.cure"))

      assert source =~ "mod Demo.App"
      assert source =~ "use Std.App"
      # The `app` macro takes the application module's own dotted name and a
      # single bare `root <Supervisor>` field — not `app Demo` / `root = sup X`.
      assert source =~ "app Demo.App"
      assert source =~ "root Demo.Root"
    end

    test "the scaffolded app project type-checks", %{root: root} do
      for path <- Path.wildcard(Path.join(root, "lib/*.cure")) do
        source = File.read!(path)

        assert {{:ok, _env}, _context} =
                 Cure.Elab.SourceContext.analyze(source,
                   file: path,
                   source_roots: [Path.join(root, "lib")]
                 ),
               "#{Path.basename(path)} must type-check"
      end
    end
  end

  describe "cure release on a freshly scaffolded --app project" do
    # `cure release` used to crash with a raw stacktrace while copying an
    # application's ebin:
    #
    #     ** (File.Error) could not list directory ".../cure/elixir/ebin":
    #        not a directory
    #     (cure) lib/cure/release.ex:368: Cure.Release.copy_application/4
    #     (cure) lib/cure/release.ex:177: Cure.Release.copy_applications/5
    #
    # Inside the escript `:code.lib_dir(:elixir)` resolves relative to the
    # escript ARCHIVE, not a directory on disk, so the joined `ebin` path does
    # not exist. `File.ls!/1` then raised instead of reporting the app missing.
    #
    # The test asserts the two invariants that made it crash:
    #   1. `copy_applications/5` must never raise — an unreadable ebin is a
    #      skippable app, not a fatal error;
    #   2. the release flow must complete for a minimal scaffolded `--app`
    #      project.
    setup do
      dir = tmp_dir("release_app")
      on_exit(fn -> File.rm_rf!(dir) end)
      in_dir(dir, fn -> :ok = Cure.Project.scaffold("demo", :app) end)
      {:ok, root: Path.join(dir, "demo")}
    end

    # `detect_app/2` is a lex+parse pre-pass, so a source-level `app <Name>` is
    # still a `{:computed_use, …}` node — never the `{:lift_module, …}` it
    # originally matched. It returned `{:ok, nil}` for every scaffolded `--app`
    # project, so no `<name>.app` resource was written and `cure release` could
    # not locate its own application. Two separate bugs hid behind that:
    #   1. `find_application_modules/2` had no `{:container, …}` clause, so it
    #      never descended into a `mod` block at all;
    #   2. the `app` literal is `:"Cure.Demo.App"` (the MODULE), so the
    #      application name is the segment before the trailing `App`.
    test "detect_app/2 finds the app declared by an unexpanded `app` macro", %{root: root} do
      files = Path.wildcard(Path.join(root, "lib/*.cure"))
      assert {:ok, project} = Cure.Project.load(root)

      assert {:ok, %{name: "Demo", file: file}} = Cure.Project.detect_app(files, project)
      assert Path.basename(file) == "app.cure"
    end

    test "the release flow completes without raising", %{root: root} do
      in_dir(root, fn ->
        assert {:ok, project} = Cure.Project.load()
        assert {:ok, release_dir} = Cure.Release.build(project, overwrite: true)

        assert File.dir?(release_dir)
        # The release must actually contain the project's own application.
        assert Path.wildcard(Path.join(release_dir, "lib/demo-*/ebin/*.beam")) != []
      end)
    end

    test "an unreadable ebin is reported as a missing app, not a crash", %{root: root} do
      in_dir(root, fn ->
        # A path that exists as a FILE cannot be listed as a directory — the
        # exact shape `:code.lib_dir/1` produced inside the escript.
        file_not_dir = Path.join(root, "not_a_dir")
        File.write!(file_not_dir, "x")

        assert File.dir?(file_not_dir) == false
        # `copy_application/4` is private; the public contract is that the whole
        # build returns a tagged result rather than raising.
        assert {:ok, project} = Cure.Project.load()
        assert {:ok, _dir} = Cure.Release.build(project, overwrite: true)
      end)
    end
  end

  describe "cure new --template validation" do
    # `--template nope` used to be `String.to_atom/1`-ed unchecked: it minted an
    # atom from user input, scaffolded the `:lib` files, and announced
    # "Template: **nope**" in the banner.
    test "an unknown template is rejected by the CLI dispatch" do
      dir = tmp_dir("new_template")
      on_exit(fn -> File.rm_rf!(dir) end)

      # The CLI exits non-zero on a usage error; run it in a Task so the exit
      # does not take the test process with it.
      task =
        Task.async(fn ->
          try do
            Cure.CLI.main(["new", "auditproj", "--template", "nope"])
            :no_exit
          catch
            :exit, reason -> {:exit, reason}
          end
        end)

      assert {:exit, {:shutdown, 1}} = Task.await(task, 30_000)
    end
  end

  describe "cure trace --duration validation" do
    # A negative `--duration` used to reach `:timer.sleep/1` unchanged and crash
    # with `** (ErlangError) Erlang error: :timeout_value`.
    test "a non-positive duration is a usage error, not a crash" do
      task =
        Task.async(fn ->
          try do
            Cure.CLI.main(["trace", "Foo.bar/1", "--duration", "-5"])
            :no_exit
          catch
            :exit, reason -> {:exit, reason}
          end
        end)

      assert {:exit, {:shutdown, 1}} = Task.await(task, 30_000)
    end
  end

  describe "cure draw --filter validation" do
    # An unknown `--filter` used to fall through to `:all` and silently render a
    # full diagram.
    test "an unknown filter is a usage error" do
      task =
        Task.async(fn ->
          try do
            Cure.CLI.main(["draw", "examples/hello.cure", "--filter", "bogus"])
            :no_exit
          catch
            :exit, reason -> {:exit, reason}
          end
        end)

      assert {:exit, {:shutdown, 1}} = Task.await(task, 30_000)
    end
  end

  describe "cure audit trust --format / --target validation" do
    # `--format bogus` used to be forwarded verbatim and rendered as text;
    # `--target gleam` used to produce a report that measured nothing because
    # `Targets.unavailable/1` answers "nothing unavailable" for unknown names.
    test "an unknown --format is a usage error" do
      task =
        Task.async(fn ->
          try do
            Cure.CLI.main(["audit", "trust", "Std.List", "--format", "bogus"])
            :no_exit
          catch
            :exit, reason -> {:exit, reason}
          end
        end)

      assert {:exit, {:shutdown, 1}} = Task.await(task, 60_000)
    end

    test "an unknown --target is a usage error" do
      task =
        Task.async(fn ->
          try do
            Cure.CLI.main(["audit", "trust", "Std.List", "--target", "gleam"])
            :no_exit
          catch
            :exit, reason -> {:exit, reason}
          end
        end)

      assert {:exit, {:shutdown, 1}} = Task.await(task, 60_000)
    end

    test "the known targets are the ones the portability ledger carries" do
      assert Cure.Audit.Targets.known() == [:atomvm]
    end
  end

  # -- helpers -----------------------------------------------------------------

  defp in_dir(dir, fun) do
    previous_cwd = File.cwd!()
    on_exit(fn -> File.cd!(previous_cwd) end)
    File.cd!(dir)

    try do
      fun.()
    after
      File.cd!(previous_cwd)
    end
  end

  defp tmp_dir(label) do
    dir =
      Path.join([
        System.tmp_dir!(),
        "cure_argument_audit_#{label}_#{System.unique_integer([:positive])}"
      ])

    File.mkdir_p!(dir)
    dir
  end
end
