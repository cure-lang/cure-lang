defmodule Cure.Project.EntryTest do
  use ExUnit.Case, async: false

  defp write_project(tmp, toml, files \\ []) do
    File.write!(Path.join(tmp, "Cure.toml"), toml)

    Enum.each(files, fn {rel, contents} ->
      target = Path.join(tmp, rel)
      File.mkdir_p!(Path.dirname(target))
      File.write!(target, contents)
    end)

    {:ok, project} = Cure.Project.load(tmp)
    project
  end

  describe "[entry] parsing" do
    @tag :tmp_dir
    test "is nil when the table is absent", %{tmp_dir: tmp} do
      project = write_project(tmp, ~s([project]\nname = "demo"\n))
      assert project.entry == nil
      assert Cure.Project.entry_path(project) == {:error, :no_entry}
    end

    @tag :tmp_dir
    test "reads file and module", %{tmp_dir: tmp} do
      project = write_project(tmp, ~s([entry]\nfile = "lib/main.cure"\n))
      assert project.entry == %{file: "lib/main.cure", module: nil}

      project = write_project(tmp, ~s([entry]\nmodule = "Main"  # the app\n))
      assert project.entry == %{file: nil, module: "Main"}
    end

    @tag :tmp_dir
    test "an empty or non-string value declares nothing", %{tmp_dir: tmp} do
      project = write_project(tmp, ~s([entry]\nfile = ""\nmodule = 3\n))
      assert Cure.Project.entry_path(project) == {:error, :no_entry}
    end
  end

  describe "entry_path/1" do
    @tag :tmp_dir
    test "resolves file relative to the project root", %{tmp_dir: tmp} do
      project = write_project(tmp, ~s([entry]\nfile = "lib/main.cure"\n))
      assert Cure.Project.entry_path(project) == {:ok, Path.join(tmp, "lib/main.cure")}
    end

    @tag :tmp_dir
    test "resolves module by declared name under the source paths", %{tmp_dir: tmp} do
      project =
        write_project(tmp, ~s([entry]\nmodule = "EntryDemo.Main"\n), [
          {"lib/other.cure", "mod EntryDemo.Other\n  fn main() -> Int = 1\n"},
          {"lib/launcher.cure", "mod EntryDemo.Main\n  fn main() -> Int = 2\n"}
        ])

      assert {:ok, path} = Cure.Project.entry_path(project)
      assert Path.basename(path) == "launcher.cure"
    end

    @tag :tmp_dir
    test "an unknown module is an error", %{tmp_dir: tmp} do
      project =
        write_project(tmp, ~s([entry]\nmodule = "Nope"\n), [
          {"lib/a.cure", "mod EntryDemo.A\n  fn main() -> Int = 1\n"}
        ])

      assert Cure.Project.entry_path(project) == {:error, {:entry_module_not_found, "Nope"}}
    end

    @tag :tmp_dir
    test "a standard library module is not a project entry", %{tmp_dir: tmp} do
      project =
        write_project(tmp, ~s([entry]\nmodule = "Std.List"\n), [
          {"lib/a.cure", "mod EntryDemo.A\n  fn main() -> Int = 1\n"}
        ])

      assert Cure.Project.entry_path(project) == {:error, {:entry_module_not_found, "Std.List"}}
    end

    @tag :tmp_dir
    test "declaring both file and module is rejected", %{tmp_dir: tmp} do
      project = write_project(tmp, ~s([entry]\nfile = "lib/a.cure"\nmodule = "A"\n))
      assert Cure.Project.entry_path(project) == {:error, :entry_ambiguous}
    end
  end
end
