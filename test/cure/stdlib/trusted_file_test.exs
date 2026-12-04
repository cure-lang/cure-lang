defmodule Cure.Stdlib.TrustedFileTest do
  @moduledoc """
  Phase 1 gate for `Trusted.File`: the read path.

  The claim this module makes is a *totality* claim, and it is the whole reason
  the trusted layer exists. The idiom it replaces —

      fn read_file(path: String) -> String =
        let chars = binary_to_chars(elem(2, raw_read_file(characters(path))))

  — cannot fail in its type, so it fails at runtime: a missing file raises
  `badarg` from `:erlang.element/2`. `Trusted.File.read/1` answers
  `Error(NotFound())` instead, and the type says so.

  These tests exercise that claim at the BEAM boundary, speaking the erased
  language a compiled Cure caller speaks: `String` is nominal and erases to
  `{:String, charlist}`, `Result` erases to `{:ok, v}` / `{:error, reason}`,
  and a `FileError` constructor erases to its **CamelCase** tag atom
  (`:NotFound`, `{:IoError, reason}`) — Cure constructors are capitalised, so
  their erased tags are too.
  """
  use ExUnit.Case, async: true

  # `String` is nominal -- `rec String { characters: List(Char) }` -- and erases
  # to the tagged pair. A BEAM caller of a compiled Cure function speaks the
  # erased language, so every path argument is built this way.
  defp cure_string(text), do: {:String, String.to_charlist(text)}

  # Read a Cure `String` back out of its erased form, for assertions that compare
  # against plain Elixir binaries.
  defp cure_text({:String, chars}), do: List.to_string(chars)

  defp file_module do
    module = :"Cure.Trusted.File"
    {:module, ^module} = :code.ensure_loaded(module)
    module
  end

  defp error_module do
    module = :"Cure.Trusted.Error"
    {:module, ^module} = :code.ensure_loaded(module)
    module
  end

  defp tmp_path(basename) do
    dir =
      Path.join(
        System.tmp_dir!(),
        "cure_trusted_file_#{System.unique_integer([:positive, :monotonic])}"
      )

    File.mkdir_p!(dir)
    on_exit(fn -> File.rm_rf!(dir) end)
    Path.join(dir, basename)
  end

  describe "read/1 -- the happy path" do
    test "reads UTF-8 text into a Cure String" do
      path = tmp_path("hello.txt")
      File.write!(path, "hello world")

      assert file_module().read(cure_string(path)) == {:ok, cure_string("hello world")}
    end

    test "reads an empty file as the empty String" do
      path = tmp_path("empty.txt")
      File.write!(path, "")

      assert file_module().read(cure_string(path)) == {:ok, cure_string("")}
    end

    test "preserves multi-byte code points" do
      path = tmp_path("unicode.txt")
      File.write!(path, "héllo ☃")

      assert {:ok, {:String, chars}} = file_module().read(cure_string(path))
      assert List.to_string(chars) == "héllo ☃"
    end

    test "preserves an embedded newline" do
      path = tmp_path("lines.txt")
      File.write!(path, "a\nb\n")

      assert {:ok, {:String, chars}} = file_module().read(cure_string(path))
      assert List.to_string(chars) == "a\nb\n"
    end
  end

  describe "read/1 -- the totality claim" do
    test "a missing file answers Error(NotFound()), it does not raise" do
      path = tmp_path("absent.txt")

      assert file_module().read(cure_string(path)) == {:error, :NotFound}
    end

    test "a directory answers Error(IsDirectory()), it does not raise" do
      path = tmp_path("a_file")
      File.write!(path, "x")

      assert file_module().read(cure_string(Path.dirname(path))) == {:error, :IsDirectory}
    end

    test "invalid UTF-8 answers Error(InvalidUtf8()), it does not raise" do
      path = tmp_path("binary.bin")
      # A lone 0xFF byte is never valid UTF-8.
      File.write!(path, <<0xFF, 0xFE>>)

      assert file_module().read(cure_string(path)) == {:error, :InvalidUtf8}
    end

    test "a path with no permission answers Error, it does not raise" do
      # Root can read anything, so this assertion is only meaningful unprivileged.
      if System.get_env("USER") != "root" do
        path = tmp_path("locked.txt")
        File.write!(path, "secret")
        File.chmod!(path, 0o000)

        assert {:error, _reason} = file_module().read(cure_string(path))
      end
    end
  end

  describe "read_binary/1" do
    test "returns the raw bytes for text" do
      path = tmp_path("bytes.txt")
      File.write!(path, "hi")

      assert file_module().read_binary(cure_string(path)) == {:ok, "hi"}
    end

    test "returns the raw bytes for non-UTF-8 data, where read/1 refuses" do
      path = tmp_path("raw.bin")
      bytes = <<0xFF, 0xFE, 0x00>>
      File.write!(path, bytes)

      assert file_module().read_binary(cure_string(path)) == {:ok, bytes}
      assert file_module().read(cure_string(path)) == {:error, :InvalidUtf8}
    end

    test "a missing file answers Error(NotFound())" do
      path = tmp_path("absent.bin")

      assert file_module().read_binary(cure_string(path)) == {:error, :NotFound}
    end
  end

  describe "Trusted.Error.classify/1" do
    test "maps the reasons Trusted.File distinguishes" do
      error = error_module()
      classify = fn reason -> error.classify(reason) end

      assert classify.(:enoent) == :NotFound
      assert classify.(:eacces) == :PermissionDenied
      assert classify.(:eperm) == :PermissionDenied
      assert classify.(:eisdir) == :IsDirectory
      assert classify.(:enotdir) == :NotDirectory
      assert classify.(:eexist) == :AlreadyExists
      assert classify.(:enospc) == :NoSpace
    end

    test "an unknown POSIX reason is carried verbatim, never raised" do
      assert error_module().classify(:emfile) == {:IoError, :emfile}
      assert error_module().classify(:eloop) == {:IoError, :eloop}
    end
  end

  describe "write/2 -- atomic replace" do
    test "creates a file that read/1 then returns unchanged" do
      path = tmp_path("written.txt")

      assert file_module().write(cure_string(path), cure_string("hello")) == {:ok, :unit}
      assert file_module().read(cure_string(path)) == {:ok, cure_string("hello")}
    end

    test "replaces existing contents" do
      path = tmp_path("replace.txt")
      File.write!(path, "old contents")

      assert file_module().write(cure_string(path), cure_string("new")) == {:ok, :unit}
      assert file_module().read(cure_string(path)) == {:ok, cure_string("new")}
    end

    test "leaves no staging file behind" do
      path = tmp_path("clean.txt")

      assert file_module().write(cure_string(path), cure_string("x")) == {:ok, :unit}
      assert File.ls!(Path.dirname(path)) == ["clean.txt"]
    end

    test "a missing parent directory answers Error(NotFound()), it does not raise" do
      path = Path.join([tmp_path("unused"), "nested", "deep.txt"])

      assert file_module().write(cure_string(path), cure_string("x")) == {:error, :NotFound}
    end

    test "preserves an existing legacy staging file" do
      path = tmp_path("existing-staging.txt")
      File.write!(path <> ".cure-tmp", "belongs to someone else")

      assert file_module().write(cure_string(path), cure_string("new")) == {:ok, :unit}
      assert File.read!(path) == "new"
      assert File.read!(path <> ".cure-tmp") == "belongs to someone else"
    end

    test "does not follow a legacy staging symlink or overwrite its victim" do
      path = tmp_path("symlink-staging.txt")
      victim = Path.join(Path.dirname(path), "victim")
      File.write!(victim, "untouched")
      File.ln_s!(victim, path <> ".cure-tmp")

      assert file_module().write(cure_string(path), cure_string("new")) == {:ok, :unit}
      assert File.read!(victim) == "untouched"
      assert File.read_link!(path <> ".cure-tmp") == victim
      assert File.read!(path) == "new"
    end

    test "does not truncate the target through a legacy staging hard link" do
      path = tmp_path("hardlink-staging.txt")
      File.write!(path, "old")
      File.ln!(path, path <> ".cure-tmp")

      assert file_module().write(cure_string(path), cure_string("new")) == {:ok, :unit}
      assert File.read!(path) == "new"
      assert File.read!(path <> ".cure-tmp") == "old"
    end

    test "a rename failure removes only its owned staging file" do
      path = tmp_path("destination-dir")
      File.mkdir!(path)
      unrelated = path <> ".cure-tmp"
      File.write!(unrelated, "untouched")

      assert {:error, _reason} = file_module().write(cure_string(path), cure_string("new"))
      assert File.dir?(path)
      assert File.read!(unrelated) == "untouched"
      assert Enum.sort(File.ls!(Path.dirname(path))) == ["destination-dir", "destination-dir.cure-tmp"]
    end

    test "exclusive collision retries without touching the existing candidate" do
      path = tmp_path("collision.txt")
      staging = path <> ".cure-tmp-owned-elsewhere"
      File.write!(staging, "untouched")

      # `local` is source visibility, not a BEAM export barrier. Exercise a
      # selected collision deterministically without controlling the VM counter.
      assert file_module().try_staging(cure_string(path), cure_string(staging), "new", 2) ==
               {:ok, :unit}

      assert File.read!(staging) == "untouched"
      assert File.read!(path) == "new"
    end

    test "the last exclusive collision leaves a symlink and its victim intact" do
      path = tmp_path("collision-limit.txt")
      victim = Path.join(Path.dirname(path), "victim")
      staging = path <> ".cure-tmp-owned-elsewhere"
      File.write!(victim, "untouched")
      File.ln_s!(victim, staging)

      assert file_module().try_staging(cure_string(path), cure_string(staging), "new", 1) ==
               {:error, :AlreadyExists}

      assert File.read_link!(staging) == victim
      assert File.read!(victim) == "untouched"
      refute File.exists?(path)
    end

    test "concurrent writers publish complete payloads and clean up their own files" do
      path = tmp_path("concurrent.bin")
      payloads = for byte <- 1..16, do: :binary.copy(<<byte>>, 131_072)
      File.write!(path, hd(payloads))
      valid = MapSet.new(payloads)

      reader =
        Task.async(fn ->
          for _ <- 1..500 do
            assert MapSet.member?(valid, File.read!(path))
          end
        end)

      results =
        Task.async_stream(
          payloads,
          fn payload -> file_module().write_binary(cure_string(path), payload) end,
          max_concurrency: 16,
          timeout: 30_000
        )
        |> Enum.to_list()

      assert Enum.all?(results, &(&1 == {:ok, {:ok, :unit}}))
      Task.await(reader, 30_000)
      assert MapSet.member?(valid, File.read!(path))
      assert File.ls!(Path.dirname(path)) == ["concurrent.bin"]
    end
  end

  describe "write_binary/2" do
    test "round-trips bytes that are not valid UTF-8" do
      path = tmp_path("raw.bin")
      bytes = <<0xFF, 0x00, 0xFE>>

      assert file_module().write_binary(cure_string(path), bytes) == {:ok, :unit}
      assert file_module().read_binary(cure_string(path)) == {:ok, bytes}
    end
  end

  describe "remove/1" do
    test "deletes an existing file" do
      path = tmp_path("doomed.txt")
      File.write!(path, "x")

      assert file_module().remove(cure_string(path)) == {:ok, :unit}
      refute File.exists?(path)
    end

    test "a missing file answers Error(NotFound()) rather than succeeding silently" do
      path = tmp_path("never.txt")

      assert file_module().remove(cure_string(path)) == {:error, :NotFound}
    end
  end

  describe "mkdir_p/1" do
    test "creates every missing parent" do
      base = tmp_path("unused")
      nested = Path.join([base, "a", "b", "c"])

      assert file_module().mkdir_p(cure_string(nested)) == {:ok, :unit}
      assert File.dir?(nested)
    end

    test "an existing directory answers Ok(()) so the operation is idempotent" do
      path = tmp_path("unused")

      assert file_module().mkdir_p(cure_string(path)) == {:ok, :unit}
      assert file_module().mkdir_p(cure_string(path)) == {:ok, :unit}
    end

    test "an existing regular file is not a successfully created directory" do
      path = tmp_path("regular-file")
      File.write!(path, "untouched")

      assert file_module().mkdir_p(cure_string(path)) == {:error, :AlreadyExists}
      assert File.read!(path) == "untouched"
    end

    test "accepts a symlink to a directory but rejects a symlink to a file" do
      path = tmp_path("link")
      directory = Path.join(Path.dirname(path), "directory")
      regular = Path.join(Path.dirname(path), "file")
      File.mkdir!(directory)
      File.write!(regular, "x")
      File.ln_s!(directory, path <> "-directory")
      File.ln_s!(regular, path <> "-file")
      File.ln_s!(regular <> "-missing", path <> "-broken")

      assert file_module().mkdir_p(cure_string(path <> "-directory")) == {:ok, :unit}
      assert file_module().mkdir_p(cure_string(path <> "-file")) == {:error, :AlreadyExists}
      assert file_module().mkdir_p(cure_string(path <> "-broken")) == {:error, :AlreadyExists}
    end
  end

  describe "exists?/1 and directory?/1" do
    test "a regular file is a file and not a directory" do
      path = tmp_path("present.txt")
      File.write!(path, "x")

      assert file_module().exists?(cure_string(path)) == true
      assert file_module().directory?(cure_string(path)) == false
    end

    test "a directory is a directory and not a file" do
      path = tmp_path("present_dir")
      File.mkdir_p!(path)

      assert file_module().directory?(cure_string(path)) == true
      assert file_module().exists?(cure_string(path)) == false
    end

    test "a missing path answers false for both, it does not raise" do
      path = tmp_path("absent.txt")

      assert file_module().exists?(cure_string(path)) == false
      assert file_module().directory?(cure_string(path)) == false
    end
  end

  describe "size/1" do
    test "reports the byte length" do
      path = tmp_path("sized.txt")
      File.write!(path, "hello")

      assert file_module().size(cure_string(path)) == {:ok, 5}
    end

    test "an empty file is size zero" do
      path = tmp_path("empty.txt")
      File.write!(path, "")

      assert file_module().size(cure_string(path)) == {:ok, 0}
    end

    test "a missing file answers Error(NotFound())" do
      path = tmp_path("absent.txt")

      assert file_module().size(cure_string(path)) == {:error, :NotFound}
    end
  end

  describe "list/1" do
    test "returns the entries sorted, without . or .." do
      dir = tmp_path("listing")
      File.mkdir_p!(dir)
      File.write!(Path.join(dir, "b.txt"), "x")
      File.write!(Path.join(dir, "a.txt"), "x")
      File.write!(Path.join(dir, "c.txt"), "x")

      assert {:ok, entries} = file_module().list(cure_string(dir))

      # Each entry is a Cure `String`, which erases to `{:String, charlist}`.
      assert Enum.map(entries, &cure_text/1) == ["a.txt", "b.txt", "c.txt"]
      refute Enum.any?(entries, &(cure_text(&1) in [".", ".."]))
    end

    test "an empty directory answers an empty list" do
      dir = tmp_path("empty_dir")
      File.mkdir_p!(dir)

      assert file_module().list(cure_string(dir)) == {:ok, []}
    end

    test "a missing directory answers Error(NotFound())" do
      assert file_module().list(cure_string(tmp_path("absent_dir"))) == {:error, :NotFound}
    end
  end

  describe "append/2" do
    test "creates the file when absent" do
      path = tmp_path("append.txt")

      assert file_module().append(cure_string(path), cure_string("first")) == {:ok, :unit}
      assert file_module().read(cure_string(path)) == {:ok, cure_string("first")}
    end

    test "adds to existing contents without truncating" do
      path = tmp_path("append.txt")
      File.write!(path, "first")

      assert file_module().append(cure_string(path), cure_string("-second")) == {:ok, :unit}
      assert file_module().read(cure_string(path)) == {:ok, cure_string("first-second")}
    end

    test "a missing parent answers Error(NotFound())" do
      path = Path.join([tmp_path("unused"), "nested", "f.txt"])

      assert file_module().append(cure_string(path), cure_string("x")) == {:error, :NotFound}
    end
  end

  describe "Trusted.Error.describe/1" do
    test "renders a stable English description" do
      error = error_module()
      describe = fn reason -> error.describe(reason) end

      assert describe.(:NotFound) == cure_string("no such file or directory")
      assert describe.(:PermissionDenied) == cure_string("permission denied")
      assert describe.(:IsDirectory) == cure_string("is a directory")
      assert describe.(:InvalidUtf8) == cure_string("invalid UTF-8")
    end

    test "an IoError renders the carried atom's name" do
      assert error_module().describe({:IoError, :emfile}) == cure_string("emfile")
    end
  end
end
