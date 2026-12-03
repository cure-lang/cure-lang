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
