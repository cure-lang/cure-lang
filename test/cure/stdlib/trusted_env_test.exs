defmodule Cure.Stdlib.TrustedEnvTest do
  @moduledoc """
  `Trusted.Env`: environment variables for the trusted layer.

  The claim under test is the same one `Trusted.File` makes — that a fallible
  operation puts its failure in the type. Unset variables and invalid names
  are deliberately distinct:

    * `get/1` collapses both to `None()` for callers that only need a value;
    * `get_checked/1` keeps them apart for callers that need to tell a missing
      setting from an invalid name.

  Values follow OTP's decoded Unicode text, including native-encoding fallback.
  `os.getenv/1` has already converted the OS bytes, so neither API promises to
  detect invalid UTF-8 in those original bytes. Each call captures one reply.

  `None()` vs `Some("")` is the third distinction, and the one most easily got
  wrong: an empty variable is *set*, and confusing it with an unset one makes a
  deliberately-empty configuration look absent.
  """
  use ExUnit.Case, async: false

  defp cure_string(text), do: {:String, String.to_charlist(text)}

  defp cure_text({:String, chars}), do: List.to_string(chars)

  defp env_module do
    module = :"Cure.Trusted.Env"
    {:module, ^module} = :code.ensure_loaded(module)
    module
  end

  # Under `:cover` (e.g. `mix coveralls`), `:code.which/1` returns
  # `:cover_compiled` instead of the on-disk `.beam` path, so fall back to
  # locating the `.beam` file directly on the code path.
  defp beam_dir(module) do
    path =
      case :code.which(module) do
        beam when is_list(beam) -> beam
        _other -> :code.where_is_file(~c"#{module}.beam")
      end

    true = is_list(path)
    path |> List.to_string() |> Path.dirname()
  end

  # A variable name unique to this test, so a concurrent suite cannot collide.
  defp unique_var(tag) do
    "CURE_TRUSTED_ENV_TEST_#{tag}_#{System.unique_integer([:positive])}"
  end

  describe "get/1" do
    test "a set variable answers Some(value)" do
      name = unique_var("SET")
      System.put_env(name, "hello")
      on_exit(fn -> System.delete_env(name) end)

      assert env_module().get(cure_string(name)) == {:some, cure_string("hello")}
    end

    test "an unset variable answers None()" do
      name = unique_var("UNSET")
      System.delete_env(name)

      assert env_module().get(cure_string(name)) == :none
    end

    test "an empty variable answers Some(\"\"), not None()" do
      name = unique_var("EMPTY")
      System.put_env(name, "")
      on_exit(fn -> System.delete_env(name) end)

      assert env_module().get(cure_string(name)) == {:some, cure_string("")}
    end

    test "a value with an embedded newline is preserved verbatim" do
      name = unique_var("NEWLINE")
      System.put_env(name, "a\nb")
      on_exit(fn -> System.delete_env(name) end)

      assert {:some, {:String, chars}} = env_module().get(cure_string(name))
      assert List.to_string(chars) == "a\nb"
    end
  end

  describe "get_checked/1" do
    test "a set variable answers Ok(Some(value))" do
      name = unique_var("CHECKED")
      System.put_env(name, "value")
      on_exit(fn -> System.delete_env(name) end)

      assert env_module().get_checked(cure_string(name)) == {:ok, {:some, cure_string("value")}}
    end

    test "an unset variable answers Ok(None())" do
      name = unique_var("CHECKED_UNSET")
      System.delete_env(name)

      assert env_module().get_checked(cure_string(name)) == {:ok, :none}
    end
  end

  describe "checked environment boundaries" do
    test "an empty value and Unicode text are preserved" do
      name = unique_var("UNICODE")
      on_exit(fn -> System.delete_env(name) end)

      for value <- ["", "héllo 雪", "value=with=separators"] do
        System.put_env(name, value)
        assert env_module().get_checked(cure_string(name)) == {:ok, {:some, cure_string(value)}}
      end
    end

    test "invalid names return typed failures rather than raising" do
      for name <- ["", "a=b", <<0>>, "before" <> <<0>> <> "after"] do
        assert env_module().get_checked(cure_string(name)) == {:error, {:IoError, :badarg}}
        assert env_module().get(cure_string(name)) == :none
        assert env_module().has?(cure_string(name)) == false
      end
    end

    test "concurrent deletion cannot turn an already checked value into false" do
      name = unique_var("RACE")
      System.put_env(name, "value")
      on_exit(fn -> System.delete_env(name) end)

      writer =
        Task.async(fn ->
          for _ <- 1..20_000 do
            System.put_env(name, "value")
            System.delete_env(name)
          end
        end)

      for _ <- 1..20_000 do
        assert env_module().get_checked(cure_string(name)) in [
                 {:ok, :none},
                 {:ok, {:some, cure_string("value")}}
               ]

        assert env_module().get(cure_string(name)) in [:none, {:some, cure_string("value")}]
      end

      Task.await(writer, 30_000)
    end

    @tag skip: match?({:win32, _}, :os.type())
    test "native non-UTF8 bytes follow OTP conversion in a child VM" do
      name = unique_var("NATIVE_BYTES")
      module = env_module()
      stdlib_path = beam_dir(module)
      runtime_path = beam_dir(:cure_std_trusted_env)

      code = """
      name = #{inspect(String.to_charlist(name))}
      chars = :os.getenv(name)
      true = is_list(chars)
      {:ok, {:some, {:String, ^chars}}} =
        :"Cure.Trusted.Env".get_checked({:String, name})
      {:some, {:String, ^chars}} = :"Cure.Trusted.Env".get({:String, name})
      IO.puts("otp-native-text")
      """

      # System.cmd's :env option insists on UTF-8. POSIX env accepts the raw
      # binary argv value and passes those native bytes to the child instead.
      {output, status} =
        System.cmd(
          System.find_executable("env"),
          [
            name <> "=" <> <<255>>,
            System.find_executable("elixir"),
            "--erl",
            "+S 2:2",
            "-pa",
            runtime_path,
            "-pa",
            stdlib_path,
            "-e",
            code
          ],
          stderr_to_stdout: true
        )

      assert status == 0, output
      assert output == "otp-native-text\n"
    end

    test "host helper exposes a source-bound, explicit trust contract" do
      trust = :cure_std_trusted_env.__cure_trust__()
      source = File.read!(Path.expand("../../../lib/cure/trusted/env.ex", __DIR__))

      assert trust.source_sha256 == Base.encode16(:crypto.hash(:sha256, source), case: :lower)
      assert trust.contract =~ ":os.getenv/1 exactly once"
      assert trust.contract =~ "original-byte UTF-8 validity is not asserted"
    end
  end

  describe "has?/1" do
    test "true for a set variable, including an empty one" do
      set = unique_var("HAS_SET")
      empty = unique_var("HAS_EMPTY")
      System.put_env(set, "x")
      System.put_env(empty, "")
      on_exit(fn -> System.delete_env(set) end)
      on_exit(fn -> System.delete_env(empty) end)

      assert env_module().has?(cure_string(set)) == true
      assert env_module().has?(cure_string(empty)) == true
    end

    test "false for an unset variable" do
      name = unique_var("HAS_UNSET")
      System.delete_env(name)

      assert env_module().has?(cure_string(name)) == false
    end
  end

  describe "names/0" do
    test "includes a variable that is set" do
      name = unique_var("NAMES")
      System.put_env(name, "x")
      on_exit(fn -> System.delete_env(name) end)

      names = env_module().names() |> Enum.map(&cure_text/1)

      assert name in names
    end

    test "is sorted and free of duplicates" do
      names = env_module().names() |> Enum.map(&cure_text/1)

      assert names == Enum.sort(names)
      assert names == Enum.uniq(names)
    end

    test "does not include a variable that was deleted" do
      name = unique_var("GONE")
      System.put_env(name, "x")
      System.delete_env(name)

      refute name in (env_module().names() |> Enum.map(&cure_text/1))
    end
  end
end
