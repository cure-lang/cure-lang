defmodule Cure.Stdlib.TrustedEnvTest do
  @moduledoc """
  `Trusted.Env`: environment variables for the trusted layer.

  The claim under test is the same one `Trusted.File` makes — that a fallible
  operation puts its failure in the type. Here the two failure modes are
  "unset" and "not valid UTF-8", and they are deliberately distinct:

    * `get/1` collapses both to `None()` for callers that only need a value;
    * `get_checked/1` keeps them apart for callers that need to tell a missing
      setting from a malformed one.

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

  # A variable name unique to this test, so a concurrent suite cannot collide.
  defp unique_var(tag) do
    "CURE_TRUSTED_ENV_TEST_#{tag}_#{System.unique_integer([:positive])}"
  end

  setup do
    on_exit(fn -> :ok end)
    :ok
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

  describe "names/1" do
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
