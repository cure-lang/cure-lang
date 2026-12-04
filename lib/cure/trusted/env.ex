defmodule :cure_std_trusted_env do
  @moduledoc """
  Narrow single-read boundary for `Trusted.Env`.

  `read/1` accepts a code-point list and returns Cure's erased
  `Result(Option(List(Char)), Atom)`: `{:ok, {:some, chars}}`, `{:ok, :none}`,
  or `{:error, :badarg}`. It validates names before calling `:os.getenv/1`,
  then pattern-matches that one captured reply. A concurrent deletion can
  therefore never substitute `false` for an already checked charlist.

  The only effectful OTP dependency is `:os.getenv/1`. Returned text follows
  OTP's Unicode/native-encoding conversion, including its fallback for native
  bytes that are not UTF-8. This helper neither reads raw OS bytes nor claims
  that the original bytes were valid UTF-8.
  """

  @source_sha256 :crypto.hash(:sha256, File.read!(__ENV__.file))
                 |> Base.encode16(case: :lower)
  @trust_contract """
  read/1 rejects empty names, NUL, '=', invalid code points, and surrogates;
  it calls :os.getenv/1 exactly once for a valid name. OTP returns false for an
  unset variable or a Unicode code-point list, preserving an empty list as a
  set-but-empty value. The captured reply alone determines the returned Cure
  Result/Option tags; no second environment read or unchecked cast occurs.
  OTP has already decoded native bytes, including its encoding fallback;
  original-byte UTF-8 validity is not asserted. ArgumentError becomes :badarg.
  :os.getenv/1 is the only effectful OTP call; Enum.all?/2 and scalar checks
  perform name validation. The source SHA256 binds this contract to this helper.
  """

  @doc false
  def __cure_trust__, do: %{contract: @trust_contract, source_sha256: @source_sha256}

  @spec read(charlist()) :: {:ok, :none | {:some, charlist()}} | {:error, :badarg}
  def read(name) when is_list(name) do
    if valid_name?(name) do
      case :os.getenv(name) do
        false -> {:ok, :none}
        chars when is_list(chars) -> {:ok, {:some, chars}}
      end
    else
      {:error, :badarg}
    end
  rescue
    ArgumentError -> {:error, :badarg}
  end

  def read(_name), do: {:error, :badarg}

  defp valid_name?([]), do: false
  defp valid_name?(name), do: Enum.all?(name, &valid_name_character?/1)

  defp valid_name_character?(cp)
       when is_integer(cp) and cp > 0 and cp <= 0x10FFFF and cp != ?=,
       do: cp < 0xD800 or cp > 0xDFFF

  defp valid_name_character?(_cp), do: false
end
