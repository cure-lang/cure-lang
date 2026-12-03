defmodule Cure.Stdlib.CodeGenE2ETest do
  use ExUnit.Case, async: false

  @cg :"Cure.Std.CodeGen"

  defp s(bin), do: {:String, String.to_charlist(bin)}
  defp str({:String, chars}), do: List.to_string(chars)

  test "Cure program using Std.CodeGen generates, parse-verifies, compiles, and executes a Cure module" do
    driver_source = """
    mod Demo.CodeGenDriver
      use Std.CodeGen
      use Std.Result

      fn generate_api() -> Result(String, CodeGenError) =
        let user_rec =
          gen_rec("User", [
            gen_field("id", gen_type_ref("Int")),
            gen_field("name", gen_type_ref("String"))
          ])
          |> with_doc("A generated user record.")

        let status_type =
          gen_type("Status", [
            gen_variant("Active"),
            gen_variant("Suspended")
          ])

        let status_code_fn =
          gen_fn(
            "status_code",
            [gen_param("st", gen_type_ref("Status"))],
            gen_type_ref("Int"),
            gen_match(gen_var("st"), [
              gen_arm(gen_call("Active", []), to_syntax(1)),
              gen_arm(gen_call("Suspended", []), to_syntax(0))
            ])
          )
          |> with_doc("Map a Status to its integer code.")

        let greet_fn =
          gen_fn(
            "greet",
            [gen_param("u", gen_type_ref("User"))],
            gen_type_ref("String"),
            gen_qual_call("Std.String", "concat", [
              to_syntax("Hello, "),
              gen_field_access(gen_var("u"), "name")
            ])
          )
          |> with_doc("Greet a user by name.")

        let add_fn =
          gen_fn(
            "add_offset",
            [gen_param("x", gen_type_ref("Int"))],
            gen_type_ref("Int"),
            gen_binop("+", gen_var("x"), to_syntax(10))
          )

        gen_mod("Demo.GeneratedApi", [])
        |> with_doc("Auto-generated API module.")
        |> add_use("Std.String")
        |> add_decl(gen_section("Types"))
        |> add_decl(user_rec)
        |> add_decl(status_type)
        |> add_decl(gen_section("Functions"))
        |> add_decl(status_code_fn)
        |> add_decl(greet_fn)
        |> add_decl(add_fn)
        |> render_verified()
    """

    assert {:ok, driver_mod} = Cure.Compiler.compile_and_load(driver_source, emit_events: false)
    assert {:ok, generated_cure_str} = driver_mod.generate_api()
    generated_source = str(generated_cure_str)

    # Verify the generated source has expected Cure constructs
    assert generated_source =~ "## Auto-generated API module."
    assert generated_source =~ "mod Demo.GeneratedApi"
    assert generated_source =~ "# -- Types ---"
    assert generated_source =~ "rec User"
    assert generated_source =~ "type Status = Active | Suspended"
    assert generated_source =~ "fn status_code(st: Status) -> Int"
    assert generated_source =~ "fn greet(u: User) -> String"
    assert generated_source =~ "fn add_offset(x: Int) -> Int = x + 10"

    # Compile and load the Cure-generated module onto the BEAM!
    assert {:ok, api_mod} = Cure.Compiler.compile_and_load(generated_source, emit_events: false)

    # Execute the generated functions on the BEAM
    assert api_mod.add_offset(32) == 42
    assert api_mod.status_code(:Active) == 1
    assert api_mod.status_code(:Suspended) == 0
    assert str(api_mod.greet({:User, 1, s("Ada")})) == "Hello, Ada"
  end

  test "round-trip fixpoint: render_verified -> parse_source -> render_verified is idempotent" do
    m =
      @cg.gen_mod(s("Demo.Fixpoint"), [])
      |> @cg.add_use(s("Std.String"))
      |> @cg.add_decl(
        @cg.gen_fn(
          s("double"),
          [@cg.gen_param(s("n"), @cg.gen_type_ref(s("Int")))],
          @cg.gen_type_ref(s("Int")),
          @cg.gen_binop(s("*"), @cg.gen_var(s("n")), @cg.gen_int(2))
        )
      )

    assert {:ok, first} = @cg.render_verified(m)
    assert {:ok, reparsed} = @cg.parse_source(first)
    assert {:ok, second} = @cg.render_verified(reparsed)
    assert str(first) == str(second)
  end
end
