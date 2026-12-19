defmodule Cure.MCP.Server do
  @moduledoc """
  Model Context Protocol (MCP) server for the Cure programming language.

  Provides AI tool integration via JSON-RPC 2.0 over stdio (newline-delimited).

  ## Tools

  - `compile_cure` -- compile Cure source code, return result or errors
  - `parse_cure` -- parse source and return AST summary
  - `type_check_cure` -- type-check source, return errors/warnings
  - `get_proof_state` -- inspect open proof goals, targets, and hypotheses at a position or whole buffer
  - `try_tactic` -- test a candidate tactic at a hole (or on a proof buffer) with kernel checking and `simp?` traces
  - `validate_syntax` -- quick syntax validation (lex + parse only)
  - `get_syntax_help` -- get help on a Cure syntax topic
  - `get_stdlib_docs` -- get documentation for a stdlib module

  ## Usage

      cure mcp
  """

  alias Cure.Compiler.{Lexer, Parser}
  alias Cure.Diagnostic.Sink

  @tools [
    %{
      "name" => "compile_cure",
      "description" =>
        "Compile Cure source code to BEAM bytecode. Returns the module name on success or error details.",
      "inputSchema" => %{
        "type" => "object",
        "properties" => %{"source" => %{"type" => "string", "description" => "Cure source code"}},
        "required" => ["source"]
      }
    },
    %{
      "name" => "parse_cure",
      "description" => "Parse Cure source code and return a summary of the AST structure.",
      "inputSchema" => %{
        "type" => "object",
        "properties" => %{"source" => %{"type" => "string", "description" => "Cure source code"}},
        "required" => ["source"]
      }
    },
    %{
      "name" => "type_check_cure",
      "description" => "Type-check Cure source code. Returns errors and warnings.",
      "inputSchema" => %{
        "type" => "object",
        "properties" => %{"source" => %{"type" => "string", "description" => "Cure source code"}},
        "required" => ["source"]
      }
    },
    %{
      "name" => "validate_syntax",
      "description" => "Quick syntax validation -- lex and parse only, no type checking.",
      "inputSchema" => %{
        "type" => "object",
        "properties" => %{"source" => %{"type" => "string", "description" => "Cure source code"}},
        "required" => ["source"]
      }
    },
    %{
      "name" => "get_syntax_help",
      "description" =>
        "Get help on a Cure syntax topic (functions, types, fsm, interfaces, pattern_matching, modules, records).",
      "inputSchema" => %{
        "type" => "object",
        "properties" => %{"topic" => %{"type" => "string", "description" => "Syntax topic name"}},
        "required" => ["topic"]
      }
    },
    %{
      "name" => "get_stdlib_docs",
      "description" => "Get documentation for a Cure standard library module (Std.Core, Std.List, Std.Math, etc.).",
      "inputSchema" => %{
        "type" => "object",
        "properties" => %{"module" => %{"type" => "string", "description" => "Module name, e.g. Std.List"}},
        "required" => ["module"]
      }
    },
    %{
      "name" => "get_proof_state",
      "description" =>
        "Inspect kernel-checked open proof goals, targets, and local hypotheses for Cure source code (optionally at a 0-based line/character cursor position).",
      "inputSchema" => %{
        "type" => "object",
        "properties" => %{
          "source" => %{"type" => "string", "description" => "Cure source code"},
          "line" => %{"type" => "integer", "description" => "Optional 0-based cursor line"},
          "character" => %{"type" => "integer", "description" => "Optional 0-based cursor character"}
        },
        "required" => ["source"]
      }
    },
    %{
      "name" => "try_tactic",
      "description" =>
        "Substitute a candidate tactic or proof expression at a named hole (e.g. ?goal) and kernel-check the result, returning closure status, remaining goals, diagnostics, and any simp? rule traces.",
      "inputSchema" => %{
        "type" => "object",
        "properties" => %{
          "source" => %{"type" => "string", "description" => "Cure source code containing a hole (e.g. ?goal)"},
          "tactic" => %{
            "type" => "string",
            "description" => "Candidate tactic or proof expression (e.g. 'by ring', 'by omega', 'simp?')"
          },
          "hole" => %{"type" => "string", "description" => "Optional hole token to replace (default: first ?name hole)"}
        },
        "required" => ["source", "tactic"]
      }
    }
  ]

  @tool_names Enum.map(@tools, & &1["name"])

  # -- Public API --------------------------------------------------------------

  @doc "Start the MCP server (blocking, reads from stdio)."
  def start do
    Application.ensure_all_started(:cure)
    _ = Cure.Stdlib.Preload.preload(kind: :all)
    :io.setopts(:standard_io, binary: true, encoding: :latin1)
    loop()
  end

  @doc """
  Handle a single JSON-RPC request map and return the response map.

  Used for testing without the stdio loop.
  """
  @spec handle_request(map()) :: map() | nil
  def handle_request(%{"method" => method, "id" => id} = req) do
    params = Map.get(req, "params", %{})

    case dispatch(method, params) do
      {:rpc_error, code, message} ->
        %{"jsonrpc" => "2.0", "id" => id, "error" => %{"code" => code, "message" => message}}

      result ->
        %{"jsonrpc" => "2.0", "id" => id, "result" => result}
    end
  end

  def handle_request(%{"method" => method} = req) do
    params = Map.get(req, "params", %{})
    _result = dispatch(method, params)
    nil
  end

  # -- Stdio Loop --------------------------------------------------------------

  defp loop do
    case IO.gets("") do
      :eof ->
        :ok

      {:error, _} ->
        :ok

      line when is_binary(line) ->
        with <<_::utf8, _::binary>> = line <- String.trim(line),
             {:ok, request} <- safe_decode(line),
             %{} = response <- handle_request(request),
             do: send_response(response)

        loop()
    end
  end

  defp send_response(response) do
    json = :json.encode(response) |> IO.iodata_to_binary()
    IO.puts(json)
  end

  defp safe_decode(binary) do
    {:ok, :json.decode(binary)}
  rescue
    _ -> :error
  end

  # -- Method Dispatch ---------------------------------------------------------

  defp dispatch("initialize", _params) do
    %{
      "protocolVersion" => "2024-11-05",
      "capabilities" => %{"tools" => %{"listChanged" => false}},
      "serverInfo" => %{"name" => "cure-mcp", "version" => Cure.version()}
    }
  end

  defp dispatch("tools/list", _params) do
    %{"tools" => @tools}
  end

  defp dispatch("tools/call", %{"name" => name, "arguments" => args}) do
    call_tool(name, args)
  end

  defp dispatch("tools/call", %{"name" => name}) do
    call_tool(name, %{})
  end

  defp dispatch("ping", _params), do: %{}

  defp dispatch("notifications/initialized", _params), do: :ok

  defp dispatch(method, _params), do: {:rpc_error, -32_601, "Method not found: #{method}"}

  # -- Tool Implementations ----------------------------------------------------

  defp call_tool("compile_cure", %{"source" => source}) do
    case Cure.Compiler.compile_and_load(source, file: "mcp.cure", emit_events: false) do
      {:ok, module} ->
        exports =
          module.module_info(:exports)
          |> Enum.reject(fn {n, _} -> n == :module_info end)
          |> Enum.map(fn {n, a} -> "#{n}/#{a}" end)
          |> Enum.join(", ")

        text_result("Compiled successfully: #{module}\nExports: #{exports}")

      {:error, reason} ->
        diagnostic_result(reason, source)
    end
  end

  defp call_tool("parse_cure", %{"source" => source}) do
    with {:ok, tokens} <- Lexer.tokenize(source, file: "mcp.cure", emit_events: false),
         {:ok, ast} <- Parser.parse(tokens, file: "mcp.cure", emit_events: false) do
      text_result(summarize_ast(ast))
    else
      {:error, reason} -> diagnostic_result(reason, source)
    end
  end

  defp call_tool("type_check_cure", %{"source" => source}) do
    with {:ok, tokens} <- Lexer.tokenize(source, file: "mcp.cure", emit_events: false),
         {:ok, ast} <- Parser.parse(tokens, file: "mcp.cure", emit_events: false) do
      case Cure.Elab.Program.check_ast(ast) do
        {:ok, _env} -> text_result("Type check passed: no errors.")
        {:error, errors} -> diagnostic_result(errors, source)
      end
    else
      {:error, reason} -> diagnostic_result(reason, source)
    end
  end

  defp call_tool("validate_syntax", %{"source" => source}) do
    with {:ok, tokens} <- Lexer.tokenize(source, file: "mcp.cure", emit_events: false),
         {:ok, _ast} <- Parser.parse(tokens, file: "mcp.cure", emit_events: false) do
      text_result("Syntax is valid. #{length(tokens)} tokens parsed.")
    else
      {:error, reason} -> diagnostic_result(reason, source)
    end
  end

  defp call_tool("get_syntax_help", %{"topic" => topic}) do
    text_result(syntax_help(topic))
  end

  defp call_tool("get_stdlib_docs", %{"module" => module}) do
    text_result(stdlib_docs(module))
  end

  defp call_tool("get_proof_state", %{"source" => source} = args) when is_binary(source) do
    {_result, context} = Cure.Elab.SourceContext.analyze(source, file: "mcp.cure", emit_events: false)

    goals =
      case {Map.get(args, "line"), Map.get(args, "character")} do
        {line, char} when is_integer(line) and is_integer(char) ->
          Cure.Elab.SourceContext.at(context, %{"line" => line, "character" => char})

        _ ->
          Cure.Elab.SourceContext.remaining(context)
      end

    formatted_goals = Enum.map(goals, &format_proof_goal/1)

    payload = %{
      "status" => Atom.to_string(context.status),
      "goals" => formatted_goals
    }

    text =
      case formatted_goals do
        [] ->
          "Status: #{context.status}\nNo open proof goals."

        list ->
          rendered =
            list
            |> Enum.with_index(1)
            |> Enum.map_join("\n\n", fn {goal, idx} ->
              header =
                if goal["function"] != "",
                  do: "Goal #{idx} — #{goal["function"]}",
                  else: "Goal #{idx}"

              hyps = Enum.map_join(goal["context"], "\n", &("  " <> &1))
              if hyps == "", do: "#{header}\n  ⊢ #{goal["goal"]}", else: "#{header}\n#{hyps}\n  ⊢ #{goal["goal"]}"
            end)

          "Status: #{context.status}\n#{rendered}"
      end

    %{
      "content" => [%{"type" => "text", "text" => text}],
      "structuredContent" => payload,
      "isError" => false
    }
  end

  defp call_tool("try_tactic", %{"source" => source, "tactic" => tactic} = args)
       when is_binary(source) and is_binary(tactic) do
    case substitute_hole(source, tactic, Map.get(args, "hole")) do
      {:ok, candidate_source} ->
        run_try_tactic(candidate_source)

      {:error, message} ->
        %{
          "content" => [%{"type" => "text", "text" => message}],
          "structuredContent" => %{"closed" => false, "status" => "invalid_hole", "error" => message},
          "isError" => true
        }
    end
  end

  defp call_tool(name, _args) when name in @tool_names do
    diagnostic = Cure.Diagnostic.Operational.usage("Invalid arguments for MCP tool '#{name}'")
    diagnostic_result(diagnostic, nil)
  end

  defp call_tool(name, _args) do
    diagnostic = Cure.Diagnostic.Operational.usage("Unknown MCP tool '#{name}'")
    diagnostic_result(diagnostic, nil)
  end

  defp format_proof_goal(goal) do
    %{
      "function" => to_string(Map.get(goal, :function, "")),
      "goal" => to_string(Map.get(goal, :goal, "")),
      "context" => Enum.map(Map.get(goal, :context, []), &to_string/1)
    }
  end

  defp substitute_hole(source, tactic, nil) do
    case Regex.run(~r/\?[A-Za-z_][A-Za-z0-9_]*/, source) do
      [hole] -> {:ok, String.replace(source, hole, tactic, global: false)}
      nil -> {:ok, source}
    end
  end

  defp substitute_hole(source, tactic, hole) when is_binary(hole) do
    token = if String.starts_with?(hole, "?"), do: hole, else: "?" <> hole

    if String.contains?(source, token) do
      {:ok, String.replace(source, token, tactic, global: false)}
    else
      {:error, "Hole '#{token}' not found in source."}
    end
  end

  defp run_try_tactic(candidate_source) do
    file = "mcp_tactic_#{System.unique_integer([:positive])}.cure"

    {result, context, traces} =
      fn ->
        Cure.Pipeline.Events.subscribe(:type_checker, :simp_trace)
        {res, ctx} = Cure.Elab.SourceContext.analyze(candidate_source, file: file, emit_events: true)
        {res, ctx, drain_simp_traces(file, [])}
      end
      |> Task.async()
      |> Task.await(:infinity)

    remaining = context |> Cure.Elab.SourceContext.remaining() |> Enum.map(&format_proof_goal/1)
    closed? = context.status == :checked and remaining == []

    diagnostic_text =
      case result do
        {:ok, _} ->
          nil

        {:error, reason} ->
          {diagnostic, registry} = Cure.Diagnostic.Host.to_diagnostic(reason, file, candidate_source)
          Sink.new(format: :plain, color: :never, width: 80, registry: registry) |> Sink.render(diagnostic)
      end

    payload = %{
      "closed" => closed?,
      "status" => Atom.to_string(context.status),
      "remaining_goals" => remaining,
      "simp_trace" => traces,
      "diagnostic" => diagnostic_text
    }

    summary =
      cond do
        closed? -> "Tactic closed all goals (kernel checked)."
        diagnostic_text -> "Tactic failed:\n" <> diagnostic_text
        true -> "Tactic progressed; #{length(remaining)} goal(s) remaining."
      end

    %{
      "content" => [%{"type" => "text", "text" => summary}],
      "structuredContent" => payload,
      "isError" => false
    }
  end

  defp drain_simp_traces(file, acc) do
    receive do
      {Cure.Pipeline.Events, :type_checker, :simp_trace, payload, %{file: ^file} = meta} ->
        entry = %{
          "line" => Map.get(meta, :line),
          "lemmas" => payload |> Map.get(:lemmas, []) |> Enum.map(&format_simp_item/1),
          "rules" => payload |> Map.get(:rules, []) |> Enum.map(&format_simp_item/1)
        }

        drain_simp_traces(file, [entry | acc])
    after
      0 -> Enum.reverse(acc)
    end
  end

  defp format_simp_item(%{name: name}), do: to_string(name)
  defp format_simp_item(%{id: id}), do: to_string(id)
  defp format_simp_item({tag, _}) when is_atom(tag), do: Atom.to_string(tag)
  defp format_simp_item(other) when is_binary(other) or is_atom(other), do: to_string(other)
  defp format_simp_item(other), do: inspect(other)

  defp text_result(text) when is_binary(text) do
    %{"content" => [%{"type" => "text", "text" => text}], "isError" => false}
  end

  defp diagnostic_result(reason, source) do
    {diagnostic, registry} = Cure.Diagnostic.Host.to_diagnostic(reason, "mcp.cure", source)

    text =
      Sink.new(format: :plain, color: :never, width: 80, registry: registry)
      |> Sink.render(diagnostic)

    machine =
      Sink.new(format: :json, registry: registry)
      |> Sink.render(diagnostic)

    %{
      "content" => [%{"type" => "text", "text" => text}],
      "isError" => true,
      "structuredContent" => %{"diagnostic" => machine}
    }
  end

  # -- AST Summary -------------------------------------------------------------

  defp summarize_ast({:container, meta, body}) do
    type = Keyword.get(meta, :container_type, :unknown)
    name = Keyword.get(meta, :name, "unnamed")

    items =
      Enum.map(body, fn
        {:function_def, m, _} -> "  fn #{Keyword.get(m, :name)}/#{Keyword.get(m, :arity, 0)}"
        {:container, m, _} -> "  #{Keyword.get(m, :container_type)} #{Keyword.get(m, :name)}"
        _ -> "  (other)"
      end)

    "#{type} #{name}\n#{Enum.join(items, "\n")}"
  end

  defp summarize_ast({:block, _, children}) do
    Enum.map_join(children, "\n\n", &summarize_ast/1)
  end

  defp summarize_ast(_), do: "(expression)"

  # -- Error Formatting --------------------------------------------------------

  # -- Syntax Help -------------------------------------------------------------

  defp syntax_help("functions") do
    """
    === Functions ===
    # Single-line function
    fn add(a: Int, b: Int) -> Int = a + b

    # Multi-line function body
    fn compute(x: Int) -> Int =
      let y = x * 2
      y + 1

    # Multi-clause function
    fn factorial(n: Int) -> Int
      | 0 -> 1
      | n -> n * factorial(n - 1)

    # Function with guard
    fn abs(x: Int) -> Int when x >= 0 = x

    # Private function
    local fn helper(x: Int) -> Int = x * 2

    # External function (FFI)
    @extern(:erlang, :abs, 1)
    fn abs(x: Int) -> Int
    """
  end

  defp syntax_help("types") do
    """
    === Types ===
    # ADT (sum type)
    type Color = Red | Green | Blue
    type Option(T) = Some(T) | None

    # Indexed / dependent type
    type Vector(T, n: Nat) =
      | VNil : Vector(T, Z)
      | VCons(head: T, tail: Vector(T, k)) : Vector(T, S(k))

    # Dependent pair / refinement via Std.Refine
    # (value + kernel-checked proof witness)
    type Refined(T, P: T -> Type) = Sigma(x: T, P(x))

    # Type alias
    type Name = String
    """
  end

  defp syntax_help("fsm") do
    """
    === Finite State Machines ===

    ## Transition-table mode
    fsm TrafficLight with Int
      initial Red
      Red --Timer--> Green
      Green --Timer--> Yellow
      Yellow --Timer--> Red

    ## Structured mode
    fsm Turnstile
      state Int
      events
        Coin -> :keep_state_and_data

    # Transition rows are checked Cure ADT values and dispatch is an ordinary
    # recursive standard-library function. Callback bodies are reparsed under
    # the lifted module's GenStatem context.
    """
  end

  defp syntax_help(topic) when topic in ["interfaces", "protocols"] do
    """
    === Interfaces ===
    interface Show(t)
      fn show(x: t) -> String

    implementation Show for Int
      fn show(x: Int) -> String = Std.String.from_int(x)

    implementation Show for Bool
      fn show(x: Bool) -> String = pickup
        x -> "true"
        else -> "false"
    """
  end

  defp syntax_help("pattern_matching") do
    """
    === Pattern Matching ===
    # Match expression
    match x
      Ok(v)    -> v
      Error(e) -> default

    # List patterns
    match list
      []       -> "empty"
      [h | t]  -> "has head"

    # Boolean match
    match flag
      true  -> "yes"
      false -> "no"
    """
  end

  defp syntax_help("modules") do
    """
    === Modules ===
    mod MyApp.Math
      fn add(a: Int, b: Int) -> Int = a + b
      fn mul(a: Int, b: Int) -> Int = a * b

    # Modules use indentation (no do...end)
    # All functions are public by default
    # Use 'local fn' for private functions
    """
  end

  defp syntax_help("records") do
    """
    === Records ===
    rec Point
      x: Int
      y: Int

    # Construction
    let p = Point{x: 1, y: 2}

    # Field access & functional update
    let x = p.x
    let q = Point{p | x: 10}

    # Pattern matching
    match p
      Point{x: a, y: b} -> a + b
    """
  end

  defp syntax_help(_topic) do
    "Available topics: functions, types, fsm, interfaces, pattern_matching, modules, records"
  end

  # -- Stdlib Docs -------------------------------------------------------------

  defp stdlib_docs(module_name) when is_binary(module_name) do
    case find_stdlib_source(module_name) do
      {:ok, path} ->
        case File.read(path) do
          {:ok, content} -> content
          {:error, _} -> "Source file not found: #{path}"
        end

      :error ->
        available = list_stdlib_modules() |> Enum.join(", ")
        "Module '#{module_name}' not found. Available modules: #{available}"
    end
  end

  defp stdlib_docs(_), do: stdlib_docs("")

  defp find_stdlib_source(module_name) do
    stem =
      module_name
      |> String.replace_prefix("Std.", "")
      |> String.replace_prefix("Trusted.", "")
      |> String.split(".")
      |> Enum.map_join("_", &Macro.underscore/1)

    candidate_names = ["#{stem}.cure"]

    stdlib_source_files()
    |> Enum.find(fn path ->
      Path.basename(path) in candidate_names or
        extract_module_name(path) == module_name
    end)
    |> case do
      nil -> :error
      path -> {:ok, path}
    end
  end

  defp list_stdlib_modules do
    stdlib_source_files()
    |> Enum.map(&extract_module_name/1)
    |> Enum.reject(&is_nil/1)
    |> Enum.uniq()
    |> Enum.sort()
  end

  defp stdlib_source_files do
    dirs =
      case Cure.Stdlib.Paths.source_dir() do
        nil -> ["lib/std", "lib/trusted"]
        dir -> [dir, Path.join(Path.dirname(dir), "trusted")]
      end

    dirs
    |> Enum.filter(&File.dir?/1)
    |> Enum.flat_map(&Path.wildcard(Path.join(&1, "**/*.cure")))
    |> Enum.sort()
  end

  defp extract_module_name(path) do
    case File.read(path) do
      {:ok, content} ->
        case Regex.run(~r/^\s*mod\s+([A-Z][A-Za-z0-9_.]*)/m, content) do
          [_, mod] -> mod
          _ -> nil
        end

      _ ->
        nil
    end
  end
end
