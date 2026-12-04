defmodule Cure.Audit.TrustedHardeningTest do
  use ExUnit.Case, async: true

  alias Cure.Audit.{CLI, Format, Trusted, TrustSnapshot, TrustTypes}
  alias Cure.Compiler.{Lexer, Parser}
  alias Cure.Elab.Program

  @moduletag :tmp_dir

  defp parse!(source) do
    assert {:ok, tokens} = Lexer.tokenize(source, emit_events: false)
    assert {:ok, ast} = Parser.parse(tokens, emit_events: false)
    ast
  end

  defp violations(source) do
    Trusted.violations_for("synthetic.cure", parse!(source), source)
  end

  defp has_rule?(violations, rule), do: Enum.any?(violations, &(&1.rule == rule))

  defp fixture(dir, source \\ nil) do
    path = Path.join([dir, "lib", "trusted", "probe.cure"])
    File.mkdir_p!(Path.dirname(path))

    source =
      source ||
        """
        mod Trusted.SnapshotProbe
          ## Trust: `:erlang.length/1` returns the number of elements in a proper list.
          @extern(:erlang, :length, 1)
          fn count(xs: List(Int)) -> Int
        """

    File.write!(path, source)
    path
  end

  test "carrier aliases cannot hide local, forward, or chained bare Tuple returns" do
    for aliases <- [
          "typealias Raw = Tuple",
          "typealias Raw = Hidden\n  typealias Hidden = Tuple"
        ] do
      source = """
      mod Trusted.HiddenCarrier
        fn leak(value: Raw) -> Raw = value
        #{aliases}
      """

      assert has_rule?(violations(source), :t1_untotal_surface)
    end
  end

  test "binary aliases require the same direct extern pass-through as a spelled Binary" do
    source = """
    mod Trusted.HiddenBinary
      typealias Bytes = Binary
      fn leak(value: Bytes) -> Bytes = value
    """

    assert has_rule?(violations(source), :t1_untotal_surface)

    source = """
    mod Trusted.ValidBinary
      typealias Bytes = Binary
      ## Trust: `:crypto.strong_rand_bytes/1` returns the requested bytes or raises.
      @extern(:crypto, :strong_rand_bytes, 1)
      local fn raw(n: Int) -> Bytes
      fn bytes(n: Int) -> Bytes = raw(n)
    """

    assert violations(source) == []
  end

  test "false equality aliases and parameterized aliases are rejected" do
    for alias_source <- [
          "typealias Claim = Equivalent(Nat, 1, 2)",
          "typealias Equality(n: Nat) = Equivalent(Nat, n, 2)\n  typealias Claim = Equality(1)"
        ] do
      source = """
      mod Trusted.HiddenProof
        #{alias_source}
        ## Trust: `:erlang.self/0` supplies an asserted proof, not checked by Cure.
        @extern(:erlang, :self, 0)
        local fn forge() -> Claim
      """

      assert {:ok, _} = Program.elaborate(source)
      assert has_rule?(violations(source), :t3_proof_claim)
    end
  end

  test "imported certified aliases cannot hide carrier or equality results", %{tmp_dir: dir} do
    provider = Path.join([dir, "lib", "provider.cure"])
    File.mkdir_p!(Path.dirname(provider))

    File.write!(provider, """
    mod Audit.AliasProvider
      typealias Carrier = Tuple
      typealias Claim = Equivalent(Nat, 1, 2)
    """)

    path =
      fixture(dir, """
      mod Trusted.ImportedAlias
        use Audit.AliasProvider
        fn leak(x: Carrier) -> Carrier = x
        ## Trust: `:erlang.self/0` is deliberately asserted at a false proposition.
        @extern(:erlang, :self, 0)
        local fn forge() -> Claim
      """)

    assert {:ok, checked} = Trusted.inspect_source(path)
    assert has_rule?(checked.violations, :t1_untotal_surface)
    assert has_rule?(checked.violations, :t3_proof_claim)
  end

  test "semantic checks inspect definitions absent from the authored syntax" do
    source = """
    mod Trusted.ExpandedProof
      ## Trust: `:erlang.self/0` is an unproved foreign postulate.
      @extern(:erlang, :self, 0)
      fn forge() -> Equivalent(Nat, 1, 2)
    """

    assert {:ok, env} = Program.elaborate(source)
    assert {:ok, found} = TrustTypes.check(env, {:block, [], []})
    assert has_rule?(found, :t3_proof_claim)
  end

  test "inferred returns still expose forbidden carriers" do
    assert has_rule?(violations("mod Trusted.Inferred\n  fn leak(x: Tuple) = x\n"), :t1_untotal_surface)
  end

  test "universe equality aliases and higher-order or nested proof results are rejected" do
    for {imports, result} <- [
          {"use Std.Equivalent\n  typealias Claim = TypeEquivalent(Nat, Int)", "Claim"},
          {"", "(Nat) -> Equivalent(Nat, 1, 2)"},
          {"use Std.Option", "Option(Equivalent(Nat, 1, 2))"}
        ] do
      source = """
      mod Trusted.OtherProofClaims
        #{imports}
        ## Trust: `:erlang.self/0` is a deliberately unproved foreign postulate.
        @extern(:erlang, :self, 0)
        fn forge() -> #{result}
      """

      assert has_rule?(violations(source), :t3_proof_claim)
    end
  end

  test "actual declaration macros cannot hide externs or proof claims" do
    for {template, rule} <- [
          {"@extern(:erlang, :self, 0) fn hidden() -> Atom", :t2_undeclared_boundary},
          {"fn hidden() -> Equivalent(Nat, 1, 1) = reflexive()", :t3_proof_claim}
        ] do
      source = """
      mod Trusted.Generated
        macro Rules
          syntax generate becomes #{template}
        generate
      """

      assert {:ok, _} = Program.elaborate(source)
      assert has_rule?(violations(source), rule)
    end
  end

  test "a private same-arity overload cannot hide a public carrier result" do
    source = """
    mod Trusted.OverloadVisibility
      ## Trust: `:erlang.self/0` returns an opaque foreign carrier.
      @extern(:erlang, :self, 0)
      local fn seed() -> Tuple
      local fn raw(x: Int) -> Tuple = seed()
      fn raw(x: String) -> Tuple = seed()
    """

    assert {:ok, _} = Program.elaborate(source)
    assert has_rule?(violations(source), :t1_untotal_surface)
  end

  test "normalization exhaustion is an error rather than an accepted opaque alias" do
    source = """
    mod Trusted.FueledAliases
      typealias A = B
      typealias B = C
      typealias C = Tuple
      fn leak(x: A) -> A = x
    """

    assert {:ok, env} = Program.elaborate(source)

    assert {:error, {:trust_type_normalization_exhausted, _}} =
             TrustTypes.check(env, parse!(source), normalization_fuel: 1)
  end

  test "strings, plain comments, empty docs, wrong targets and fenced examples cannot supply Trust" do
    for marker <- [
          "fn marker() -> String = \"## Trust:\"",
          "# Trust: `:erlang.self/0` returns a process identifier.",
          "## Trust:",
          "## Trust: `:erlang.node/0` returns the current node.",
          "## ```text\n  ## Trust: `:erlang.self/0` returns a process identifier.\n  ## ```"
        ] do
      source = """
      mod Trusted.FakeAnnotation
        #{marker}
        @extern(:erlang, :self, 0)
        local fn raw() -> Atom
      """

      assert has_rule?(violations(source), :t2_undeclared_boundary), marker
    end
  end

  test "a nearby overload annotation cannot document another extern target" do
    source = """
    mod Trusted.OverloadedAnnotations
      ## Trust: `:erlang.node/0` returns the node atom.
      @extern(:erlang, :node, 0)
      local fn raw() -> Atom
      @extern(:erlang, :length, 1)
      local fn raw(xs: List(Int)) -> Int
    """

    assert has_rule?(violations(source), :t2_undeclared_boundary)
  end

  test "snapshots include contracts, are byte-identical, and never write implicitly", %{tmp_dir: dir} do
    path = fixture(dir)
    baseline = Path.rootname(path) <> ".trust"

    assert {:ok, first} = Trusted.snapshot(path)
    assert {:ok, ^first} = Trusted.snapshot(path)
    assert first =~ "erlang:length/1"
    assert first =~ "Trust (Trusted.SnapshotProbe#count):"
    assert first =~ "number of elements"
    refute first =~ dir
    refute File.exists?(baseline)
    assert {:violations, text} = CLI.check_trusted(dir)
    assert text =~ "baseline is missing"
    refute File.exists?(baseline)

    File.write!(baseline, first)
    assert {:ok, text} = CLI.check_trusted(dir)
    assert text =~ "T4 reviewed snapshots: ok"
  end

  test "extern, signature, and annotation mutations all invalidate the reviewed baseline", %{tmp_dir: dir} do
    path = fixture(dir)
    original = File.read!(path)
    assert {:ok, baseline} = Trusted.snapshot(path)
    File.write!(Path.rootname(path) <> ".trust", baseline)

    mutations = [
      String.replace(original, ":erlang.length/1", ":erlang.byte_size/1")
      |> String.replace("@extern(:erlang, :length, 1)", "@extern(:erlang, :byte_size, 1)")
      |> String.replace("List(Int)", "Binary"),
      String.replace(original, "List(Int)", "List(Atom)"),
      String.replace(original, "proper list", "proper finite list")
    ]

    for changed <- mutations do
      File.write!(path, changed)
      assert {:violations, text} = CLI.check_trusted(dir)
      assert text =~ "baseline differs"
      assert File.read!(Path.rootname(path) <> ".trust") == baseline
    end
  end

  test "changing only an extern result alias invalidates its semantic signature", %{tmp_dir: dir} do
    source = """
    mod Trusted.AliasSignature
      use Std.Result
      typealias Reply = Result(Int, Atom)
      ## Trust: `:erlang.self/0` is deliberately asserted at the declared reply type.
      @extern(:erlang, :self, 0)
      fn reply() -> Reply
    """

    path = fixture(dir, source)
    assert {:ok, first} = Trusted.snapshot(path)
    assert first =~ "type_sha256:"
    File.write!(Path.rootname(path) <> ".trust", first)
    File.write!(path, String.replace(source, "Result(Int, Atom)", "Result(String, Atom)"))
    assert {:ok, second} = Trusted.snapshot(path)
    refute first == second
    assert {:violations, text} = CLI.check_trusted(dir)
    assert text =~ "baseline differs"
  end

  test "a reachable trusted runtime helper must publish an implementation identity", %{tmp_dir: dir} do
    path =
      fixture(dir, """
      mod Trusted.MissingRuntimeIdentity
        ## Trust: `:cure_std_trusted_missing_audit_helper.read/0` returns the declared atom.
        @extern(:cure_std_trusted_missing_audit_helper, :read, 0)
        fn read() -> Atom
      """)

    assert {:error, {:missing_runtime_trust_identity, :cure_std_trusted_missing_audit_helper}} =
             Trusted.snapshot(path)
  end

  test "transitive extern changes alter the consumer baseline", %{tmp_dir: dir} do
    provider = Path.join([dir, "lib", "provider.cure"])
    File.mkdir_p!(Path.dirname(provider))

    original = """
    mod Trusted.AuditProvider
      ## Trust: `:erlang.length/1` counts proper list elements.
      @extern(:erlang, :length, 1)
      fn count(xs: List(Int)) -> Int
    """

    File.write!(provider, original)

    path =
      fixture(dir, """
      mod Trusted.TransitiveConsumer
        use Trusted.AuditProvider
        fn count_items(xs: List(Int)) -> Int = count(xs)
      """)

    assert {:ok, first} = Trusted.snapshot(path)
    assert first =~ "Trust (Trusted.AuditProvider#count)"
    assert first =~ "counts proper list elements"

    File.write!(provider, String.replace(original, "proper list", "proper finite list"))
    assert {:ok, second} = Trusted.snapshot(path)
    refute first == second
  end

  test "a transitive user module cannot smuggle an undocumented boundary", %{tmp_dir: dir} do
    provider = Path.join([dir, "lib", "user_provider.cure"])
    File.mkdir_p!(Path.dirname(provider))

    File.write!(provider, """
    mod Audit.UndocumentedProvider
      @extern(:erlang, :length, 1)
      local fn raw_count(xs: List(Int)) -> Int
      fn count(xs: List(Int)) -> Int = raw_count(xs)
    """)

    path =
      fixture(dir, """
      mod Trusted.UsesUserProvider
        use Audit.UndocumentedProvider
        fn count_items(xs: List(Int)) -> Int = count(xs)
      """)

    assert {:ok, checked} = Trusted.inspect_source(path)
    assert has_rule?(checked.violations, :t2_undeclared_boundary)
    assert {:error, _} = Trusted.snapshot(path)

    File.write!(provider, """
    mod Audit.UndocumentedProvider
      ## Trust: `:erlang.length/1` counts the elements in a proper list.
      @extern(:erlang, :length, 1)
      local fn raw_count(xs: List(Int)) -> Int
      fn count(xs: List(Int)) -> Int = raw_count(xs)
    """)

    assert {:ok, snapshot} = Trusted.snapshot(path)
    assert snapshot =~ "Trust (Audit.UndocumentedProvider#raw_count)"
    assert snapshot =~ "counts the elements in a proper list"
    File.write!(Path.rootname(path) <> ".trust", snapshot)

    changed =
      provider
      |> File.read!()
      |> String.replace(":erlang.length/1", ":lists.sum/1")
      |> String.replace("@extern(:erlang, :length, 1)", "@extern(:lists, :sum, 1)")

    File.write!(provider, changed)
    assert {:ok, changed_snapshot} = Trusted.snapshot(path)
    assert changed_snapshot =~ "lists:sum/1"
    refute changed_snapshot == snapshot
    assert {:violations, text} = CLI.check_trusted(dir)
    assert text =~ "baseline differs"
  end

  test "missing roots, empty roots, invalid identities and invalid bodies fail closed", %{tmp_dir: dir} do
    assert {:violations, _} = CLI.check_trusted(Path.join(dir, "missing"))
    assert {:violations, _} = CLI.check_trusted(dir)

    for source <- ["mod NotTrusted.Probe\n  fn ok() -> Int = 1\n", "mod Trusted.Broken\n  fn broken() -> Int\n"] do
      path = fixture(dir, source)
      assert {:error, _} = Trusted.snapshot(path)
      assert {:violations, _} = CLI.check_trusted(dir)
    end
  end

  test "trusted JSON includes attached contracts while generic reports retain their schema", %{tmp_dir: dir} do
    path = fixture(dir)
    assert {:ok, checked} = Trusted.inspect_source(path)
    assert {:ok, report} = TrustSnapshot.enrich(checked.report, checked.annotations)
    decoded = report |> Format.render(format: "json") |> :json.decode()
    assert [%{"trust" => trust, "via" => "Trusted.SnapshotProbe#count"}] = decoded["trust_annotations"]
    assert trust =~ "number of elements"
    assert decoded["runtime_trust"] == []

    ordinary = %Cure.Audit.Ledger.Report{} |> Format.render(format: "json") |> :json.decode()
    refute Map.has_key?(ordinary, "trust_annotations")
  end
end
