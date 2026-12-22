defmodule Cure.Release.UpgradeTest do
  use ExUnit.Case, async: false

  alias Cure.Diagnostic.Operational
  alias Cure.Release.{Appup, Diff, MigrationVerifier, Snapshot, Upgrade}
  alias Cure.Release.Diff.{AppDiff, ModuleChange}
  alias Cure.Release.Snapshot.ModuleInfo
  alias Cure.SMT.Process, as: Z3

  defp tmp_dir(prefix) do
    dir = Path.join(System.tmp_dir!(), "cure_upgrade_#{prefix}_#{System.unique_integer([:positive])}")
    File.mkdir_p!(dir)
    dir
  end

  defp int_type, do: {:data, :"Std.Int#Int", [], []}
  defp string_type, do: {:data, :"Std.String#String", [], []}
  defp tuple_int_int, do: {:tuple_type, [int_type(), int_type()]}

  defp refinement_type(pred) do
    {:data, :"Std.Sigma#Sigma",
     [
       {:level_value, %Cure.Core.UniverseLevel{constant: 0, atoms: []}},
       {:level_value, %Cure.Core.UniverseLevel{constant: 0, atoms: []}},
       int_type(),
       {:lam, :unrestricted, int_type(), {:data, :"Std.Proof.IntMath#IsTrue", [], [pred]}}
     ], []}
  end

  defp non_negative_type do
    refinement_type({:app, {:app, {:global, :"Std.Builtin#int_ge"}, {:var, 0}}, {:int_lit, 0}})
  end

  defp positive_type do
    refinement_type({:app, {:app, {:global, :"Std.Builtin#int_gt"}, {:var, 0}}, {:int_lit, 0}})
  end

  defp percentage_type do
    ge0 = {:app, {:app, {:global, :"Std.Builtin#int_ge"}, {:var, 0}}, {:int_lit, 0}}
    le100 = {:app, {:app, {:global, :"Std.Builtin#int_le"}, {:var, 0}}, {:int_lit, 100}}
    refinement_type({:app, {:app, {:global, :"Std.Bool#and"}, ge0}, le100})
  end

  # -- 1. MigrationVerifier: E124 Unmigrated State ---------------------------

  describe "MigrationVerifier state migration checks (E124)" do
    test "passes when stateful actor logic changes but State type is unchanged" do
      old_mod = %ModuleInfo{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        state_type: int_type()
      }

      new_mod = %ModuleInfo{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        state_type: int_type()
      }

      change = %ModuleChange{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        old_info: old_mod,
        new_info: new_mod,
        state_changed?: false,
        old_state_type: int_type(),
        new_state_type: int_type(),
        old_state_str: "Int",
        new_state_str: "Int"
      }

      diff = %Diff{
        name: "demo",
        old_vsn: "0.1.0",
        new_vsn: "0.2.0",
        upgraded_apps: [%AppDiff{app: :demo, old_vsn: "0.1.0", new_vsn: "0.2.0", modified_modules: [change]}]
      }

      assert {:ok, report} = MigrationVerifier.verify(diff)
      assert [%{module: :"Cure.Demo.Counter", status: :state_unchanged}] = report.modules
    end

    test "rejects with E124 when State type changes without a custom code_change or migrate" do
      old_mod = %ModuleInfo{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        state_type: int_type()
      }

      new_mod = %ModuleInfo{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        state_type: tuple_int_int(),
        code_change: %{arity: 3, is_default: true, state_param_type: tuple_int_int()}
      }

      change = %ModuleChange{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        old_info: old_mod,
        new_info: new_mod,
        state_changed?: true,
        old_state_type: int_type(),
        new_state_type: tuple_int_int(),
        old_state_str: "Int",
        new_state_str: "Tuple(Int, Int)",
        has_custom_code_change?: false,
        has_migrate?: false
      }

      diff = %Diff{
        name: "demo",
        old_vsn: "0.1.0",
        new_vsn: "0.2.0",
        upgraded_apps: [%AppDiff{app: :demo, old_vsn: "0.1.0", new_vsn: "0.2.0", modified_modules: [change]}]
      }

      assert {:error, [{:unmigrated_state, detail} = err]} = MigrationVerifier.verify(diff)
      assert detail.module == "Demo.Counter"
      diag = Operational.from_error(err)
      assert diag.code == "E124"
    end

    test "rejects with E124 when migration input type does not match previous State type" do
      old_mod = %ModuleInfo{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        state_type: int_type()
      }

      new_mod = %ModuleInfo{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        state_type: string_type(),
        migrate: %{arity: 1, old_state_type: string_type(), new_state_type: string_type(), body: nil}
      }

      change = %ModuleChange{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        old_info: old_mod,
        new_info: new_mod,
        state_changed?: true,
        old_state_type: int_type(),
        new_state_type: string_type(),
        old_state_str: "Int",
        new_state_str: "String",
        has_migrate?: true
      }

      diff = %Diff{
        name: "demo",
        old_vsn: "0.1.0",
        new_vsn: "0.2.0",
        upgraded_apps: [%AppDiff{app: :demo, old_vsn: "0.1.0", new_vsn: "0.2.0", modified_modules: [change]}]
      }

      assert {:error, [{:unmigrated_state, detail} = err]} = MigrationVerifier.verify(diff)
      assert detail.reason =~ "does not match previous state type"
      assert Operational.from_error(err).code == "E124"
    end

    test "accepts when State type changes with a compatible typed migrate/1" do
      old_mod = %ModuleInfo{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        state_type: int_type()
      }

      new_mod = %ModuleInfo{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        state_type: tuple_int_int(),
        migrate: %{arity: 1, old_state_type: int_type(), new_state_type: tuple_int_int(), body: nil}
      }

      change = %ModuleChange{
        module: :"Cure.Demo.Counter",
        cure_name: "Demo.Counter",
        kind: :actor,
        old_info: old_mod,
        new_info: new_mod,
        state_changed?: true,
        old_state_type: int_type(),
        new_state_type: tuple_int_int(),
        old_state_str: "Int",
        new_state_str: "Tuple(Int, Int)",
        has_migrate?: true
      }

      diff = %Diff{
        name: "demo",
        old_vsn: "0.1.0",
        new_vsn: "0.2.0",
        upgraded_apps: [%AppDiff{app: :demo, old_vsn: "0.1.0", new_vsn: "0.2.0", modified_modules: [change]}]
      }

      assert {:ok, report} = MigrationVerifier.verify(diff)
      assert [%{module: :"Cure.Demo.Counter", status: :migrated_typed}] = report.modules
    end
  end

  # -- 2. SMT Invariant Verification (E125) ----------------------------------

  describe "MigrationVerifier SMT invariant verification (E125)" do
    test "proves NonNegative -> Positive migration `old + 1` via Z3" do
      if Z3.z3_available?() do
        old_t = non_negative_type()
        new_t = positive_type()
        # migrate(old) = old + 1
        body =
          {:lam, :unrestricted, int_type(), {:app, {:app, {:global, :"Std.Builtin#int_add"}, {:var, 0}}, {:int_lit, 1}}}

        old_mod = %ModuleInfo{
          module: :"Cure.Demo.Balance",
          cure_name: "Demo.Balance",
          kind: :actor,
          state_type: old_t,
          state_refinements: Snapshot.extract_refinements(old_t)
        }

        new_mod = %ModuleInfo{
          module: :"Cure.Demo.Balance",
          cure_name: "Demo.Balance",
          kind: :actor,
          state_type: new_t,
          state_refinements: Snapshot.extract_refinements(new_t),
          migrate: %{arity: 1, old_state_type: old_t, new_state_type: new_t, body: body}
        }

        change = %ModuleChange{
          module: :"Cure.Demo.Balance",
          cure_name: "Demo.Balance",
          kind: :actor,
          old_info: old_mod,
          new_info: new_mod,
          state_changed?: true,
          old_state_type: old_t,
          new_state_type: new_t,
          has_migrate?: true
        }

        diff = %Diff{
          name: "demo",
          old_vsn: "0.1.0",
          new_vsn: "0.2.0",
          upgraded_apps: [%AppDiff{app: :demo, old_vsn: "0.1.0", new_vsn: "0.2.0", modified_modules: [change]}]
        }

        assert {:ok, report} = MigrationVerifier.verify(diff, strict_smt: true)
        assert [%{status: :migrated_smt_proven}] = report.modules
        assert [%{status: :unsat}] = report.smt_proofs
      end
    end

    test "proves Int -> Percentage clamping migration via Z3" do
      if Z3.z3_available?() do
        old_t = int_type()
        new_t = percentage_type()

        # if old < 0 then 0 else (if old > 100 then 100 else old)
        clamp =
          {:ite, {:app, {:app, {:global, :"Std.Builtin#int_lt"}, {:var, 0}}, {:int_lit, 0}}, {:int_lit, 0},
           {:ite, {:app, {:app, {:global, :"Std.Builtin#int_gt"}, {:var, 0}}, {:int_lit, 100}}, {:int_lit, 100},
            {:var, 0}}}

        body = {:lam, :unrestricted, int_type(), clamp}

        old_mod = %ModuleInfo{module: :"Cure.Demo.Pct", cure_name: "Demo.Pct", kind: :actor, state_type: old_t}

        new_mod = %ModuleInfo{
          module: :"Cure.Demo.Pct",
          cure_name: "Demo.Pct",
          kind: :actor,
          state_type: new_t,
          state_refinements: Snapshot.extract_refinements(new_t),
          migrate: %{arity: 1, old_state_type: old_t, new_state_type: new_t, body: body}
        }

        change = %ModuleChange{
          module: :"Cure.Demo.Pct",
          cure_name: "Demo.Pct",
          kind: :actor,
          old_info: old_mod,
          new_info: new_mod,
          state_changed?: true,
          old_state_type: old_t,
          new_state_type: new_t,
          has_migrate?: true
        }

        diff = %Diff{
          name: "demo",
          old_vsn: "0.1.0",
          new_vsn: "0.2.0",
          upgraded_apps: [%AppDiff{app: :demo, old_vsn: "0.1.0", new_vsn: "0.2.0", modified_modules: [change]}]
        }

        assert {:ok, report} = MigrationVerifier.verify(diff, strict_smt: true)
        assert [%{status: :migrated_smt_proven}] = report.modules
      end
    end

    test "rejects with E125 and counterexample when NonNegative -> Positive migration `old - 1` violates invariant" do
      if Z3.z3_available?() do
        old_t = non_negative_type()
        new_t = positive_type()
        # Buggy migration: old - 1 (fails when old = 0 -> new = -1, not > 0)
        body =
          {:lam, :unrestricted, int_type(), {:app, {:app, {:global, :"Std.Builtin#int_sub"}, {:var, 0}}, {:int_lit, 1}}}

        old_mod = %ModuleInfo{
          module: :"Cure.Demo.Balance",
          cure_name: "Demo.Balance",
          kind: :actor,
          state_type: old_t,
          state_refinements: Snapshot.extract_refinements(old_t)
        }

        new_mod = %ModuleInfo{
          module: :"Cure.Demo.Balance",
          cure_name: "Demo.Balance",
          kind: :actor,
          state_type: new_t,
          state_refinements: Snapshot.extract_refinements(new_t),
          migrate: %{arity: 1, old_state_type: old_t, new_state_type: new_t, body: body}
        }

        change = %ModuleChange{
          module: :"Cure.Demo.Balance",
          cure_name: "Demo.Balance",
          kind: :actor,
          old_info: old_mod,
          new_info: new_mod,
          state_changed?: true,
          old_state_type: old_t,
          new_state_type: new_t,
          has_migrate?: true
        }

        diff = %Diff{
          name: "demo",
          old_vsn: "0.1.0",
          new_vsn: "0.2.0",
          upgraded_apps: [%AppDiff{app: :demo, old_vsn: "0.1.0", new_vsn: "0.2.0", modified_modules: [change]}]
        }

        assert {:error, [{:migration_violates_invariant, detail} = err]} = MigrationVerifier.verify(diff)
        assert detail.module == "Demo.Balance"
        assert is_binary(detail.counterexample)
        assert detail.counterexample =~ "old_state"
        diag = Operational.from_error(err)
        assert diag.code == "E125"
      end
    end
  end

  # -- 3. Appup generation & topological ordering ----------------------------

  describe "Appup generation" do
    test "orders dependencies before dependents and generates valid upgrade/downgrade terms" do
      dep_change = %ModuleChange{
        module: :"Cure.Demo.Types",
        kind: :module,
        dependencies: []
      }

      actor_change = %ModuleChange{
        module: :"Cure.Demo.Worker",
        kind: :actor,
        state_changed?: true,
        has_custom_code_change?: true,
        dependencies: [:"Cure.Demo.Types"]
      }

      sup_change = %ModuleChange{
        module: :"Cure.Demo.Root",
        kind: :supervisor,
        dependencies: []
      }

      app_diff = %AppDiff{
        app: :demo,
        old_vsn: "0.1.0",
        new_vsn: "0.2.0",
        added_modules: [%ModuleInfo{module: :"Cure.Demo.NewHelper", kind: :module}],
        removed_modules: [%ModuleInfo{module: :"Cure.Demo.OldHelper", kind: :module}],
        modified_modules: [actor_change, dep_change, sup_change]
      }

      {new_vsn, [{old_vsn, up}], [{down_vsn, down}]} = Appup.generate(app_diff)
      assert new_vsn == ~c"0.2.0"
      assert old_vsn == ~c"0.1.0"
      assert down_vsn == ~c"0.1.0"

      # Added first, then topologically ordered modified modules, then removed
      assert {:add_module, :"Cure.Demo.NewHelper"} = hd(up)
      assert {:delete_module, :"Cure.Demo.OldHelper"} = List.last(up)

      types_idx = Enum.find_index(up, &match?({:load_module, :"Cure.Demo.Types"}, &1))

      worker_idx =
        Enum.find_index(up, &match?({:update, :"Cure.Demo.Worker", {:advanced, []}, [:"Cure.Demo.Types"]}, &1))

      sup_idx = Enum.find_index(up, &match?({:update, :"Cure.Demo.Root", :supervisor}, &1))

      assert is_integer(types_idx)
      assert is_integer(worker_idx)
      assert is_integer(sup_idx)
      assert types_idx < worker_idx

      # Downgrade reverses add/delete
      assert {:add_module, :"Cure.Demo.OldHelper"} = hd(down)
      assert {:delete_module, :"Cure.Demo.NewHelper"} = List.last(down)

      # Writes and consults cleanly
      dir = tmp_dir("appup")
      on_exit(fn -> File.rm_rf!(dir) end)
      assert {:ok, path, _term} = Appup.write(app_diff, dir)
      assert :ok = Appup.validate_file(path)
    end
  end

  # -- 4. End-to-end Cure.Release.upgrade + :systools.make_relup/4 -----------

  describe "end-to-end release upgrade with :systools.make_relup/4" do
    setup do
      dir = tmp_dir("e2e")
      on_exit(fn -> File.rm_rf!(dir) end)
      File.cd!(dir, fn -> :ok = Cure.Project.scaffold("demo", :app) end)
      {:ok, root: Path.join(dir, "demo")}
    end

    test "builds 0.1.0, bumps to 0.2.0, generates appup and real OTP relup", %{root: root} do
      # 1. Build release 0.1.0
      assert {:ok, project_v1} = Cure.Project.load(root)
      assert {:ok, rel_dir} = Cure.Release.build(project_v1, overwrite: true)
      assert File.regular?(Path.join(rel_dir, "releases/0.1.0/demo.rel"))

      # 2. Bump version to 0.2.0 and modify Demo module
      toml_path = Path.join(root, "Cure.toml")
      toml_v2 = toml_path |> File.read!() |> String.replace("0.1.0", "0.2.0")
      File.write!(toml_path, toml_v2)

      main_path = Path.join(root, "lib/main.cure")

      File.write!(main_path, """
      mod Demo
        fn hello() -> String = "Hello from v0.2.0!"
        fn main() -> String = hello()
      """)

      assert {:ok, project_v2} = Cure.Project.load(root)
      assert {:ok, ^rel_dir, upgrade_result} = Cure.Release.upgrade(project_v2, "0.1.0")

      assert upgrade_result.old_vsn == "0.1.0"
      assert upgrade_result.new_vsn == "0.2.0"

      # Both release versions coexist in the release directory
      assert File.regular?(Path.join(rel_dir, "releases/0.1.0/demo.rel"))
      assert File.regular?(Path.join(rel_dir, "releases/0.2.0/demo.rel"))

      # Valid .appup generated for :demo
      assert {:ok, {appup_path, {~c"0.2.0", [{~c"0.1.0", up_instrs}], [{~c"0.1.0", _down}]}}} =
               Map.fetch(upgrade_result.appups, :demo)

      assert File.regular?(appup_path)
      assert {:load_module, :"Cure.Demo"} in up_instrs

      # Valid OTP relup generated by :systools.make_relup/4
      assert File.regular?(upgrade_result.relup_path)

      assert {:ok, [{~c"0.2.0", [{~c"0.1.0", _, _}], [{~c"0.1.0", _, _}]}]} =
               :file.consult(String.to_charlist(upgrade_result.relup_path))

      # Summary renders cleanly
      summary = Upgrade.format_summary(upgrade_result)
      assert summary =~ "0.1.0 -> 0.2.0"
    end

    test "rejects same-version upgrade and missing previous version with E126", %{root: root} do
      assert {:ok, project} = Cure.Project.load(root)
      assert {:ok, _rel_dir} = Cure.Release.build(project, overwrite: true)

      # Same version 0.1.0 -> 0.1.0
      assert {:error, {:upgrade_relup_failed, _} = err1} = Cure.Release.upgrade(project, "0.1.0")
      assert Operational.from_error(err1).code == "E126"

      # Missing previous version 9.9.9
      assert {:error, {:upgrade_relup_failed, _} = err2} = Cure.Release.upgrade(project, "9.9.9")
      assert Operational.from_error(err2).code == "E126"
    end
  end

  # -- 5. Live in-VM hot code upgrade of a running GenServer -----------------

  describe "live in-VM hot code upgrade" do
    test "upgrades a live GenServer process without downtime and migrates its state" do
      dir = tmp_dir("live_hot")
      on_exit(fn -> File.rm_rf!(dir) end)

      v1_ebin = Path.join(dir, "v1")
      v2_ebin = Path.join(dir, "v2")
      File.mkdir_p!(v1_ebin)
      File.mkdir_p!(v2_ebin)

      mod = :"Cure.Test.LiveHotCounter_#{System.unique_integer([:positive])}"

      # Compile v1 BEAM: state is an integer count
      v1_src = """
      -module('#{mod}').
      -behaviour(gen_server).
      -export([init/1, handle_call/3, handle_cast/2, handle_info/2, terminate/2, code_change/3]).
      init(N) -> {ok, N}.
      handle_call(get, _From, State) -> {reply, {v1, State}, State}.
      handle_cast({add, N}, State) -> {noreply, State + N}.
      handle_info(_Msg, State) -> {noreply, State}.
      terminate(_Reason, _State) -> ok.
      code_change(_OldVsn, State, _Extra) -> {ok, State}.
      """

      # Compile v2 BEAM: state is {count, migrated} with code_change/3 migration
      v2_src = """
      -module('#{mod}').
      -behaviour(gen_server).
      -export([init/1, handle_call/3, handle_cast/2, handle_info/2, terminate/2, code_change/3]).
      init(N) -> {ok, {N, fresh}}.
      handle_call(get, _From, {Count, Tag} = State) -> {reply, {v2, Count, Tag}, State}.
      handle_cast({add, N}, {Count, Tag}) -> {noreply, {Count + N, Tag}}.
      handle_info(_Msg, State) -> {noreply, State}.
      terminate(_Reason, _State) -> ok.
      code_change(_OldVsn, OldCount, _Extra) when is_integer(OldCount) -> {ok, {OldCount, migrated}};
      code_change(_OldVsn, State, _Extra) -> {ok, State}.
      """

      compile_erl_to_ebin!(v1_src, mod, v1_ebin)
      compile_erl_to_ebin!(v2_src, mod, v2_ebin)

      # Load v1 and start live GenServer process
      v1_beam = Path.join(v1_ebin, "#{mod}.beam")
      {:module, ^mod} = :code.load_binary(mod, String.to_charlist(v1_beam), File.read!(v1_beam))

      {:ok, pid} = :gen_server.start(mod, 10, [])
      on_exit(fn -> if Process.alive?(pid), do: :gen_server.stop(pid) end)

      :gen_server.cast(pid, {:add, 32})
      assert {:v1, 42} = :gen_server.call(pid, :get)

      # Generate OTP appup instructions for the stateful upgrade
      app_diff = %AppDiff{
        app: :live_demo,
        old_vsn: "0.1.0",
        new_vsn: "0.2.0",
        modified_modules: [
          %ModuleChange{
            module: mod,
            kind: :actor,
            state_changed?: true,
            has_custom_code_change?: true,
            dependencies: []
          }
        ]
      }

      {~c"0.2.0", [{~c"0.1.0", up_instrs}], _down} = Appup.generate(app_diff)
      assert up_instrs == [{:update, mod, {:advanced, []}}]

      # Apply hot upgrade LIVE to the running PID
      assert :ok = Upgrade.apply_appup_live(up_instrs, v2_ebin, old_vsn: ~c"0.1.0", pids: [pid])

      # Same PID is still alive, state migrated in-place, v2 logic active!
      assert Process.alive?(pid)
      assert {:v2, 42, :migrated} = :gen_server.call(pid, :get)
      :gen_server.cast(pid, {:add, 8})
      assert {:v2, 50, :migrated} = :gen_server.call(pid, :get)

      # Clean up dynamically loaded test module
      :gen_server.stop(pid)
      :code.purge(mod)
      :code.delete(mod)
    end
  end

  defp compile_erl_to_ebin!(src, mod, ebin_dir) do
    erl_path = Path.join(ebin_dir, "#{mod}.erl")
    File.write!(erl_path, src)

    case :compile.file(String.to_charlist(erl_path), [
           {:outdir, String.to_charlist(ebin_dir)},
           :return_errors
         ]) do
      {:ok, ^mod} -> :ok
      other -> raise "Failed to compile test Erlang module #{mod}: #{inspect(other)}"
    end
  end
end
