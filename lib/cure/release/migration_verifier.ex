defmodule Cure.Release.MigrationVerifier do
  @moduledoc """
  Verifies typed state migrations for hot code upgrades.

  For every modified stateful module (`:actor` or `:fsm`) in a `Cure.Release.Diff`:

    1. **Unmigrated state check (`E124`)**: if `State` changed between releases,
       the module must provide a non-default `code_change` handler or a `migrate`
       function whose input type is compatible with the previous release's `State`.
    2. **SMT invariant preservation (`E125`)**: when the new `State` type carries
       refinement predicates (e.g. `{x: Int | x >= 0}` or `{p: Int | p >= 0 and p <= 100}`),
       the verifier translates the old-state assumptions, the migration body, and
       the negated new-state invariant into SMT-LIB2 and checks satisfiability with
       Z3 via `Cure.SMT.Process`.
       - `:unsat` proves that *every* valid old state migrates to a valid new state.
       - `:sat` extracts a concrete counterexample and rejects the upgrade with `E125`.
  """

  alias Cure.Release.Diff
  alias Cure.Release.Diff.{AppDiff, ModuleChange}
  alias Cure.Release.Snapshot
  alias Cure.SMT.Process, as: Z3

  @smt_timeout 5_000

  @type module_report :: %{
          module: module(),
          cure_name: String.t() | nil,
          status: :state_unchanged | :migrated_typed | :migrated_smt_proven | :migrated_smt_unverified,
          old_state: String.t() | nil,
          new_state: String.t() | nil,
          smt_results: [map()]
        }

  @type verification_report :: %{
          modules: [module_report()],
          warnings: [map()],
          smt_proofs: [map()]
        }

  @doc """
  Verify all state migrations in `diff`.

  Returns `{:ok, report}` when all stateful modules pass verification, or
  `{:error, errors}` where `errors` is a non-empty list of diagnostic tuples
  (`{:unmigrated_state, map()}` / `{:migration_violates_invariant, map()}`).

  Options:
    * `:strict_smt` -- when `true`, reject upgrades if an SMT invariant cannot
      be proven (e.g. Z3 unavailable or expression outside the linear fragment).
      Defaults to `false`.
    * `:smt_timeout` -- Z3 query timeout in milliseconds (default: `5_000`).
  """
  @spec verify(Diff.t(), keyword()) :: {:ok, verification_report()} | {:error, [term()]}
  def verify(%Diff{} = diff, opts \\ []) do
    {modules, warnings, proofs, errors} =
      Enum.reduce(diff.upgraded_apps, {[], [], [], []}, fn %AppDiff{} = app_diff, acc ->
        Enum.reduce(app_diff.modified_modules, acc, fn %ModuleChange{} = change, {mods, warns, prfs, errs} ->
          if stateful_kind?(change.kind) do
            case verify_module_change(change, opts) do
              {:ok, mod_report, mod_warns, mod_proofs} ->
                {[mod_report | mods], warns ++ mod_warns, prfs ++ mod_proofs, errs}

              {:error, mod_errors} ->
                {mods, warns, prfs, errs ++ mod_errors}
            end
          else
            {mods, warns, prfs, errs}
          end
        end)
      end)

    case errors do
      [] ->
        {:ok,
         %{
           modules: Enum.reverse(modules),
           warnings: warnings,
           smt_proofs: proofs
         }}

      _ ->
        {:error, errors}
    end
  end

  @doc """
  Verify a single `ModuleChange`. Exported for direct unit testing and tooling.
  """
  @spec verify_module_change(ModuleChange.t(), keyword()) ::
          {:ok, module_report(), [map()], [map()]} | {:error, [term()]}
  def verify_module_change(%ModuleChange{state_changed?: false} = change, _opts) do
    {:ok,
     %{
       module: change.module,
       cure_name: change.cure_name,
       status: :state_unchanged,
       old_state: change.old_state_str,
       new_state: change.new_state_str,
       smt_results: []
     }, [], []}
  end

  def verify_module_change(%ModuleChange{state_changed?: true} = change, opts) do
    mod_label = change.cure_name || Atom.to_string(change.module)
    old_str = change.old_state_str || Snapshot.format_type(change.old_state_type) || "unknown"
    new_str = change.new_state_str || Snapshot.format_type(change.new_state_type) || "unknown"

    with :ok <- check_migration_present(change, mod_label, old_str, new_str),
         :ok <- check_migration_signature(change, mod_label, old_str, new_str),
         {:ok, smt_status, smt_results, warnings, proofs} <-
           verify_invariants(change, mod_label, opts) do
      {:ok,
       %{
         module: change.module,
         cure_name: change.cure_name,
         status: smt_status,
         old_state: old_str,
         new_state: new_str,
         smt_results: smt_results
       }, warnings, proofs}
    end
  end

  # -- Step 1: Presence check (E124) -----------------------------------------

  defp check_migration_present(%ModuleChange{} = change, mod_label, old_str, new_str) do
    if change.has_custom_code_change? or change.has_migrate? do
      :ok
    else
      {:error,
       [
         {:unmigrated_state,
          %{
            module: mod_label,
            beam_module: change.module,
            old_state: old_str,
            new_state: new_str,
            reason: "no custom `code_change` or `migrate` handler was provided"
          }}
       ]}
    end
  end

  # -- Step 2: Input type compatibility check (E124) -------------------------

  defp check_migration_signature(%ModuleChange{} = change, mod_label, old_str, new_str) do
    input_type = migration_input_type(change)

    cond do
      is_nil(input_type) ->
        :ok

      polymorphic_or_dynamic?(input_type) ->
        :ok

      types_compatible?(input_type, change.old_state_type) ->
        :ok

      true ->
        actual_str = Snapshot.format_type(input_type) || inspect(input_type)

        {:error,
         [
           {:unmigrated_state,
            %{
              module: mod_label,
              beam_module: change.module,
              old_state: old_str,
              new_state: new_str,
              actual_input: actual_str,
              reason: "migration input type `#{actual_str}` does not match previous state type `#{old_str}`"
            }}
         ]}
    end
  end

  defp migration_input_type(%ModuleChange{new_info: new_info}) do
    cond do
      is_map(new_info.migrate) and Map.has_key?(new_info.migrate, :old_state_type) ->
        new_info.migrate.old_state_type

      is_map(new_info.code_change) and Map.has_key?(new_info.code_change, :state_param_type) ->
        new_info.code_change.state_param_type

      true ->
        nil
    end
  end

  defp polymorphic_or_dynamic?({:var, _}), do: true
  defp polymorphic_or_dynamic?({:data, :"Std.Beam#BeamTerm", _, _}), do: true
  defp polymorphic_or_dynamic?({:data, :"Std.Dynamic#Dynamic", _, _}), do: true
  defp polymorphic_or_dynamic?(:any), do: true
  defp polymorphic_or_dynamic?(_), do: false

  defp types_compatible?(t, t), do: true

  defp types_compatible?(input, old_state) do
    unwrap_refinement_base(input) == unwrap_refinement_base(old_state)
  end

  defp unwrap_refinement_base(
         {:data, :"Std.Sigma#Sigma", [_l1, _l2, base, {:lam, _, _, {:data, is_true, [], [_]}}], []}
       )
       when is_true in [:"Std.Proof.IntMath#IsTrue", :"Std.Proof.Math#IsTrue", :IsTrue],
       do: base

  defp unwrap_refinement_base(other), do: other

  # -- Step 3: SMT Invariant Verification (E125) -----------------------------

  defp verify_invariants(%ModuleChange{} = change, mod_label, opts) do
    new_refs = change.new_info.state_refinements || []

    if new_refs == [] do
      {:ok, :migrated_typed, [], [], []}
    else
      old_refs = change.old_info.state_refinements || []
      migration_body = migration_body(change)
      strict_smt? = Keyword.get(opts, :strict_smt, false)
      timeout = Keyword.get(opts, :smt_timeout, @smt_timeout)

      check_all_refinements(mod_label, old_refs, new_refs, migration_body, strict_smt?, timeout)
    end
  end

  defp migration_body(%ModuleChange{new_info: new_info}) do
    cond do
      is_map(new_info.migrate) and not is_nil(Map.get(new_info.migrate, :body)) ->
        {:migrate, new_info.migrate.body}

      is_map(new_info.code_change) and not is_nil(Map.get(new_info.code_change, :body)) ->
        {:code_change, new_info.code_change.body}

      true ->
        nil
    end
  end

  defp check_all_refinements(mod_label, old_refs, new_refs, migration_body, strict_smt?, timeout) do
    results =
      Enum.map(new_refs, fn ref ->
        verify_single_refinement(mod_label, old_refs, ref, migration_body, timeout)
      end)

    errors =
      Enum.flat_map(results, fn
        {:violated, detail} ->
          [{:migration_violates_invariant, detail}]

        {:unverified, detail} when strict_smt? ->
          [{:migration_violates_invariant, detail}]

        _ ->
          []
      end)

    if errors != [] do
      {:error, errors}
    else
      warnings =
        Enum.flat_map(results, fn
          {:unverified, detail} -> [detail]
          _ -> []
        end)

      proofs =
        Enum.flat_map(results, fn
          {:proven, proof} -> [proof]
          _ -> []
        end)

      status =
        cond do
          warnings != [] -> :migrated_smt_unverified
          proofs != [] -> :migrated_smt_proven
          true -> :migrated_typed
        end

      {:ok, status, Enum.map(results, &elem(&1, 1)), warnings, proofs}
    end
  end

  @doc """
  Verify a single refinement obligation against old-state assumptions and a
  migration body using Z3.
  """
  @spec verify_single_refinement(String.t(), [map()], map(), term(), pos_integer()) ::
          {:proven, map()} | {:violated, map()} | {:unverified, map()}
  def verify_single_refinement(mod_label, old_refs, new_ref, migration_body, timeout \\ @smt_timeout) do
    invariant_desc = new_ref[:description] || Snapshot.format_predicate(new_ref[:predicate])

    cond do
      is_nil(migration_body) ->
        {:unverified,
         %{
           module: mod_label,
           invariant: invariant_desc,
           reason: :migration_body_unavailable
         }}

      not Z3.z3_available?() ->
        {:unverified,
         %{
           module: mod_label,
           invariant: invariant_desc,
           reason: :z3_unavailable
         }}

      true ->
        case build_smt_query(old_refs, new_ref, migration_body) do
          {:ok, query} ->
            run_z3_check(mod_label, invariant_desc, query, timeout)

          {:error, reason} ->
            {:unverified,
             %{
               module: mod_label,
               invariant: invariant_desc,
               reason: reason
             }}
        end
    end
  end

  # -- SMT-LIB2 translation --------------------------------------------------

  @doc false
  @spec build_smt_query([map()], map(), term()) :: {:ok, String.t()} | {:error, term()}
  def build_smt_query(old_refs, new_ref, migration_body) do
    with {:ok, state_expr} <- extract_migrated_state_expr(migration_body, new_ref[:path] || :self),
         {:ok, smt_migrated} <- expr_to_smt(state_expr, "old_state"),
         {:ok, smt_new_pred} <- pred_to_smt(new_ref[:predicate], "new_state") do
      old_assertions =
        old_refs
        |> Enum.flat_map(fn ref ->
          case pred_to_smt(ref[:predicate], "old_state") do
            {:ok, smt_old} -> ["(assert #{smt_old})"]
            _ -> []
          end
        end)

      lines =
        [
          "(set-logic ALL)",
          "(declare-const old_state Int)",
          "(declare-const new_state Int)"
        ] ++
          old_assertions ++
          [
            "(assert (= new_state #{smt_migrated}))",
            "(assert (not #{smt_new_pred}))",
            "(check-sat)"
          ]

      {:ok, Enum.join(lines, "\n")}
    end
  end

  defp extract_migrated_state_expr({:migrate, body}, path) do
    body
    |> unwrap_lambda(1)
    |> unwrap_sigma_value()
    |> project_path(path)
  end

  defp extract_migrated_state_expr({:code_change, body}, path) do
    body
    |> unwrap_lambda(3)
    |> unwrap_ok_tuple()
    |> unwrap_sigma_value()
    |> project_path(path)
  end

  defp extract_migrated_state_expr(raw_expr, path) do
    raw_expr
    |> unwrap_sigma_value()
    |> project_path(path)
  end

  defp unwrap_lambda({:lam, _, _, inner}, n) when n > 1, do: unwrap_lambda(inner, n - 1)
  defp unwrap_lambda({:lam, _, _, inner}, 1), do: inner
  defp unwrap_lambda(other, _n), do: other

  defp unwrap_ok_tuple({:tuple, [{:atom_lit, :ok}, state_expr]}), do: state_expr
  defp unwrap_ok_tuple({:tuple, [{:lit, :ok}, state_expr]}), do: state_expr
  defp unwrap_ok_tuple({:ok, state_expr}), do: state_expr
  defp unwrap_ok_tuple(other), do: other

  # A refinement value `%[val, proof]` or `refine(val, proof)` carries the
  # underlying runtime value in its first slot.
  defp unwrap_sigma_value({:tuple, [val, _proof]}), do: val
  defp unwrap_sigma_value({:app, {:app, {:global, :"Std.Refine#refine"}, val}, _proof}), do: val
  defp unwrap_sigma_value(other), do: other

  defp project_path(expr, :self), do: {:ok, expr}

  defp project_path({:tuple, elems}, {:tuple_elem, idx}) when is_list(elems) and idx >= 1 do
    case Enum.at(elems, idx - 1) do
      nil -> {:error, {:tuple_index_out_of_bounds, idx}}
      elem -> {:ok, unwrap_sigma_value(elem)}
    end
  end

  defp project_path({:record, fields}, {:field, name}) when is_list(fields) do
    case List.keyfind(fields, name, 0) do
      {^name, val} -> {:ok, unwrap_sigma_value(val)}
      nil -> {:error, {:missing_record_field, name}}
    end
  end

  defp project_path(_expr, path), do: {:error, {:untranslatable_projection, path}}

  # Translate a Core arithmetic/conditional expression into SMT-LIB2.
  defp expr_to_smt({:int_lit, n}, _var) when is_integer(n) and n >= 0, do: {:ok, Integer.to_string(n)}
  defp expr_to_smt({:int_lit, n}, _var) when is_integer(n), do: {:ok, "(- #{Integer.to_string(-n)})"}
  defp expr_to_smt(n, _var) when is_integer(n) and n >= 0, do: {:ok, Integer.to_string(n)}
  defp expr_to_smt(n, _var) when is_integer(n), do: {:ok, "(- #{Integer.to_string(-n)})"}
  defp expr_to_smt({:var, _}, var), do: {:ok, var}
  defp expr_to_smt(:old_state, var), do: {:ok, var}

  defp expr_to_smt({:app, {:global, :"Std.Builtin#int_neg"}, arg}, var) do
    with {:ok, s} <- expr_to_smt(arg, var), do: {:ok, "(- #{s})"}
  end

  defp expr_to_smt({:app, {:app, {:global, op}, lhs}, rhs}, var) do
    smt_op =
      case op do
        :"Std.Builtin#int_add" -> "+"
        :"Std.Builtin#int_sub" -> "-"
        :"Std.Builtin#int_mul" -> "*"
        :"Std.Builtin#int_div" -> "div"
        :"Std.Builtin#int_rem" -> "mod"
        :add -> "+"
        :sub -> "-"
        :mul -> "*"
        _ -> nil
      end

    if smt_op do
      with {:ok, l} <- expr_to_smt(lhs, var),
           {:ok, r} <- expr_to_smt(rhs, var) do
        {:ok, "(#{smt_op} #{l} #{r})"}
      end
    else
      {:error, {:untranslatable_expr, op}}
    end
  end

  defp expr_to_smt({:ite, cond_expr, then_expr, else_expr}, var) do
    with {:ok, c} <- pred_to_smt(cond_expr, var),
         {:ok, t} <- expr_to_smt(then_expr, var),
         {:ok, e} <- expr_to_smt(else_expr, var) do
      {:ok, "(ite #{c} #{t} #{e})"}
    end
  end

  defp expr_to_smt({:case, scrutinee, arms}, var) when is_list(arms) do
    # Boolean if/pickup lowers to case on True/False
    case match_bool_case(arms) do
      {:ok, then_expr, else_expr} ->
        expr_to_smt({:ite, scrutinee, then_expr, else_expr}, var)

      :error ->
        {:error, :untranslatable_case}
    end
  end

  defp expr_to_smt(other, _var), do: {:error, {:untranslatable_expr, other}}

  # Translate a Core boolean predicate into SMT-LIB2.
  defp pred_to_smt({:ctor, :"Std.Bool#True", _, _}, _var), do: {:ok, "true"}
  defp pred_to_smt({:ctor, :"Std.Bool#False", _, _}, _var), do: {:ok, "false"}
  defp pred_to_smt(true, _var), do: {:ok, "true"}
  defp pred_to_smt(false, _var), do: {:ok, "false"}

  defp pred_to_smt({:app, {:global, :"Std.Bool#not"}, arg}, var) do
    with {:ok, s} <- pred_to_smt(arg, var), do: {:ok, "(not #{s})"}
  end

  defp pred_to_smt({:app, {:app, {:global, op}, lhs}, rhs}, var)
       when op in [:"Std.Bool#and", :"Std.Bool#or", :and, :or] do
    smt_op = if op in [:"Std.Bool#and", :and], do: "and", else: "or"

    with {:ok, l} <- pred_to_smt(lhs, var),
         {:ok, r} <- pred_to_smt(rhs, var) do
      {:ok, "(#{smt_op} #{l} #{r})"}
    end
  end

  defp pred_to_smt({:app, {:app, {:global, op}, lhs}, rhs}, var) do
    smt_op =
      case op do
        :"Std.Builtin#int_ge" -> ">="
        :"Std.Builtin#int_gt" -> ">"
        :"Std.Builtin#int_le" -> "<="
        :"Std.Builtin#int_lt" -> "<"
        :"Std.Builtin#int_eq" -> "="
        :"Std.Builtin#int_ne" -> "distinct"
        :ge -> ">="
        :gt -> ">"
        :le -> "<="
        :lt -> "<"
        :eq -> "="
        :ne -> "distinct"
        _ -> nil
      end

    if smt_op do
      with {:ok, l} <- expr_to_smt(lhs, var),
           {:ok, r} <- expr_to_smt(rhs, var) do
        {:ok, "(#{smt_op} #{l} #{r})"}
      end
    else
      {:error, {:untranslatable_predicate, op}}
    end
  end

  defp pred_to_smt(other, _var), do: {:error, {:untranslatable_predicate, other}}

  defp match_bool_case(arms) do
    true_arm =
      Enum.find_value(arms, fn
        {:"Std.Bool#True", _, body} -> body
        {:True, _, body} -> body
        {true, body} -> body
        _ -> nil
      end)

    false_arm =
      Enum.find_value(arms, fn
        {:"Std.Bool#False", _, body} -> body
        {:False, _, body} -> body
        {false, body} -> body
        {:_, _, body} -> body
        _ -> nil
      end)

    if true_arm != nil and false_arm != nil do
      {:ok, true_arm, false_arm}
    else
      :error
    end
  end

  # -- Isolated Z3 invocation ------------------------------------------------

  defp run_z3_check(mod_label, invariant_desc, query, timeout) do
    parent = self()
    ref = make_ref()

    pid =
      spawn(fn ->
        Process.flag(:trap_exit, true)

        result =
          case Z3.start_link(timeout: timeout) do
            {:ok, solver} ->
              try do
                case Z3.query(solver, query) do
                  {:unsat, _} ->
                    {:proven,
                     %{
                       module: mod_label,
                       invariant: invariant_desc,
                       status: :unsat,
                       query: query
                     }}

                  {:sat, _} ->
                    ce = fetch_counterexample(solver)

                    {:violated,
                     %{
                       module: mod_label,
                       invariant: invariant_desc,
                       counterexample: ce,
                       query: query
                     }}

                  {:unknown, _} ->
                    {:unverified, %{module: mod_label, invariant: invariant_desc, reason: :smt_unknown}}

                  {:error, reason} ->
                    {:unverified, %{module: mod_label, invariant: invariant_desc, reason: reason}}
                end
              after
                try do
                  Z3.stop(solver)
                catch
                  :exit, _ -> :ok
                end
              end

            {:error, reason} ->
              {:unverified, %{module: mod_label, invariant: invariant_desc, reason: reason}}
          end

        send(parent, {ref, result})
      end)

    monitor = Process.monitor(pid)

    receive do
      {^ref, result} ->
        Process.demonitor(monitor, [:flush])
        result

      {:DOWN, ^monitor, :process, ^pid, _reason} ->
        {:unverified, %{module: mod_label, invariant: invariant_desc, reason: :solver_crashed}}
    after
      timeout + 1_000 ->
        Process.exit(pid, :kill)
        Process.demonitor(monitor, [:flush])
        {:unverified, %{module: mod_label, invariant: invariant_desc, reason: :timeout}}
    end
  end

  defp fetch_counterexample(solver) do
    case Z3.query(solver, "(get-value (old_state new_state))") do
      {_, output} when is_binary(output) ->
        output
        |> String.replace("\n", " ")
        |> String.replace(~r/\s+/, " ")
        |> String.trim()

      _ ->
        nil
    end
  end

  defp stateful_kind?(kind), do: kind in [:actor, :fsm]
end
