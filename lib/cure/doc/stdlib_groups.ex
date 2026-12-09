defmodule Cure.Doc.StdlibGroups do
  @moduledoc """
  Canonical curated grouping of the Cure standard library modules.

  Shared by both `mix cure.docs.stdlib` (ExDoc) and `CureSite.Stdlib`
  (`https://cure-lang.org/stdlib`) so the left-hand sidebar stays identical
  across both surfaces.

  The `Trusted (unproved)` group is the second-level standard library: modules
  that are deliberately NOT kernel-checked, but annotated and audited. Its
  label says so on every surface, because a reader who assumes `Cure.*` implies
  `proved` would be misled by a module that is not. See `docs/TRUSTED.md`.
  """

  @groups [
    {"Core & Type System",
     [
       "Std.Core",
       "Std.Decision",
       "Std.Dynamic",
       "Std.Literal",
       "Std.Match",
       "Std.Optic",
       "Std.Refine",
       "Std.Sigma",
       "Std.Telescope"
     ]},
    {"Primitive Types",
     [
       "Std.Atom",
       "Std.Binary",
       "Std.Bool",
       "Std.Char",
       "Std.String",
       "Std.Tuple",
       "Std.Unit"
     ]},
    {"Numeric & Math",
     [
       "Std.Arithmetic",
       "Std.Arithmetic.Int",
       "Std.Bounded",
       "Std.Decimal",
       "Std.Float",
       "Std.Int",
       "Std.Math",
       "Std.Measurements",
       "Std.Nat"
     ]},
    {"Collections & Iteration",
     [
       "Std.Data.Suffix",
       "Std.Iter",
       "Std.List",
       "Std.Map",
       "Std.NonEmpty",
       "Std.Set",
       "Std.Vector"
     ]},
    {"Protocols & Abstractions",
     [
       "Std.Comparable",
       "Std.Equatable",
       "Std.Equivalent",
       "Std.Functor",
       "Std.Monad",
       "Std.Operators",
       "Std.Semigroup",
       "Std.Show"
     ]},
    {"Control & Error Handling",
     [
       "Std.Option",
       "Std.Result"
     ]},
    {"Concurrency & OTP",
     [
       "Std.Actor",
       "Std.ActorBehavior",
       "Std.App",
       "Std.Beam",
       "Std.CRDT",
       "Std.ExitReason",
       "Std.Fsm",
       "Std.Otp",
       "Std.Otp.Raw",
       "Std.Process",
       "Std.Supervisor"
     ]},
    {"System & I/O",
     [
       "Std.Io",
       "Std.Json",
       "Std.System",
       "Std.Time"
     ]},
    {"Trusted (unproved)",
     [
       "Trusted.Beam",
       "Trusted.Env",
       "Trusted.Error",
       "Trusted.File",
       "Trusted.Probe",
       "Trusted.Random",
       "Trusted.Time"
     ]},
    {"Syntax & Metaprogramming",
     [
       "Std.CodeGen",
       "Std.Syntax",
       "Std.Syntax.Raw"
     ]},
    {"Proofs & Formal Verification",
     [
       "Std.CRDT.Proof",
       "Std.Proof",
       "Std.Proof.BooleanReflection",
       "Std.ProofDirectedExtraction",
       "Std.Proof.IntDiscrete",
       "Std.Proof.IntMath",
       "Std.Proof.IntOrder",
       "Std.Proof.LinearArithmetic",
       "Std.Proof.LinearArithmetic.Reflection",
       "Std.Proof.LinearArithmetic.Semantics",
       "Std.Proof.Math",
       "Std.Proof.WellFounded",
       "Std.Tactic"
     ]},
    {"Regular Expressions",
     [
       "Std.Regex",
       "Std.Regex.Core",
       "Std.Regex.Language",
       "Std.Regex.Proof",
       "Std.Regex.Runtime",
       "Std.Regex.Syntax",
       "Std.Regex.Syntax.Class",
       "Std.Regex.Syntax.Emitter",
       "Std.Regex.Syntax.Flags",
       "Std.Regex.Syntax.Model",
       "Std.Regex.Syntax.Parser"
     ]},
    {"Testing & Quality",
     [
       "Std.Gen",
       "Std.Test"
     ]}
  ]

  @doc """
  Return the ordered list of `{group_name, [module_name]}` pairs.
  """
  @spec groups() :: [{String.t(), [String.t()]}]
  def groups, do: @groups

  @doc """
  Return the grouping in ExDoc's `groups_for_modules` keyword-list shape,
  keyed by the compiled BEAM module atoms (`:"Cure.Std.*"`).
  """
  @spec ex_doc_groups() :: [{atom(), [module()]}]
  def ex_doc_groups do
    Enum.map(@groups, fn {group_name, mods} ->
      {String.to_atom(group_name), Enum.map(mods, &String.to_atom("Cure." <> &1))}
    end)
  end
end
