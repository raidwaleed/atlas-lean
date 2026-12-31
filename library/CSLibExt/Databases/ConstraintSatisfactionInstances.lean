/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Hypergraph.Basic

/-!
# Constraint satisfaction instances and their hypergraphs

A constraint satisfaction instance is a triple `(V, D, C)` of a finite set `V` of variables, a
finite domain `D` and a finite set `C` of constraints, such that every variable occurs in the scope
of some constraint. A constraint consists of an ordered scope of `k ≥ 1` variables in `V` and a
finite set of listed `k`-tuples over `D`. Variables and domain values are natural numbers.

## Main definitions

* `InstanceData` holds a triple `(V, D, C)`, and `WellFormed` states the conditions that make it an
  instance.
* `IsSolution` says that an assignment is a solution.
* `constraintSize` and `instanceSize` are the sizes of a constraint and of a triple.
* `hypergraph` is the hypergraph of an instance: its vertices are the variables, and each
  constraint gives the hyperedge of the variables in its scope.
* `Csp` is the constraint satisfaction problem restricted to a class of hypergraphs.
* `constraintSatisfactionInstance` is the predicate `WellFormed` together with the clauses that
  define the notions above. Its docstring credits the source.
-/

@[expose] public section

namespace Cslib.Databases.ConstraintSatisfaction

open Cslib.Databases.ConjunctiveQueries

/-- A constraint: its scope, which is the ordered list of its variables, and its relation, which
is the finite set of its listed tuples. Variables and domain values are natural numbers. The type
puts no condition on the scope or on the tuples; `WellFormed` states the conditions. -/
abbrev Constraint := List ℕ × Finset (List ℕ)

/-- The data `(V, D, C)` of a constraint satisfaction instance: a finite set of variables, a finite
set of domain values and a finite set of constraints. The type puts no condition on them;
`WellFormed` states the conditions. -/
structure InstanceData where
  /-- The finite set `V` of variables. -/
  vars : Finset ℕ
  /-- The finite set `D` of domain values. -/
  domain : Finset ℕ
  /-- The finite set `C` of constraints. -/
  constraints : Finset Constraint

/-- The conditions that make the data `(V, D, C)` a constraint satisfaction instance: the scope of
every constraint has length at least one and all its variables in `V`; every listed tuple has the
length of the scope and all its entries in `D`; and every variable in `V` occurs in the scope of
some constraint. -/
def WellFormed (I : InstanceData) : Prop :=
  (∀ c ∈ I.constraints,
    1 ≤ c.1.length ∧ (∀ v ∈ c.1, v ∈ I.vars) ∧
      ∀ row ∈ c.2, row.length = c.1.length ∧ ∀ d ∈ row, d ∈ I.domain) ∧
    ∀ v ∈ I.vars, ∃ c ∈ I.constraints, v ∈ c.1

/-- The assignment `α` is a solution of `(V, D, C)`: it sends every variable in `V` to a value in
`D`, and it sends the ordered scope of every constraint to one of the constraint's listed
tuples. -/
def IsSolution (I : InstanceData) (α : Assign) : Prop :=
  (∀ v ∈ I.vars, α v ∈ I.domain) ∧
    ∀ c ∈ I.constraints, c.1.map α ∈ c.2

/-- The size `k + k * |R|` of a constraint whose scope has length `k` and whose relation `R` lists
`|R|` tuples. -/
def constraintSize (c : Constraint) : ℕ :=
  c.1.length + c.1.length * c.2.card

/-- The size `|V| + |D| + ∑ c ∈ C, constraintSize c` of the data `(V, D, C)`. -/
def instanceSize (I : InstanceData) : ℕ :=
  I.vars.card + I.domain.card + ∑ c ∈ I.constraints, constraintSize c

/-- The hyperedges of `(V, D, C)`: for each constraint, the set of the variables in its scope.
Constraints whose scopes have the same variables give the same hyperedge. -/
def hyperedges (I : InstanceData) : Set (Set ℕ) :=
  {e | ∃ c ∈ I.constraints, e = {v | v ∈ c.1}}

/-- For well-formed data `I` (`hI`), every hyperedge `e` of `I` (`he`) is a subset of the variables
of `I`. -/
theorem hyperedge_subset_variables (I : InstanceData) (hI : WellFormed I)
    {e : Set ℕ} (he : e ∈ hyperedges I) : e ⊆ (I.vars : Set ℕ) := by
  obtain ⟨c, hc, rfl⟩ := he
  intro v hv
  exact (hI.1 c hc).2.1 v hv

/-- The hypergraph of well-formed data `I` (`hI`): its vertices are the variables of `I`, and its
edges are the hyperedges of `I`. -/
def hypergraph (I : InstanceData) (hI : WellFormed I) : Hypergraph ℕ where
  vertexSet := I.vars
  edgeSet := hyperedges I
  subset_vertexSet_of_mem_edgeSet' := @hyperedge_subset_variables I hI

/-- The inputs of `Csp ℋ`: the well-formed data whose hypergraph belongs to the class `ℋ`. -/
abbrev RestrictedInstance (ℋ : Set (Hypergraph ℕ)) :=
  {I : {I : InstanceData // WellFormed I} // hypergraph I.val I.property ∈ ℋ}

/-- The question of the constraint satisfaction problem restricted to a class `ℋ` of hypergraphs,
as a proposition: the instance `I`, whose hypergraph belongs to `ℋ`, has a solution. -/
def Csp (ℋ : Set (Hypergraph ℕ)) (I : RestrictedInstance ℋ) : Prop :=
  ∃ α : Assign, IsSolution I.val.val α

/-- **Constraint satisfaction instances and their hypergraphs.** This specification carries
the instance predicate together with the defining clauses for solutions, both sizes, the
associated hypergraph, and the restricted constraint satisfaction problem.

An instance is exactly a triple `I = (V, D, C)` of finite sets of variables, domain values,
and explicitly listed constraints. Variables and values are labeled by natural numbers.
Each constraint has an ordered scope of length `k ≥ 1` in `V` and a finite relation consisting
of lists of length `k` in `D`; scope variables may repeat. Every variable occurs in some
constraint scope.

`IsSolution I α` means that the assignment takes values in `D` on `V` and sends every
ordered scope to a listed relation tuple. For well-formed instances, total assignments `α` with
`α v ∈ D` for every `v ∈ V` restrict to maps `V → D`, and every such map extends by zero.
Values outside `V` do not affect satisfaction.
The size of a constraint is `k + k * |R|`, and the instance size is
`|V| + |D| + ∑ c ∈ C, constraintSize c`.
The associated Mathlib hypergraph has vertex set `V` and edge set
`{{v | v ∈ scope(c)} | c ∈ C}`, forgetting scope order and repetitions only here.
For a class `ℋ`, `Csp ℋ` asks whether an instance has a solution, with the restriction
`hypergraph I ∈ ℋ` carried by its input type; no decidability assumption on `ℋ` is made.

Source: M. Grohe and D. Marx, "Constraint solving via fractional edge covers",
ACM Transactions on Algorithms 11(1) (2014), Article 4,
<https://arxiv.org/abs/1711.04506>, Sections 2.1–2.2. -/
def constraintSatisfactionInstance :
    {IsInstance : InstanceData → Prop //
      (∀ I : InstanceData,
        IsInstance I ↔
          (∀ c ∈ I.constraints,
            1 ≤ c.1.length ∧ (∀ v ∈ c.1, v ∈ I.vars) ∧
              ∀ row ∈ c.2, row.length = c.1.length ∧ ∀ d ∈ row, d ∈ I.domain) ∧
            ∀ v ∈ I.vars, ∃ c ∈ I.constraints, v ∈ c.1) ∧
      (∀ (I : InstanceData) (α : Assign),
        IsSolution I α ↔
          (∀ v ∈ I.vars, α v ∈ I.domain) ∧
            ∀ c ∈ I.constraints, c.1.map α ∈ c.2) ∧
      (∀ c : Constraint,
        constraintSize c = c.1.length + c.1.length * c.2.card) ∧
      (∀ I : InstanceData,
        instanceSize I = I.vars.card + I.domain.card +
          ∑ c ∈ I.constraints, constraintSize c) ∧
      (∀ (I : InstanceData) (hI : WellFormed I),
        (hypergraph I hI).vertexSet = (I.vars : Set ℕ) ∧
          (hypergraph I hI).edgeSet =
            {e | ∃ c ∈ I.constraints, e = {v | v ∈ c.1}}) ∧
      (∀ (ℋ : Set (Hypergraph ℕ)) (I : RestrictedInstance ℋ),
        Csp ℋ I ↔ ∃ α : Assign, IsSolution I.val.val α)} :=
  ⟨WellFormed, fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => Iff.rfl⟩

end Cslib.Databases.ConstraintSatisfaction
