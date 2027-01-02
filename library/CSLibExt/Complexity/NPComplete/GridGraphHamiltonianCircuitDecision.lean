/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuitDefs
public import CSLibExt.Complexity.NPComplete.HamiltonianCycleUndirectedDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# HAMILTONIAN CIRCUIT IN GRID GRAPHS: the decision problem

An instance lists points of the plane with integer coordinates, and the question is whether their
grid graph has a Hamiltonian circuit. The points and the grid graph are defined in
`GridGraphHamiltonianCircuitDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit

open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedFeasible)

open Classical in
/-- HAMILTONIAN CIRCUIT IN GRID GRAPHS as a decision problem over bitstrings. -/
noncomputable def gridGraphHamiltonianCircuitDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := GridGraphHamiltonianCircuitInstance) x with
  | some i => decide (WellFormed i ∧ HamiltonianCycleUndirectedFeasible (toHamiltonianInstance i))
  | none => false

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit
