/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeColoring
public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.PerfectGraph

/-!
# CHROMATIC INDEX for perfect graphs: definitions

INSTANCE: a perfect graph `G = (V, E)` and a positive integer `K`. QUESTION: is the chromatic
index of `G` at most `K`, i.e. can `E` be partitioned into at most `K` matchings?

The instance type, the simple edge list and the question are those of the parent problem, CHROMATIC
INDEX (`CSLibExt.Complexity.NPComplete.EdgeColoring`). `WellFormed` adds that the graph
`Cslib.Complexity.Karp.edgeGraph n E` is perfect and that `0 < K`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticIndexPerfect

open MetaMathlibExt.Complexity.NPComplete.EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)

/-- Well-formedness of an instance: the parent's simple edge list, the graph is perfect, and `K`
is positive. -/
def WellFormed (i : EdgeColoringInstance) : Prop :=
  EdgeColoring.WellFormed i ∧
    MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted.IsPerfect
      (Cslib.Complexity.Karp.edgeGraph i.1 i.2.1) ∧ 0 < i.2.2

open Classical in
/-- CHROMATIC INDEX for perfect graphs as a decision problem over bitstrings. -/
noncomputable def chromaticIndexPerfectDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := EdgeColoringInstance) x with
  | some i => decide (WellFormed i ∧ EdgeColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ChromaticIndexPerfect
