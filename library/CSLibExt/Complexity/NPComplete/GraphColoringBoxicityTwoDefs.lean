/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BoxicityTwoDefs
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

/-!
# GRAPH K-COLORABILITY on graphs of boxicity at most two

The rectangle representation is not part of the input. Its existence is required for
well-formedness, in addition to the edge-list conditions and the bounds on the color count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringBoxicityTwo

open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)

/-- Well-formedness of an instance: a well-formed GRAPH K-COLORABILITY instance with `0 < K ≤ |V|`
whose graph has boxicity at most `2` (`BoxicityTwo.BoxicityTwoFeasible` on its vertex count and
edge list). -/
def WellFormed (i : GraphColoringInstance) : Prop :=
  GraphColoring.WellFormed i ∧ (0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧
    BoxicityTwo.BoxicityTwoFeasible (i.1, i.2.1)

open Classical in
/-- GRAPH K-COLORABILITY ON GRAPHS OF BOXICITY AT MOST 2 as a decision problem over bitstrings. -/
noncomputable def graphColoringBoxicityTwoDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := GraphColoringInstance) x with
  | some i => decide (WellFormed i ∧ GraphColoring.GraphColoringFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.GraphColoringBoxicityTwo
