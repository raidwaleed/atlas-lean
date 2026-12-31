/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.InducedPathNPComplete

/-!
# INDUCED PATH reduction tests

* Check the exported NP-completeness theorem.
* The empty string is rejected.
* A loop is rejected even with a one-vertex bound on a single vertex.
* The triangle with bound one is accepted, without a bipartiteness requirement.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedPath

open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.NPComplete inducedPathDec := inducedPath_npComplete

example : inducedPathDec [] = false := by
  simp [inducedPathDec, show bitDecode (α := InducedPathInstance) [] = none from rfl]

example : inducedPathDec (bitEncode ((1, [(0, 0)], 1) : InducedPathInstance)) = false := by
  simp [inducedPathDec, bitDecode_bitEncode, WellFormed]

private abbrev triangle : InducedPathInstance := (3, [(0, 1), (1, 2), (2, 0)], 1)

example : inducedPathDec (bitEncode triangle) = true := by
  have h : WellFormed triangle := by unfold WellFormed; decide
  have hp : InducedPathFeasible triangle := by
    refine ⟨1, le_rfl, ⟨{ toFun := fun _ => 0
                          inj' := fun _ _ _ => Subsingleton.elim _ _
                          map_rel_iff' := ?_ }⟩⟩
    intro a b
    rw [Subsingleton.elim a b]
    simp
  simp [inducedPathDec, bitDecode_bitEncode, h, hp]

end MetaMathlibExt.Complexity.NPComplete.InducedPath
