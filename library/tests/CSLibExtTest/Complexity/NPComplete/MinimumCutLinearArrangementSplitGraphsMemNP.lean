/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementSplitGraphsMemNP

/-! # Split-graph certificates for minimum cut linear arrangement -/

namespace CSLibExtTest.Complexity.NPComplete.MinimumCutLinearArrangementSplitGraphs

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DecodedInputTests (joins)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs (IsSplitGraph)
open MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangementSplitGraphs

example : minimumCutLinearArrangementSplitGraphsDec ∈ Cslib.Complexity.NP :=
  minimumCutLinearArrangementSplitGraphs_mem_NP

private def path : Inst := (2 ^ 20, [(1, 0), (1, 2)], 1)

-- The centre alone covers both edges; the isolated vertices need no mention.
example : CliqueCover path [1] := by unfold CliqueCover joins path; decide
example : IsSplitGraph (Cslib.Complexity.Karp.edgeGraph path.1 path.2.1) :=
  sound (C := [1]) (by unfold CliqueCover joins path; decide)

-- The leaves are not a clique; the empty clique leaves an edge uncovered.
example : ¬CliqueCover path [0, 2] := by unfold CliqueCover joins path; decide
example : ¬CliqueCover path [] := by unfold CliqueCover joins path; decide

-- Loops and entries with an end out of range are no edges of the graph.
example : CliqueCover (2, [(0, 0), (0, 5)], 1) [] := by unfold CliqueCover joins; decide

example : minimumCutLinearArrangementSplitGraphsDec [true] = false := by
  unfold minimumCutLinearArrangementSplitGraphsDec
  rfl

end CSLibExtTest.Complexity.NPComplete.MinimumCutLinearArrangementSplitGraphs
