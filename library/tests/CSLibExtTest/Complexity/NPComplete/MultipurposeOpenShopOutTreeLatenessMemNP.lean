/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessMemNP

/-! # Checks for the multipurpose open-shop certificate -/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed Prec)
open MultipurposeFlowShopOutTreeLateness (WellFormed ImmediatePredecessor)

private abbrev shop : Inst := (2, [[0], [1]], [(1, 1)], [], (3, 1))

-- The second stage goes first; the first stage finishes exactly at the lateness bound.
example : Check shop [((0, 1), (0, 1)), ((0, 0), (1, 0))] := by
  refine ⟨⟨?_, by simp, ⟨by simp, ?_⟩, ?_⟩, ?_⟩
  · unfold StagesWellFormed; decide
  · exact { irrefl := by simp [shop, Prec], trans := by simp [shop, Prec] }
  · unfold ImmediatePredecessor Prec; decide
  · unfold Covers Local Compatible; decide

-- Listing indices 0 and 2 cannot hide the missing stage 1.
example : ¬ Covers shop ([0, 2].map fun s => ((0, s), (s, s))) := by unfold Covers; decide

example : ¬ Covers shop [((0, 0), (1, 0))] := by unfold Covers; decide

-- An operation starting at the deadline fails.
example : ¬ Local shop ((0, 0), (2, 0)) := by unfold Local; decide

-- Distinct machine assignments do not permit simultaneous operations of one job.
example : ¬ Compatible shop ((0, 0), (0, 0)) ((0, 1), (0, 1)) := by unfold Compatible; decide

-- Two incomparable immediate predecessors, not merely two predecessors.
example : ¬ WellFormed (1, [[0]], [(1, 0), (2, 0), (3, 0)], [(0, 2), (1, 2)], (0, 0)) := by
  intro hv
  have hu := hv.2.2.2
  unfold ImmediatePredecessor Prec at hu
  exact absurd hu (by decide)

example : multipurposeOpenShopOutTreeLatenessDec ∈ Cslib.Complexity.NP :=
  multipurposeOpenShopOutTreeLateness_mem_NP

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness
