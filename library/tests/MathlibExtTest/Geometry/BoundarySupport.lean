/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.BoundarySupport

/-! On a proper subspace, the supporting inequality is equality in every direction. -/

open Set
open scoped InnerProductSpace

local notation "V" => EuclideanSpace ℝ (Fin 3)

example (W : Submodule ℝ V) (hW : W ≠ ⊤) :
    ∃ n : V, ‖n‖ = 1 ∧ ∀ x ∈ W, ⟪n, x⟫_ℝ = 0 := by
  have h0 : (0 : V) ∈ frontier (W : Set V) :=
    (mem_frontier_iff_notMem_interior W.zero_mem).mpr fun h =>
      hW (W.eq_top_of_nonempty_interior' ⟨0, h⟩)
  obtain ⟨n, hn, _, h⟩ := BoundarySupport.supporting_plane_normal W
    W.isClosed_of_finiteDimensional W.convex 0 h0
  refine ⟨n, hn, fun x hx => le_antisymm ?_ ?_⟩
  · simpa using h x hx
  · simpa [inner_neg_right] using h (-x) (W.neg_mem hx)
