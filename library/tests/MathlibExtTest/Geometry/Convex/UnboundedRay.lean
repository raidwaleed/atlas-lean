/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Convex.UnboundedRay

/-! # Tests for common unit recession directions -/

open Set

/-- One direction works at two starting points, including the endpoint of the first ray. -/
example {C : Set (EuclideanSpace ℝ (Fin 3))} (hc : IsClosed C) (hu : ¬ Bornology.IsBounded C)
    (hC : Convex ℝ C) {x y} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ = 1 ∧ x + (0 : ℝ) • e ∈ C ∧
      ∀ t : ℝ, 0 ≤ t → x + t • e ∈ C ∧ y + t • e ∈ C := by
  obtain ⟨e, he, hr⟩ := UnboundedRay.common_unit_direction C ⟨x, hx⟩ hc hu hC
  exact ⟨e, he, hr x hx 0 le_rfl, fun t ht => ⟨hr x hx t ht, hr y hy t ht⟩⟩

/-- On the closed right half-line the boundary point forces the positive unit direction. -/
example : ∃ e : ℝ, e = 1 ∧ ∀ x ∈ Ici (0 : ℝ), ∀ t : ℝ, 0 ≤ t → x + t • e ∈ Ici 0 := by
  have hu : ¬ Bornology.IsBounded (Ici (0 : ℝ)) := fun h => not_bddAbove_Ici 0 h.bddAbove
  obtain ⟨e, he, hr⟩ := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).exists_unit_recession_direction
    isClosed_Ici hu
  have h : 0 ≤ e := by simpa using hr 0 self_mem_Ici 1 zero_le_one
  exact ⟨e, (Real.norm_of_nonneg h).symm.trans he, hr⟩
