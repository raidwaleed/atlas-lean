/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.RecessionCap

/-!
# Consequences of a uniform hemisphere

Check the homogeneous estimate, including the zero vector, and the coordinate cone formulation.
-/

open Set Metric MathlibExt.Analysis.Convex.RecessionCap
open scoped RealInnerProductSpace
open MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted (recessionCone)

namespace MathlibExtTest.Analysis.Convex.RecessionCap

local notation "E" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E} (hne : C.Nonempty) (hcl : IsClosed C) (hcv : Convex ℝ C)
  (hub : ¬ Bornology.IsBounded C)
  (hline : ¬ ∃ p ∈ C, ∃ w : E, w ≠ 0 ∧ ∀ t : ℝ, p + t • w ∈ C)

include hne hcl hcv hub hline

example : ∃ (u : E) (a : ℝ), ‖u‖ = 1 ∧ 0 < a ∧ ∀ v : E,
    (∀ p ∈ C, ∀ t : ℝ, 0 ≤ t → p + t • v ∈ C) → a * ‖v‖ ≤ ⟪u, v⟫ := by
  obtain ⟨u, a, hu, ha, h⟩ := uniform_hemisphere C hne hcl hcv hub hline
  refine ⟨u, a, hu, ha, fun v hv => ?_⟩
  by_cases h0 : v = 0
  · simp [h0]
  have hunit := h (‖v‖⁻¹ • v) (norm_smul_inv_norm (𝕜 := ℝ) h0) (by
    intro p hp t ht
    rw [← mul_smul]
    exact hv p hp _ (mul_nonneg ht (inv_nonneg.mpr (norm_nonneg v))))
  rwa [real_inner_smul_right, le_inv_mul_iff₀ (norm_pos_iff.mpr h0), mul_comm] at hunit

example : ∃ u : E, ‖u‖ = 1 ∧ ∀ v : E, ‖v‖ = 1 →
    v.ofLp ∈ recessionCone (WithLp.toLp 2 ⁻¹' C) → ⟪u, v⟫ ≠ 0 := by
  obtain ⟨u, hu, hs⟩ := recessionCone_subset_open_hemisphere C hne hcl hcv hub hline
  exact ⟨u, hu, fun v hv hr => ne_of_gt (hs ⟨mem_sphere_zero_iff_norm.mpr hv, hr⟩)⟩

end MathlibExtTest.Analysis.Convex.RecessionCap
