/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
module

public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.EMetricSpace.Paracompact

import MathlibExt.Analysis.FunctionalAnalysis.BartleGraves

/-!
# Continuous approximate right inverses on the sphere and the whole space

For a surjective continuous linear map of real Banach spaces, the Bartle–Graves theorem gives
an exact continuous selection. The following corollaries record the weaker bounds used for
approximate selections. Neither statement requires the selection to be homogeneous.
-/

public section

open Filter Metric Set
open scoped Topology

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- For a surjective continuous linear map of real Banach spaces, the unit sphere in the
codomain admits a continuous selection with a positive uniform norm bound and residual at most
`1 / 2`. This is the sphere restriction corollary of
`MathlibExt.Analysis.FunctionalAnalysis.BartleGravesWanted.bartle_graves`. -/
theorem exists_continuous_sphere_approxRightInverse (f : E →L[ℝ] F) (hf : Function.Surjective f) :
    ∃ C > 0, ∃ g : C(sphere (0 : F) 1, E),
      ∀ y, ‖g y‖ ≤ C ∧ ‖(y : F) - f (g y)‖ ≤ (1 / 2 : ℝ) := by
  obtain ⟨s, C, hC, hs, heq, _, _, hnorm⟩ :=
    MathlibExt.Analysis.FunctionalAnalysis.BartleGravesWanted.bartle_graves f hf
  refine ⟨C + 1, add_pos_of_nonneg_of_pos hC one_pos,
    ⟨fun y => s y.val, hs.comp continuous_subtype_val⟩, ?_⟩
  intro y
  change ‖s y.val‖ ≤ C + 1 ∧ ‖y.val - f (s y.val)‖ ≤ (1 / 2 : ℝ)
  have hy : ‖y.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using y.property
  constructor
  · exact (hnorm y.val).trans (by rw [hy, mul_one]; exact le_add_of_nonneg_right zero_le_one)
  · rw [heq, sub_self, norm_zero]
    exact one_half_pos.le

/-- A surjective continuous linear map of real Banach spaces admits a continuous selection
vanishing at zero with norm at most `C * ‖y‖` for some `C > 0` and residual at most `‖y‖ / 2`.
This is a corollary of `MathlibExt.Analysis.FunctionalAnalysis.BartleGravesWanted.bartle_graves`.
-/
theorem exists_continuous_approxRightInverse (f : E →L[ℝ] F) (hf : Function.Surjective f) :
    ∃ C > 0, ∃ g : C(F, E), g 0 = 0 ∧
      ∀ y, ‖g y‖ ≤ C * ‖y‖ ∧ ‖y - f (g y)‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
  obtain ⟨s, C, hC, hs, heq, hzero, _, hnorm⟩ :=
    MathlibExt.Analysis.FunctionalAnalysis.BartleGravesWanted.bartle_graves f hf
  refine ⟨C + 1, add_pos_of_nonneg_of_pos hC one_pos, ⟨s, hs⟩, hzero, ?_⟩
  intro y
  change ‖s y‖ ≤ (C + 1) * ‖y‖ ∧ ‖y - f (s y)‖ ≤ (1 / 2 : ℝ) * ‖y‖
  constructor
  · exact (hnorm y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg y))
  · rw [heq, sub_self, norm_zero]
    exact mul_nonneg one_half_pos.le (norm_nonneg y)

end ContinuousLinearMap
