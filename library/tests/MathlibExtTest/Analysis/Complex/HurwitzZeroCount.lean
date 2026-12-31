/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HurwitzZeroCount
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for Hurwitz's theorem on zeros in a disc

* The translates `z + 1 / (n + 1)` of the identity converge to it uniformly on the whole plane,
  and the identity has no zero on the unit circle, so from some index on each translate has as
  many zeros in the open unit disc as the identity, counted with multiplicity.
* The closed disc of radius `0` about a point contains that point.
-/

namespace MathlibExtTest.Analysis.Complex.HurwitzZeroCount

open Filter Metric
open MathlibExt.Analysis.AMR22Problem7040Wanted (closedDisc)
open MathlibExt.Geometry.Euclidean.ApollonianCirclePacking (PlaneCircle)
open MathlibExt.Analysis.TuranThreeValueBoundedDistributionWanted (rootMult)
open MathlibExt.Analysis.Complex.Hurwitz (exists_forall_ge_finsum_rootMult_eq)

-- The unit circle about the origin.
private def unitCircle : PlaneCircle := ⟨⟨0, 1⟩, one_pos⟩

-- The closed disc of radius `0` about `1` contains `1`.
example : (1 : ℂ) ∈ closedDisc 1 0 := by
  simp [closedDisc]

-- The translates `z + 1 / (n + 1)` converge to the identity uniformly on the plane, and the
-- identity has no zero on the unit circle.
example : ∃ N ≥ (1 : ℕ), ∀ n ≥ N,
    ∑ᶠ z ∈ ball (0 : ℂ) 1, rootMult (fun z => z + 1 / ((n : ℂ) + 1)) 0 z =
      ∑ᶠ z ∈ ball (0 : ℂ) 1, rootMult (fun z => z) 0 z := by
  refine exists_forall_ge_finsum_rootMult_eq (U := Set.univ) isOpen_univ
    (F := fun n z => z + 1 / ((n : ℂ) + 1)) (f := fun z => z) ?_ ?_ unitCircle
    (Set.subset_univ _) ?_
  · intro n z _
    exact ⟨_, (hasFDerivAt_id z).add_const _⟩
  · intro K _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn z _
    have hcast : (1 : ℂ) / ((n : ℂ) + 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [dist_self_add_right, hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (Nat.one_div_le_one_div hn).trans_lt hN
  · intro z hz h0
    rw [EuclideanGeometry.mem_sphere, h0] at hz
    simp [unitCircle] at hz

end MathlibExtTest.Analysis.Complex.HurwitzZeroCount
