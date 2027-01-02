/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Density.OuterZero
import MathlibExt.MeasureTheory.Covering.EuclideanZeroDensityOutside

open MeasureTheory Filter Topology Metric
open MathlibExt.MeasureTheory.EuclideanDensityPoint
open MathlibExt.MeasureTheory.EuclideanZeroDensityOutside

-- The two directions use the same open-ball fractions, even before measurability is known.
example {n : ℕ} (hn : 1 ≤ n) (A : Set (EuclideanSpace ℝ (Fin n))) :
    NullMeasurableSet A volume ↔
      ∀ᵐ x ∂volume, x ∉ A → Tendsto
        (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 0) :=
  ⟨ae_tendsto_volume_inter_ball_div_eq_zero hn, nullMeasurableSet_of_zero_outer_density hn⟩

-- In dimension one the conclusion gives the outer-measure splitting identity for every set.
example (A : Set (EuclideanSpace ℝ (Fin 1)))
    (h : ∀ᵐ x ∂volume, x ∉ A → Tendsto
      (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 0)) :
    volume.toOuterMeasure.IsCaratheodory A :=
  fun T => (measure_inter_add_sdiff₀ T (nullMeasurableSet_of_zero_outer_density le_rfl h)).symm

example : NullMeasurableSet (∅ : Set (EuclideanSpace ℝ (Fin 2))) volume := by
  apply nullMeasurableSet_of_zero_outer_density (by decide)
  exact ae_of_all _ fun _ _ => by
    simp only [Set.empty_inter, measure_empty, ENNReal.zero_div]
    exact tendsto_const_nhds
