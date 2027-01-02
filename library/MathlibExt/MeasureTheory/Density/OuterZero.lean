/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Covering.EuclideanDensityPoint
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Measurability from zero outer density outside a set
-/

namespace MathlibExt.MeasureTheory.EuclideanDensityPoint

open _root_.MeasureTheory Filter Topology Metric

/-- **Zero outer density off a set implies measurability.** Let $n \ge 1$ and let $A$ be
an arbitrary subset of Euclidean $n$-space. Suppose that, outside an outer-null exceptional
set, for each $x$ outside $A$ the Lebesgue outer measure of $A \cap B(x,r)$ divided by the
volume of the open ball $B(x,r)$ tends to zero as $r$ decreases to zero through positive
values. Then $A$ is Lebesgue measurable, that is, measurable for the completion of volume.

Source: [J. Kinnunen, *Real Analysis* (§2.5, Remark 2.38(5), p. 56, reverse implication;
§1.1, Example 1.3, p. 2, outer measure; §2.1, p. 33,
open balls)][kinnunen2026real] (not read; unverified). -/
public theorem nullMeasurableSet_of_zero_outer_density {n : ℕ} (hn : 1 ≤ n)
    {A : Set (EuclideanSpace ℝ (Fin n))}
    (h : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∉ A →
      Tendsto (fun r : ℝ => volume (A ∩ ball x r) / volume (ball x r)) (𝓝[>] 0) (𝓝 0)) :
    NullMeasurableSet A volume := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let H := toMeasurable volume A
  have ratio (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
      volume (H ∩ closedBall x r) / volume (closedBall x r) =
        volume (A ∩ ball x r) / volume (ball x r) := by
    have hb : closedBall x r =ᵐ[volume] ball x r := by
      rw [ae_eq_set, closedBall_sdiff_ball, Measure.addHaar_sphere,
        Set.sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
      exact ⟨rfl, rfl⟩
    rw [measure_congr ((EventuallyEqSet.refl _ H).inter hb), measure_congr hb]
    exact congrArg (· / volume (ball x r))
      (Measure.measure_toMeasurable_inter_of_sfinite measurableSet_ball A)
  -- Neither A nor H \ A needs to be measurable to compare the two limits.
  have hH : MeasurableSet H := measurableSet_toMeasurable volume A
  refine hH.nullMeasurableSet.congr (eventuallyEqSet_iff.mpr ?_)
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hH, h]
    with x hlim hzero
  refine ⟨fun hx => ?_, fun hx => subset_toMeasurable volume A hx⟩
  by_contra hxa
  rw [Set.indicator_of_mem hx] at hlim
  have hd : IsDensityPoint A x := hlim.congr (ratio x)
  exact one_ne_zero (tendsto_nhds_unique hd (hzero hxa))

end MathlibExt.MeasureTheory.EuclideanDensityPoint
