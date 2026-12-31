/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
import MathlibExt.Analysis.Complex.PoissonIntegralDirichlet
import Mathlib.Analysis.Complex.Harmonic.MeanValue

/-!
# The submean inequality is local

A real function which is continuous on a closed disc of the complex plane, and whose value at every
point of the open disc is at most its average over every sufficiently small circle around the point,
is at the centre of the disc at most its average over the boundary circle.
-/

public section

open Complex Metric Set Real

namespace MathlibExt.AlgebraicGeometry.AdelicPowers.Internal

-- Let `u` be a real function on `ℂ` which is continuous on the closed disc of centre `c` and radius
-- `R > 0`. Suppose that for every `z` in the open disc there is `ε > 0` such that `u z` is at most
-- the average of `u` over the circle of centre `z` and radius `ρ` whenever `0 < ρ < ε`. Then `u c`
-- is at most the average of `u` over the circle of centre `c` and radius `R`.
theorem le_circleAverage_of_forall_exists_le_circleAverage {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hu : ContinuousOn u (closedBall c R))
    (h : ∀ z ∈ ball c R, ∃ ε > 0, ∀ ρ, 0 < ρ → ρ < ε → u z ≤ circleAverage u z ρ) :
    u c ≤ circleAverage u c R := by
  let P := poissonExtension u c R
  have hus : ContinuousOn u (sphere c R) := hu.mono sphere_subset_closedBall
  have hPh : InnerProductSpace.HarmonicOnNhd P (ball c R) :=
    harmonicOnNhd_poissonExtension (hus.circleIntegrable hR.le)
  have hPc : ContinuousOn P (closedBall c R) := continuousOn_poissonExtension hR hus
  have hPs (z : ℂ) (hz : z ∈ sphere c R) : P z = u z := poissonExtension_eq_of_mem_sphere hz
  let v : ℂ → ℝ := fun z ↦ u z - P z
  have hv : ContinuousOn v (closedBall c R) := hu.sub hPc
  have key : ∀ z ∈ closedBall c R, v z ≤ 0 := by
    obtain ⟨w, hw, hmax⟩ :=
      (isCompact_closedBall c R).exists_isMaxOn ⟨c, mem_closedBall_self hR.le⟩ hv
    refine fun z hz ↦ (hmax hz).trans (not_lt.1 fun hpos ↦ ?_)
    -- Let `q` have the largest real part among the points where `v` is maximal.
    have hE : IsCompact {z ∈ closedBall c R | v z = v w} :=
      (isCompact_closedBall c R).of_isClosed_subset
        (hv.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) fun z hz ↦ hz.1
    obtain ⟨q, ⟨hq, hvq⟩, hfar⟩ := hE.exists_isMaxOn ⟨w, hw, rfl⟩ continuous_re.continuousOn
    have hball : q ∈ ball c R := lt_of_le_of_ne (mem_closedBall.1 hq) fun hs ↦ hpos.ne' (by
      rw [← hvq]
      exact sub_eq_zero.2 (hPs q hs).symm)
    obtain ⟨ε, hε, hloc⟩ := h q hball
    let ρ := min (ε / 2) ((R - dist q c) / 2)
    have hd : 0 < R - dist q c := sub_pos.2 hball
    have hρ : 0 < ρ := lt_min (half_pos hε) (half_pos hd)
    have hsub : closedBall q ρ ⊆ ball c R := closedBall_subset_ball' (by
      linarith [(min_le_right (ε / 2) _ : ρ ≤ (R - dist q c) / 2)])
    have hmem (θ : ℝ) : circleMap q ρ θ ∈ closedBall c R :=
      ball_subset_closedBall (hsub (sphere_subset_closedBall (circleMap_mem_sphere q hρ.le θ)))
    have hss : sphere q ρ ⊆ closedBall c R :=
      (sphere_subset_closedBall.trans hsub).trans ball_subset_closedBall
    have h1 : v w ≤ circleAverage v q ρ := by
      have hP : circleAverage P q ρ = P q := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by
        rw [abs_of_pos hρ]
        exact hPh.mono hsub)
      rw [show circleAverage v q ρ = circleAverage u q ρ - circleAverage P q ρ from
        circleAverage_fun_sub ((hu.mono hss).circleIntegrable hρ.le)
          ((hPc.mono hss).circleIntegrable hρ.le), hP, ← hvq]
      exact sub_le_sub_right (hloc ρ hρ ((min_le_left _ _).trans_lt (half_lt_self hε))) _
    -- Then `v` is maximal at `q + ρ` as well.
    have h2 : v (circleMap q ρ 0) = v w := by
      refine le_antisymm (hmax (hmem 0)) (not_lt.1 fun hlt ↦ h1.not_gt ?_)
      have h3 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos
        ((hv.mono hss).comp_continuous (continuous_circleMap q ρ)
          (circleMap_mem_sphere q hρ.le)).continuousOn continuousOn_const
            (fun θ _ ↦ hmax (hmem θ)) ⟨0, ⟨le_rfl, two_pi_pos.le⟩, hlt⟩
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h3
      rwa [circleAverage_def, smul_eq_mul, inv_mul_lt_iff₀ two_pi_pos]
    have h4 : (circleMap q ρ 0).re ≤ q.re := hfar ⟨hmem 0, h2⟩
    rw [circleMap, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_re, ofReal_re] at h4
    linarith
  have h1 : circleAverage P c R = P c := InnerProductSpace.HarmonicContOnCl.circleAverage_eq (by
    rw [abs_of_pos hR]
    exact ⟨hPh, by rwa [closure_ball c hR.ne']⟩)
  have h2 : circleAverage P c R = circleAverage u c R := circleAverage_congr_sphere (by
    rwa [abs_of_pos hR])
  rw [← h2, h1]
  exact sub_nonpos.1 (key c (mem_closedBall_self hR.le))

end MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
