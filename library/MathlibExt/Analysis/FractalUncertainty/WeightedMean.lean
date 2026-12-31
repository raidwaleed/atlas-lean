/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.SquareMean
public import MathlibExt.Analysis.FractalUncertainty.SquareMass
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Local bounds for a smoothed correction

Bound the smoothing of a weighted `L²` function by the supremum of the weight on the
averaging ball. A coarse power of the radius suffices because the second logarithm in
the potential can have arbitrarily large coefficient.
-/

open MeasureTheory Metric Real Filter

namespace FractalUncertainty

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [HasContDiffBump X] {μ : Measure X}
  [μ.IsAddHaarMeasure] {f u : X → ℂ} {w : X → ℝ} {B M : ℝ}

private lemma weighted_mean (k : ContDiffBump (0 : X)) (hu : MemLp u 2 μ)
    (x : X) (hw : ∀ y ∈ ball x k.rOut, |w y| ≤ M) :
    ‖localMean μ k (fun y ↦ u y * (w y : ℂ)) x‖ ≤ M * localMean μ k (fun y ↦ ‖u y‖) x := by
  have hi := localMean_integrable k (hu.norm.locallyIntegrable (by norm_num)) x
  rw [localMean_eq, localMean_eq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul M) (Eventually.of_forall fun y ↦ ?_)
  simp only [norm_smul, Real.norm_of_nonneg (k.nonneg_normed _), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, smul_eq_mul]
  by_cases hy : k.normed μ (x - y) = 0
  · simp [hy]
  have h : x - y ∈ Function.support (k.normed μ) := hy
  rw [k.support_normed_eq, mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm] at h
  rw [mul_comm M, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw y h) (norm_nonneg _))
    (k.nonneg_normed _)

/-- With an additive Haar measure and `B ≥ 0`, there is a constant `D > 0` such that
for every `L²` function of square mass at most `B`, its smoothing after multiplication
by a real weight of modulus at most `M ≥ 0` in the ball of radius `r ≤ 1` has modulus
at most `M D / r^dim`. The bump has outer radius `r` at most twice its inner radius. -/
public theorem weighted_mean_bound (μ : Measure X) [μ.IsAddHaarMeasure] (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ContDiffBump (0 : X), k.rOut ≤ 1 → k.rOut ≤ 2 * k.rIn →
      ∀ u : X → ℂ, MemLp u 2 μ → mass μ u ≤ B → ∀ (w : X → ℝ) (x : X) (M : ℝ), 0 ≤ M →
      (∀ y ∈ ball x k.rOut, |w y| ≤ M) →
      ‖localMean μ k (fun y ↦ u y * (w y : ℂ)) x‖ ≤ M * (D / k.rOut ^ Module.finrank ℝ X) := by
  let n := Module.finrank ℝ X
  let V := μ.real (ball (0 : X) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  let D := 2 ^ n * B / V + 1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D, hD, ?_⟩
  intro k hk hr u hu hb w x M hM hw
  refine (weighted_mean k hu x hw).trans (mul_le_mul_of_nonneg_left ?_ hM)
  have hp := k.rOut_pos
  have hq : squareMean μ k u x ≤ (2 ^ n / (k.rOut ^ n * V)) * mass μ u := by
    rw [squareMean, localMean_eq, mass, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y ↦
      mul_nonneg (k.nonneg_normed _) (sq_nonneg _)) (hu.norm.integrable_sq.const_mul _)
      (Eventually.of_forall fun y ↦ ?_)
    have h := k.normed_le_div_measure_closedBall_rOut μ 2 hr (x - y)
    rw [μ.addHaar_real_closedBall _ hp.le] at h
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have hd : 1 ≤ D / k.rOut ^ n := by
    rw [one_le_div (by positivity)]
    exact (pow_le_one₀ hp.le hk).trans (le_add_of_nonneg_left (by positivity))
  have ht : squareMean μ k u x ≤ D / k.rOut ^ n := by
    refine hq.trans ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
    unfold D
    field_simp
    linarith
  exact le_of_sq_le_sq ((localMean_norm_sq_le k hu x).trans
    (ht.trans (le_self_pow₀ hd (by norm_num)))) (by positivity)

/-- Smoothing `f - u*w` splits into the two local means if `f` and `u` are locally
integrable and the real weight `w` is continuous. -/
public lemma localMean_sub_weight (k : ContDiffBump (0 : X)) (hf : LocallyIntegrable f μ)
    (hu : LocallyIntegrable u μ) (hw : Continuous w) (x : X) :
    localMean μ k (fun y ↦ f y - u y * (w y : ℂ)) x =
      localMean μ k f x - localMean μ k (fun y ↦ u y * (w y : ℂ)) x := by
  simp only [localMean_eq, smul_sub]
  exact integral_sub (localMean_integrable k hf x)
    (localMean_integrable k (hu.mul_continuous (Complex.continuous_ofReal.comp hw)) x)

end FractalUncertainty
