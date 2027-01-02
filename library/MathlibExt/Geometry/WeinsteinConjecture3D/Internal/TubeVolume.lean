/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volume of a tube around a transverse curve

In a normed space of dimension three, let a curve advance at unit rate at least in the direction
of a linear functional of norm at most `L`. The union of the balls of radius `ρ` around its points
at times in `[0, τ]` has measure at least `τ / (2 L) * ρ ^ 2` times the measure of the unit ball.
-/

@[expose] public section

open MeasureTheory Set Metric Module Function
open scoped ENNReal

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

/- In a three-dimensional real normed space with additive Haar measure, suppose a linear
functional of norm at most `L > 0` increases along a curve on `[0, τ]` by at least the elapsed
time. For positive `τ, ρ`, the union of radius `ρ` balls along the curve has measure at least
`τρ²/(2L)` times the measure of the unit ball. -/
theorem tube_volume_ge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (hE : finrank ℝ E = 3)
    (ν : Measure E) [ν.IsAddHaarMeasure] (ℓ : E →L[ℝ] ℝ) {L τ ρ : ℝ} (hL : 0 < L)
    (hℓ : ‖ℓ‖ ≤ L) (hτ : 0 < τ) (hρ : 0 < ρ) (η : ℝ → E)
    (hη : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ τ → t - s ≤ ℓ (η t) - ℓ (η s)) :
    ENNReal.ofReal (τ / (2 * L) * ρ ^ 2) * ν (ball 0 1) ≤ ν (⋃ t ∈ Icc 0 τ, ball (η t) ρ) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set d := 2 * L * ρ with hd
  have hd0 : 0 < d := by positivity
  set n := ⌊τ / d⌋₊ with hn
  have hnτ : (n : ℝ) * d ≤ τ := by
    have := Nat.floor_le (div_nonneg hτ.le hd0.le)
    rwa [← hn, le_div_iff₀ hd0] at this
  have hτn : τ / d ≤ n + 1 := (Nat.lt_floor_add_one _).le
  let S : Fin (n + 1) → Set E := fun k ↦ ball (η (k * d)) ρ
  have hk : ∀ k : Fin (n + 1), (k : ℝ) * d ≤ τ := by
    intro k
    have h1 : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 k.2
    exact (mul_le_mul_of_nonneg_right h1 hd0.le).trans hnτ
  have hlt : ∀ i j : Fin (n + 1), i < j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    have h1 : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have h2 : (i : ℝ) * d + d ≤ j * d := by nlinarith
    have h3 := hη (i * d) (j * d) (by positivity) (by linarith) (hk j)
    have h4 : ‖η (j * d) - η (i * d)‖ < 2 * ρ := by
      have e1 : dist y (η (i * d)) < ρ := hyi
      have e2 : dist y (η (j * d)) < ρ := hyj
      rw [← dist_eq_norm]
      have := dist_triangle_left (η (j * d)) (η (i * d)) y
      linarith
    have h5 : ℓ (η (j * d)) - ℓ (η (i * d)) ≤ L * ‖η (j * d) - η (i * d)‖ := by
      rw [← map_sub]
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _))
    have h6 : L * ‖η (j * d) - η (i * d)‖ < L * (2 * ρ) := mul_lt_mul_of_pos_left h4 hL
    rw [hd] at h2 h3 h5 h6
    linarith
  have hdisj : Pairwise (Disjoint on S) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h
    · exact (hlt j i h).symm
  have hsub : (⋃ k, S k) ⊆ ⋃ t ∈ Icc 0 τ, ball (η t) ρ := by
    refine iUnion_subset fun k ↦ ?_
    exact subset_biUnion_of_mem (u := fun t ↦ ball (η t) ρ)
      (show (k : ℝ) * d ∈ Icc 0 τ from ⟨by positivity, hk k⟩)
  refine le_trans ?_ (measure_mono hsub)
  rw [measure_iUnion hdisj fun k ↦ measurableSet_ball, tsum_fintype]
  have hball : ∀ k, ν (S k) = ENNReal.ofReal (ρ ^ 3) * ν (ball 0 1) := by
    intro k
    rw [Measure.addHaar_ball ν _ hρ.le, hE]
  simp only [hball, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc]
  gcongr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h7 : τ / (2 * L) * ρ ^ 2 = τ / d * ρ ^ 3 := by
    rw [hd]
    field_simp
  rw [h7]
  exact mul_le_mul_of_nonneg_right hτn (by positivity)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
