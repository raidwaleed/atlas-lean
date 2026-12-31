/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.DensityBounds
public import MathlibExt.Analysis.FractalUncertainty.EntireLines
import MathlibExt.Analysis.FractalUncertainty.CutoffCorrection
import MathlibExt.Analysis.FractalUncertainty.WeightedMean
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An entire smoothing that does not vanish at zero

Choose the coefficient of the second logarithm before choosing the smoothing radius.
Its contribution near zero beats the loss from averaging by one power of the radius.
A single positive radius works for all real weights with the same bounds.
-/

open MeasureTheory Real Metric Set

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C c : ℝ}

private lemma cutoff_bound {f : E → ℝ} (hf : RealWeight C f) (hC : 0 < C) (hc : 0 < c)
    {g : E × E → ℂ} (hg : ∀ z, ‖g z‖ ≤ 1) (h0 : ∀ z, 3 < ‖z‖ → g z = 0)
    (N : ℕ) (z : E × E) :
    ‖g z‖ ≤ exp (3 * c * π * C) * (1 + ‖z‖) ^ N *
      exp (c * π * f z.1 + c * (2*C + π*C + 5) * ‖z.2‖) := by
  by_cases h : 3 < ‖z‖
  · rw [h0 _ h, norm_zero]; positivity
  have h₁ : -(C * 3) ≤ f z.1 := by
    linarith [hf.lower z.1, mul_le_mul_of_nonneg_left
      ((norm_fst_le z).trans (le_of_not_gt h)) hC.le]
  refine (hg z).trans ?_
  rw [mul_right_comm, ← exp_add]
  refine one_le_mul_of_one_le_of_one_le (one_le_exp ?_)
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ c * π),
    show 0 ≤ c * (2*C + π*C + 5) * ‖z.2‖ by positivity]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For positive `C,c` in a finite-dimensional real inner product space, a power `N` and
constant `K > 0`
work for all real weights `f` with bound `C`. Each gives a continuous function entire on
real-direction lines, of modulus at least `1/2` at zero, with growth at most
`K (1 + ‖z‖)^N exp(cπ f(z.1) + c (2C + πC + 5) ‖z.2‖)`. -/
public theorem exists_entire_smoothing (hC : 0 < C) (hc : 0 < c) :
    ∃ (N : ℕ) (K : ℝ), 0 < K ∧ ∀ f : E → ℝ, RealWeight C f →
      ∃ F : E × E → ℂ, Continuous F ∧ EntireLines F ∧ 1 / 2 ≤ ‖F 0‖ ∧
        ∀ z, ‖F z‖ ≤ K * (1 + ‖z‖) ^ N * exp (c * π * f z.1 + c * (2*C + π*C + 5) * ‖z.2‖) := by
  let μ := (Measure.addHaar : Measure (E × E))
  let e := stdOrthonormalBasis ℝ E
  let n := Module.finrank ℝ (E × E)
  let N := 2 * (n + 1 + 1)
  obtain ⟨M, hM, hpot⟩ := exists_bounded_potential E hC hc (n + 1)
  obtain ⟨χ, B, hχ, hB, hm, hcorr⟩ := exists_cutoff_correction μ e M
  obtain ⟨D, hD, hmean⟩ := weighted_mean_bound μ hB
  let r := min 1 (1 / (2 * M * D))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := min_le_left _ _
  have hr'' : r * (2 * M * D) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let k : ContDiffBump (0 : E × E) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  obtain ⟨h0, h1, h3⟩ := hm k hr'
  refine ⟨N, exp (3 * c * π * C) + M * (D / r ^ n), by positivity, ?_⟩
  intro f hf
  obtain ⟨Φ, hΦ, hl, ha, hz, hw⟩ := hpot f hf r hr hr'
  obtain ⟨u, hu, hb, he⟩ := hcorr Φ hΦ hl ha
  let w := fun x ↦ exp (1 / 2 * Φ x)
  have hcont : Continuous w := by unfold w; fun_prop
  let v := fun x ↦ u x * (w x : ℂ)
  let F := localMean μ k (fun x ↦ χ x - v x)
  have hi := hu.locallyIntegrable (by norm_num)
  have hj := (hχ.integrable (μ := μ)).locallyIntegrable
  have hv : LocallyIntegrable v μ := hi.mul_continuous (Complex.continuous_ofReal.comp hcont)
  have hs : ContDiff ℝ 1 F := (localMean_smooth k (hj.sub hv)).of_le (by simp)
  have hsplit (z) : F z = localMean μ k χ z - localMean μ k v z :=
    localMean_sub_weight k hj hi hcont z
  have hbound (z : E × E) (L : ℝ) (hL : 0 ≤ L) (h : ∀ y, dist y z ≤ r → w y ≤ L) :
      ‖localMean μ k v z‖ ≤ L * (D / r ^ n) := by
    apply hmean k hr' (show r ≤ 2 * (r / 2) by linarith) u hu hb w z L hL
    intro y hy
    rw [abs_of_pos (exp_pos _)]
    exact h y (mem_ball.mp hy).le
  refine ⟨F, hs.continuous, entireLines_of_partial hs.differentiable_one (he k), ?_, ?_⟩
  · have hsmall : ‖localMean μ k v 0‖ ≤ 1 / 2 := by
      refine (hbound 0 (M * r ^ (n + 1)) (by positivity) (fun y hy ↦
        hz y (by rwa [dist_zero_right] at hy))).trans ?_
      rw [pow_succ, show M * (r ^ n * r) * (D / r ^ n) = M * r * D by field_simp]
      linarith
    rw [hsplit, h0]
    have h := norm_sub_norm_le (1 : ℂ) (localMean μ k v 0)
    rw [norm_one] at h
    linarith
  intro z
  let W := exp (c * π * f z.1 + c * (2*C + π*C + 5) * ‖z.2‖)
  have h₂ := hbound z (M * (1 + ‖z‖) ^ N * W) (by unfold W; positivity)
    (fun y hy ↦ hw z y (hy.trans hr'))
  rw [hsplit]
  refine (norm_sub_le _ _).trans ((add_le_add (cutoff_bound hf hC hc h1 h3 N z) h₂).trans_eq ?_)
  unfold W
  ring

end FractalUncertainty
