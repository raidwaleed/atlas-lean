/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.SingleScale
import MathlibExt.Analysis.FractalUncertainty.EntireDamping
import MathlibExt.Analysis.FractalUncertainty.EntireSmoothing
import MathlibExt.Analysis.FractalUncertainty.SincDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Damping windows for sets porous on lines

Split the allowed exponential type equally between the weighted smoothing and a factor
that absorbs its polynomial growth. The residual power of decay exceeds the dimension,
so the translated windows have a common integrable majorant.
-/

open MeasureTheory Real Metric Set

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p D C : ℝ}

private lemma damped_growth (hC : 0 < C) (hp : 0 < p) (n : ℕ) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ f : E → ℝ, RealWeight C f →
      ∃ G : E × E → ℂ, Continuous G ∧ EntireLines G ∧ 1 / 2 ≤ ‖G 0‖ ∧
        ∀ x y, ‖G (x, y)‖ * (1 + ‖x‖) ^ n ≤ K * exp (c * f x + π * p * ‖y‖) := by
  let T := 2*C + π*C + 5
  let τ := π * p / 2
  let c := τ / T
  have hT : 0 < T := by unfold T; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hc : 0 < c := div_pos hτ hT
  have ht : c * T = τ := div_mul_cancel₀ _ hT.ne'
  obtain ⟨N, K, hK, hF⟩ := exists_entire_smoothing (E := E) hC hc
  obtain ⟨J, L, hL, hj, hj', hj0, hdec⟩ := exists_decay_factor (stdOrthonormalBasis ℝ E) (N + n) hτ
  refine ⟨K * L, c * π, by positivity, by positivity, ?_⟩
  intro f hf
  obtain ⟨F, hcont, he, h0, hb⟩ := hF f hf
  refine ⟨fun z ↦ F z * J z, hcont.mul hj, fun x v ↦ (he x v).mul (hj' x v),
    by simpa only [hj0, mul_one] using h0, ?_⟩
  intro x y
  let z := (x, y)
  have h₁ : ‖F z‖ ≤ K * (1 + ‖z‖) ^ N * exp (c * π * f x + τ * ‖y‖) := by
    rw [← ht]
    exact hb z
  have h₂ := hdec z
  rw [pow_add] at h₂
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₄ : ‖F z * J z‖ * (1 + ‖z‖) ^ n ≤ K * L * exp (c * π * f x + π * p * ‖y‖) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (1 + ‖z‖) ^ N)
    rw [norm_mul]
    refine le_trans (le_of_eq (by ring)) (h₃.trans_eq ?_)
    change _ * (L * exp (τ * ‖y‖)) = _
    rw [show c * π * f x + π * p * ‖y‖ = c * π * f x + τ * ‖y‖ + τ * ‖y‖ by
      unfold τ; ring, exp_add (c * π * f x + τ * ‖y‖)]
    ring
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add le_rfl (norm_fst_le z)) n) (norm_nonneg _)) h₄

/-- In a finite-dimensional real inner product space, `0 < p ≤ 1` and `D ≥ 1` give
uniform damping windows for all sets of radius at most `D*H` with closed `p*l` holes along
every segment of length `1 < l < H`, uniformly over `H > 1`. -/
public theorem uniform_damping (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hp : 0 < p) (hp' : p ≤ 1) (hD : 1 ≤ D) : UniformDamping E p D := by
  obtain ⟨C, hC, hw⟩ := exists_realWeight (E := E) hp hp' hD
  let n := Module.finrank ℝ E + 1
  obtain ⟨K, c, hK, hc, hG⟩ := damped_growth (E := E) hC hp n
  obtain ⟨b, P, hb, hb', hP, hP', hi, h⟩ := damping_of_entire E hp hK (Nat.lt_succ_self _)
  have hlog := log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨b, c * (log 2 / 2), K, P, hb, hb', by positivity, hP, hP', hi, ?_⟩
  intro H hH Z hZ hs
  obtain ⟨f, hf, hneg⟩ := hw H hH Z hZ hs
  obtain ⟨G, hg, he, h0, hgrowth⟩ := hG f hf
  refine ⟨_, h Z _ G hg he h0 ?_ ?_⟩
  · intro x y
    exact (hgrowth x y).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos hc.le (hf.nonpos x)))) hK.le)
  intro x hx hr
  refine (hgrowth x 0).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hK.le)
  rw [norm_zero, mul_zero, add_zero, mul_assoc c, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (hneg x hx hr) hc.le

end FractalUncertainty
