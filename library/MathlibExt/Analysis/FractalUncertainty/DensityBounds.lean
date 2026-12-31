/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.LogPotential
public import MathlibExt.Analysis.FractalUncertainty.ComplexWeight
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform bounds on the two exponential densities

Use a logarithmic radius parameter `r` rather than `r²`. On the averaging ball at zero,
the density has a factor `r^n`. The reciprocal density is bounded on the fixed annulus
where the derivatives of the cutoff are supported.
-/

open Real Metric Set
open scoped ContDiff

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C c r : ℝ} {f : E → ℝ} {Ψ : E × E → ℝ}

private lemma lipschitz (h : RealWeight C f) (x y : E) : f x - f y ≤ C * ‖x - y‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ h.smooth.differentiable (by simp) z) (fun z _ ↦ h.grad z)
    (mem_univ _) (mem_univ _)

/-- A real weight with gradient bounded by `C` and value zero at the origin is bounded
below by `-C ‖x‖`. -/
public lemma RealWeight.lower (h : RealWeight C f) (x : E) : -C * ‖x‖ ≤ f x := by
  have h' := lipschitz h 0 x
  rw [h.zero, zero_sub, zero_sub, norm_neg] at h'
  linarith

omit [InnerProductSpace ℝ E] in
private lemma radial_bounds (z : E × E) : ‖z‖ ^ 2 ≤ radiusSq z ∧ radiusSq z ≤ 2 * ‖z‖ ^ 2 := by
  constructor
  · rw [Prod.norm_def, radiusSq]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
    rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [radiusSq, two_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le z) _)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le z) _)

omit [InnerProductSpace ℝ E] in
private lemma exponential_bound (Ψ : E × E → ℝ) (c : ℝ) (n : ℕ) (hr : 0 < r) (z : E × E) :
    exp (1 / 2 * potential Ψ c r (2 * n) z) ≤
      exp (c * Ψ z) * (1 + radiusSq z) * (r + radiusSq z) ^ n := by
  have h := radiusSq_nonneg z
  have h1 : 1 ≤ 1 + radiusSq z := le_add_of_nonneg_right h
  have h2 : 0 < r + radiusSq z := by positivity
  calc
    _ ≤ exp (c * Ψ z + log (1 + radiusSq z) + n * log (r + radiusSq z)) := by
      rw [exp_le_exp, potential]
      linarith [log_nonneg h1]
    _ = _ := by rw [exp_add, exp_add, exp_nat_mul, exp_log (by positivity), exp_log h2]

private lemma annular_bound (h : RealWeight C f) (hC : 0 < C) (hc : 0 < c)
    (hl : ∀ z : E × E, π * f z.1 ≤ Ψ z) (n : ℕ) (hr : 0 < r) (z : E × E)
    (hz : 1 ≤ ‖z‖) (hz' : ‖z‖ ≤ 2) :
    exp (-1 / 2 * potential Ψ c r (2 * n) z) ≤ exp (2 * c * π * C) := by
  have h₁ : 1 ≤ radiusSq z := (one_le_pow₀ hz).trans (radial_bounds z).1
  have h₂ : -C * 2 ≤ f z.1 :=
    (mul_le_mul_of_nonpos_left ((norm_fst_le z).trans hz') (by linarith)).trans (h.lower _)
  have h₃ := (mul_le_mul_of_nonneg_left h₂ pi_pos.le).trans (hl z)
  rw [exp_le_exp, potential]
  linarith [mul_le_mul_of_nonneg_left h₃ hc.le,
    log_nonneg (show 1 ≤ 1 + radiusSq z by linarith),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (log_nonneg (show 1 ≤ r + radiusSq z by linarith))]

private lemma nearby_bound (h : RealWeight C f) (hC : 0 < C) (hc : 0 < c)
    (hu : ∀ z : E × E, Ψ z ≤ π * f z.1 + 2 + (2*C + π*C + 5) * ‖z.2‖)
    (z w : E × E) (hw : dist w z ≤ 1) :
    exp (c * Ψ w) ≤ exp (c * (π*C + 2 + (2*C + π*C + 5))) *
      exp (c * π * f z.1 + c * (2*C + π*C + 5) * ‖z.2‖) := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_le_iff] at hw
  have h₁ := (lipschitz h w.1 z.1).trans (mul_le_of_le_one_right hC.le hw.1)
  have h₂ := (norm_sub_norm_le w.2 z.2).trans hw.2
  rw [← exp_add, exp_le_exp]
  have h₃ : Ψ w ≤ π * f z.1 + (2*C + π*C + 5) * ‖z.2‖ + (π*C + 2 + (2*C + π*C + 5)) := by
    linarith [hu w, mul_le_mul_of_nonneg_left h₁ pi_pos.le,
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*C + π*C + 5)]
  linarith [mul_le_mul_of_nonneg_left h₃ hc.le]

/-- Fix positive `C,c` and a natural power `n`. Every real weight with bound `C` gives,
for any `0 < r ≤ 1`, a smooth potential with the stated strict trace bound. Its inverse
half-density is bounded on `1 ≤ ‖z‖ ≤ 2`, its half-density is `O(r^n)` on the radius-`r`
ball, and within distance one of any `z` it satisfies the displayed polynomial and
exponential majorant. The positive constant is independent of the weight and `r`. -/
public theorem exists_bounded_potential (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hC : 0 < C) (hc : 0 < c) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : E → ℝ, RealWeight C f → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ Φ : E × E → ℝ, ContDiff ℝ ∞ Φ ∧
        (∀ z v, 4 * radiusSq v / (1 + radiusSq z) ^ 2 ≤ tracePair Φ z v) ∧
        (∀ z, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → exp (-1 / 2 * Φ z) ≤ M) ∧
        (∀ w, ‖w‖ ≤ r → exp (1 / 2 * Φ w) ≤ M * r ^ n) ∧
        ∀ z w, dist w z ≤ 1 → exp (1 / 2 * Φ w) ≤ M * (1 + ‖z‖) ^ (2 * (n + 1)) *
          exp (c * π * f z.1 + c * (2*C + π*C + 5) * ‖z.2‖) := by
  let K := exp (c * (π*C + 2 + (2*C + π*C + 5)))
  let M := max (exp (2 * c * π * C)) (K * 3 ^ (n + 1))
  have hK : 0 < K := exp_pos _
  have hM : K * 3 ^ (n + 1) ≤ M := le_max_right _ _
  refine ⟨M, lt_of_lt_of_le (by positivity) hM, ?_⟩
  intro f hf r hr hr'
  obtain ⟨Ψ, hΨ, ht, hb⟩ := hf.exists_extension hC
  obtain ⟨hΦ, hl⟩ := potential_strict hΨ ht hc.le hr (by positivity : 0 ≤ 2 * (n : ℝ))
  have hu := nearby_bound hf hC hc (fun z ↦ (hb z).2)
  refine ⟨_, hΦ, hl, fun z hz hz' ↦ (annular_bound hf hC hc (fun z ↦ (hb z).1)
    n hr z hz hz').trans (le_max_left _ _), ?_, ?_⟩
  · intro w hw
    have h₁ : exp (c * Ψ w) ≤ K := by
      simpa [K, hf.zero] using hu 0 w (by rw [dist_zero_right]; exact hw.trans hr')
    have h₂ : radiusSq w ≤ 2 * r := by
      refine (radial_bounds w).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [sq]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hw.trans hr')).trans hw
    refine (exponential_bound Ψ c n hr w).trans ?_
    calc
      _ ≤ K * 3 * (3 * r) ^ n := by
        have := radiusSq_nonneg w
        gcongr <;> linarith
      _ = K * 3 ^ (n + 1) * r ^ n := by rw [mul_pow, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (by positivity)
  intro z w hw
  let B := exp (c * π * f z.1 + c * (2*C + π*C + 5) * ‖z.2‖)
  have hB : 0 < B := exp_pos _
  have h₁ : exp (c * Ψ w) ≤ K * B := hu z w hw
  have hw' : ‖w‖ ≤ 1 + ‖z‖ := by
    rw [dist_eq_norm] at hw
    linarith [norm_sub_norm_le w z]
  have h₂ : 1 + radiusSq w ≤ 3 * (1 + ‖z‖) ^ 2 := by
    linarith [(radial_bounds w).2, pow_le_pow_left₀ (norm_nonneg _) hw' 2,
      one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z) : 1 ≤ 1 + ‖z‖) (n := 2)]
  have h₃ : r + radiusSq w ≤ 3 * (1 + ‖z‖) ^ 2 := by linarith
  refine (exponential_bound Ψ c n hr w).trans ?_
  calc
    _ ≤ K * B * (3 * (1 + ‖z‖) ^ 2) * (3 * (1 + ‖z‖) ^ 2) ^ n := by
      have := radiusSq_nonneg w
      gcongr
    _ = K * 3 ^ (n + 1) * (1 + ‖z‖) ^ (2 * (n + 1)) * B := by
      rw [pow_mul, mul_pow, pow_succ, pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) hB.le

end FractalUncertainty
