/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted error of cutting off an approximant

`MathlibExt.integral_cutoff_approximation_bound` controls the boundary contribution using a
bound on the function being approximated, without a separate bound on the approximant.
-/

open Set MeasureTheory intervalIntegral

namespace MathlibExt

/-- **Weighted cutoff error.** Let $a<b$ and $0<4\delta<b-a$. On $[a,b]$ let the real functions
$r,\chi$ and the complex functions $f,P$ be continuous, with $0<r\le R$, $0\le\chi\le 1$,
$|f|\le M$ and $|f-P|\le\eta$. If $\chi=1$ on $[a+2\delta,b-2\delta]$, then
$$
\int_a^b |f(x)-\chi(x)P(x)|^2 r(x)\,dx \le R\big((b-a)\eta^2+4\delta M^2\big).
$$ -/
public theorem integral_cutoff_approximation_bound (a b δ R M η : ℝ) (r χ : ℝ → ℝ)
    (f P : ℝ → ℂ) (hab : a < b) (hδ : 0 < 4 * δ) (hlen : 4 * δ < b - a)
    (hr : ContinuousOn r (Icc a b)) (hχ : ContinuousOn χ (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (bounds : ∀ x ∈ Icc a b, 0 < r x ∧ r x ≤ R ∧ ‖f x‖ ≤ M ∧ ‖f x - P x‖ ≤ η ∧ χ x ∈ Icc 0 1)
    (core : ∀ x ∈ Icc (a + 2 * δ) (b - 2 * δ), χ x = 1) :
    (∫ x in a..b, ‖f x - (χ x : ℂ) * P x‖ ^ 2 * r x) ≤ R * ((b - a) * η ^ 2 + 4 * δ * M ^ 2) := by
  let E (x : ℝ) := ‖f x - (χ x : ℂ) * P x‖ ^ 2 * r x
  have hc : ContinuousOn E (Icc a b) := by unfold E; fun_prop
  have hi : IntervalIntegrable E volume a b := hc.intervalIntegrable_of_Icc hab.le
  have piece {u v : ℝ} (ha : a ≤ u) (huv : u ≤ v) (hb : v ≤ b) :
      IntervalIntegrable E volume u v := by
    apply hi.mono_set
    rw [uIcc_of_le hab.le, uIcc_of_le huv]
    exact Icc_subset_Icc ha hb
  -- The error is a convex combination of f and f - P in the same closed ball.
  have outer (x : ℝ) (hx : x ∈ Icc a b) : E x ≤ (M ^ 2 + η ^ 2) * R := by
    obtain ⟨hr₀, hrR, hM, hη, hχ₀, hχ₁⟩ := bounds x hx
    have h := convex_closedBall (0 : ℂ) (max M η)
      (mem_closedBall_zero_iff.mpr (hM.trans (le_max_left _ _)))
      (mem_closedBall_zero_iff.mpr (hη.trans (le_max_right _ _)))
      (sub_nonneg.mpr hχ₁) hχ₀ (sub_add_cancel _ _)
    rw [sub_smul, one_smul, smul_sub, sub_add_sub_cancel, Complex.real_smul,
      mem_closedBall_zero_iff] at h
    refine mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_) hrR hr₀.le
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rcases max_choice M η with hm | hm
    · rw [hm]; exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [hm]; exact le_add_of_nonneg_left (sq_nonneg _)
  have hl : a ≤ a + 2 * δ := by linarith only [hδ]
  have hm : a + 2 * δ ≤ b - 2 * δ := by linarith only [hlen]
  have hu : b - 2 * δ ≤ b := by linarith only [hδ]
  have inner (x : ℝ) (hx : x ∈ Icc (a + 2 * δ) (b - 2 * δ)) : E x ≤ η ^ 2 * R := by
    obtain ⟨hr₀, hrR, _, hη, _⟩ := bounds x (Icc_subset_Icc hl hu hx)
    simp only [E, core x hx, Complex.ofReal_one, one_mul]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hη 2) hrR hr₀.le (sq_nonneg _)
  have left := piece le_rfl hl (hm.trans hu)
  have mid := piece hl hm hu
  have right := piece (hl.trans hm) hu le_rfl
  change (∫ x in a..b, E x) ≤ _
  rw [← integral_add_adjacent_intervals (left.trans mid) right,
    ← integral_add_adjacent_intervals left mid]
  refine (add_le_add (add_le_add
    (integral_mono_on hl left intervalIntegrable_const fun x hx ↦
      outer x (Icc_subset_Icc le_rfl (hm.trans hu) hx))
    (integral_mono_on hm mid intervalIntegrable_const inner))
    (integral_mono_on hu right intervalIntegrable_const fun x hx ↦
      outer x (Icc_subset_Icc (hl.trans hm) le_rfl hx))).trans_eq ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

end MathlibExt
