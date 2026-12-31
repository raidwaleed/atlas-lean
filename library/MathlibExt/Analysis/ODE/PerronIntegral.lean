/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.Calculus.OscillatingEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Accumulated quadratic forcing in Perron's example

On the last part of the interval, the logarithmic phase stays within `π / 3` of a
minimum of the sine. The discarded initial interval gives the strict inequality.
-/

open Real Set MeasureTheory

namespace MathlibExt

private theorem continuous_perron_integrand :
    ContinuousOn (fun s : ℝ ↦ exp (-(s * sin (log s)))) (Ici 0) := by
  have h : ContinuousOn (fun s : ℝ ↦ s * sin (log s)) (Ici 0) := by
    intro s hs
    rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hpos
    · exact (continuousOn_mul_sin_log_Ico 0 ⟨le_rfl, zero_lt_one⟩).mono_of_mem_nhdsWithin
        (Ico_mem_nhdsGE zero_lt_one)
    · exact (hasDerivAt_mul_sin_log hpos.ne').continuousAt.continuousWithinAt
  exact fun s hs ↦ (h s hs).neg.rexp

private theorem perron_sin_le {t s : ℝ} (ht : 0 < t) (n : ℕ)
    (hphase : log t = (2 * (n : ℝ) + 11 / 6) * π)
    (hs : s ∈ Icc (t * exp (-2 * π / 3)) t) : sin (log s) ≤ -(1 / 2) := by
  have hl := log_le_log (mul_pos ht (exp_pos _)) hs.1
  have hr := log_le_log ((mul_pos ht (exp_pos _)).trans_le hs.1) hs.2
  rw [log_mul ht.ne' (exp_pos _).ne', log_exp, hphase] at hl
  rw [hphase] at hr
  let θ := log s - n * (2 * π) - 3 * π / 2
  have hθ : |θ| ≤ π / 3 := by
    unfold θ
    rw [abs_le]
    constructor <;> linarith
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [pi_pos]) hθ
  rw [cos_pi_div_three, cos_abs] at hc
  have he : log s = θ - π / 2 + (n + 1 : ℕ) * (2 * π) := by
    unfold θ
    rw [Nat.cast_add, Nat.cast_one]
    ring
  rw [he, sin_add_nat_mul_two_pi, sin_sub_pi_div_two]
  exact neg_le_neg hc

/-- If `t > 0` has logarithm `(2n + 11/6)π` for a natural number `n` (including zero),
the integral of Perron's forcing weight strictly exceeds the constant lower estimate
on the interval from `t * exp (-2π/3)` to `t`. -/
public theorem perron_integral_lower_of_log_eq {t : ℝ} (ht : 0 < t) (n : ℕ)
    (hphase : log t = (2 * (n : ℝ) + 11 / 6) * π) :
    let u := exp (-2 * π / 3)
    t * (1 - u) * exp (t * u / 2) < ∫ s in (0 : ℝ)..t, exp (-(s * sin (log s))) := by
  intro u
  let f := fun s : ℝ ↦ exp (-(s * sin (log s)))
  have hl : 0 < t * u := mul_pos ht (exp_pos _)
  have hu : u < 1 := exp_lt_one_iff.mpr (by linarith [pi_pos])
  have hr : t * u < t := mul_lt_of_lt_one_right ht hu
  have hc : ContinuousOn f (Icc 0 (t * u)) := continuous_perron_integrand.mono Icc_subset_Ici_self
  have hleft : 0 < ∫ s in (0 : ℝ)..t * u, f s :=
    intervalIntegral.integral_pos hl hc (fun _ _ ↦ (exp_pos _).le)
      ⟨0, ⟨le_rfl, hl.le⟩, exp_pos _⟩
  have hi : IntervalIntegrable f volume (t * u) t :=
    ContinuousOn.intervalIntegrable_of_Icc hr.le
      (continuous_perron_integrand.mono fun _ hs ↦ hl.le.trans hs.1)
  have hright : (∫ _s in t * u..t, exp (t * u / 2)) ≤ ∫ s in t * u..t, f s := by
    apply intervalIntegral.integral_mono_on hr.le intervalIntegrable_const hi
    intro s hs
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (perron_sin_le ht n hphase hs) (hl.le.trans hs.1)
    linarith [hs.1]
  rw [intervalIntegral.integral_const, smul_eq_mul, ← mul_one_sub] at hright
  exact (lt_add_of_pos_of_le hleft hright).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable_of_Icc hl.le) hi)

/-- For positive `n`, the accumulated quadratic forcing integral in Perron's solution
has this strict lower bound at `t = exp ((2n + 11/6)π)`. The positivity assumption
specifies the index range of the sequence. The proof also works at index `n = 0`,
when the upper endpoint is still positive. -/
public theorem perron_accumulated_integral_lower (n : ℕ) (_hn : 0 < n) :
    let h := fun s : ℝ ↦ s * sin (log s)
    let t := exp ((2 * (n : ℝ) + 11 / 6) * π)
    let u := exp (-2 * π / 3)
    t * (1 - u) * exp (t * u / 2) < ∫ s in (0 : ℝ)..t, exp (-(h s)) :=
  perron_integral_lower_of_log_eq (exp_pos _) n (log_exp _)

end MathlibExt
