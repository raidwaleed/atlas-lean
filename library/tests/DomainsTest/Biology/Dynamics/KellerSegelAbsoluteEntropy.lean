/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.KellerSegelAbsoluteEntropy
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Tests of the bound of the absolute entropy on the plane

* The Gaussian `u(x) = exp (-|x|²)`: here `u |log u| = |x|² u`, and the bound gives
  `∫ |x|² u ≤ 2 π log (2 π) + 2 / e`.
* The density `u = 0`: the bound is `0 ≤ 2 / e`.
-/

public section

open MeasureTheory
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted
open WantedExt.Biology.KellerSegelAbsoluteEntropyWanted

namespace DomainsTest.Biology.Dynamics.KellerSegelAbsoluteEntropy

private lemma integral_gaussian {b : ℝ} (hb : 0 < b) :
    ∫ x : Plane, Real.exp (-b * ‖x‖ ^ 2) = Real.pi / b := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, div_self (two_ne_zero' ℝ), Real.rpow_one]

private lemma integrable_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable fun x : Plane => Real.exp (-b * ‖x‖ ^ 2) := by
  by_contra h
  have := integral_gaussian hb
  rw [integral_undef h] at this
  exact (div_pos Real.pi_pos hb).ne this

private lemma integrable_moment :
    Integrable fun x : Plane => ‖x‖ ^ 2 * Real.exp (-1 * ‖x‖ ^ 2) := by
  refine ((integrable_gaussian (b := 1 / 2) (by norm_num)).const_mul 2).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := Real.add_one_le_exp (1 / 2 * ‖x‖ ^ 2)
  have h2 : Real.exp (1 / 2 * ‖x‖ ^ 2) * Real.exp (-1 * ‖x‖ ^ 2) =
      Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

-- The Gaussian.
example : ∫ x : Plane, ‖x‖ ^ 2 * Real.exp (-1 * ‖x‖ ^ 2) ≤
    2 * Real.pi * Real.log (2 * Real.pi) + 2 / Real.exp 1 := by
  have he : (fun x : Plane => Real.exp (-1 * ‖x‖ ^ 2) * Real.log (Real.exp (-1 * ‖x‖ ^ 2))) =
      fun x => -(‖x‖ ^ 2 * Real.exp (-1 * ‖x‖ ^ 2)) := by
    funext x
    rw [Real.log_exp]
    ring
  have ha : (fun x : Plane => Real.exp (-1 * ‖x‖ ^ 2) * |Real.log (Real.exp (-1 * ‖x‖ ^ 2))|) =
      fun x => ‖x‖ ^ 2 * Real.exp (-1 * ‖x‖ ^ 2) := by
    funext x
    rw [Real.log_exp, neg_one_mul, abs_neg, abs_of_nonneg (sq_nonneg _), mul_comm]
  have h := (integral_mul_abs_log_le (fun x => Real.exp (-1 * ‖x‖ ^ 2))
    (fun x => (Real.exp_pos _).le) (integrable_gaussian one_pos) integrable_moment
    (by rw [he]; exact integrable_moment.neg)).2
  rw [he, ha, integral_neg, mass, integral_gaussian one_pos] at h
  linarith

-- The zero density.
example : Integrable (fun _ : Plane => (0 : ℝ) * |Real.log 0|) ∧ (0 : ℝ) ≤ 2 / Real.exp 1 := by
  have h := integral_mul_abs_log_le (fun _ => 0) (fun _ => le_rfl) (integrable_zero _ _ _)
    (by simp) (by simp)
  refine ⟨h.1, ?_⟩
  simpa [mass] using h.2

end DomainsTest.Biology.Dynamics.KellerSegelAbsoluteEntropy
