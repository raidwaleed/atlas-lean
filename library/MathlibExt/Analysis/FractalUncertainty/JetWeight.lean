/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic derivative weights

The sequence `(n (1 + log n))ⁿ` with the index shifted by one is comparable up to
exponential factors to the factorial weight with one logarithm per derivative. Its
successive ratios grow only like `n log n`.
-/

open Real

namespace FractalUncertainty

/-- The logarithmic scale at derivative order `n`, shifted to be positive at zero. -/
@[expose] public noncomputable def jetScale (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * (1 + log (n + 1))

/-- Derivative majorant at order `n` and exponential scale `A`. -/
@[expose] public noncomputable def jetWeight (A : ℝ) (n : ℕ) : ℝ := (A * jetScale n) ^ n

/-- The logarithmic scale is positive even for the empty derivative. -/
public lemma jetScale_pos (n : ℕ) : 0 < jetScale n := by
  have hl := log_nonneg (show 1 ≤ (n : ℝ) + 1 by simp)
  unfold jetScale
  positivity

/-- The logarithmic scale increases with the order. -/
public lemma jetScale_mono : Monotone jetScale := by
  intro i j hij
  have h : (i : ℝ) + 1 ≤ j + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
  exact mul_le_mul h (add_le_add (le_refl 1) (log_le_log (by positivity) h))
    (add_nonneg zero_le_one (log_nonneg (by simp))) (by positivity)

private lemma scale_step (n : ℕ) :
    jetScale (n + 1) ≤ (1 + ((n : ℝ) + 1)⁻¹) ^ 2 * jetScale n := by
  let x : ℝ := n + 1
  have hx : 1 ≤ x := by simp [x]
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hl : 1 + log (x + 1) ≤ (1 + x⁻¹) * (1 + log x) := by
    have hh := log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    rw [log_div (by positivity) hx'.ne', add_div, div_self hx'.ne', one_div] at hh
    linarith [mul_nonneg (inv_nonneg.mpr hx'.le) (log_nonneg hx)]
  unfold jetScale
  rw [Nat.cast_succ]
  change (x + 1) * (1 + log (x + 1)) ≤ (1 + x⁻¹) ^ 2 * (x * (1 + log x))
  refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ x + 1)).trans_eq ?_
  field_simp

/-- For `A > 0`, the successive weight ratio is at most `A exp(1)² jetScale (n+1)`. -/
public lemma jetWeight_succ_le {A : ℝ} (hA : 0 < A) (n : ℕ) :
    jetWeight A (n + 1) ≤ A * exp 1 ^ 2 * jetScale (n + 1) * jetWeight A n := by
  have h₁ : (1 + ((n : ℝ) + 1)⁻¹) ^ n ≤ exp 1 := by
    have h₂ := Real.one_add_inv_pow_le_exp (n := n + 1)
    rw [Nat.cast_succ] at h₂
    exact (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Nat.le_succ n)).trans h₂
  have hpos := jetScale_pos n
  have hpos' := jetScale_pos (n + 1)
  have he : (A * jetScale (n + 1)) ^ n ≤ exp 1 ^ 2 * (A * jetScale n) ^ n := by
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (scale_step n) hA.le) n).trans ?_
    rw [mul_left_comm A, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)
  unfold jetWeight
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ A * jetScale (n + 1))).trans_eq
    (by ring)

/-- Divergence of the reciprocal logarithmic scale, by condensation. -/
public theorem not_summable_inv_jetScale : ¬Summable (fun n ↦ (jetScale n)⁻¹) := by
  let f := fun n : ℕ ↦ 1 / ((n : ℝ) * (1 + log n))
  have hf (n : ℕ) : 0 ≤ f n := by
    have hn := log_natCast_nonneg n
    unfold f
    positivity
  have hm : ∀ ⦃m n⦄, 0 < m → m ≤ n → f n ≤ f m := by
    intro m n hm hmn
    have hx : (0 : ℝ) < m := by exact_mod_cast hm
    have hy : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hl := log_natCast_nonneg m
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hy (add_le_add (le_refl 1) (log_le_log hx hy)) (by positivity)
        (hx.le.trans hy))
  intro h
  have hs : Summable f := (summable_nat_add_iff 1).mp (by
    simpa only [f, Nat.cast_add, Nat.cast_one, jetScale, one_div] using h)
  have hc := (summable_condensed_iff_of_nonneg hf hm).mpr hs
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hc
  have hn : 0 < (2 : ℝ) ^ n := by positivity
  simp only [f, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  rw [← mul_div_assoc, mul_div_mul_left _ _ hn.ne']
  have hl := log_nonneg (by norm_num : 1 ≤ (2 : ℝ))
  refine one_div_le_one_div_of_le (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
    (Nat.cast_nonneg (α := ℝ) n)]

end FractalUncertainty
