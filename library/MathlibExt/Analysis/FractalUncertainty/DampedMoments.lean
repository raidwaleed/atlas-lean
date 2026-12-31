/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.JetWeight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Moments under logarithmic exponential damping

Above a fixed multiple of the scale for order `n`, damping absorbs the whole power of
the excess ratio. The multiple is independent of the order.
-/

open Real

namespace FractalUncertainty

private lemma log_excess {c t : ℝ} (hc : 0 < c) (ht : exp (1 + 10 / c) < t) :
    log t * (2 + log t) ≤ c * t := by
  have ht0 := (exp_pos _).trans ht
  have hl := log_lt_log (exp_pos _) ht
  rw [log_exp] at hl
  have hl0 : 0 ≤ log t := by linarith [show 0 < 10 / c by positivity]
  have h₂ := pow_div_factorial_le_exp (log t) hl0 2
  have h₃ := pow_div_factorial_le_exp (log t) hl0 3
  rw [exp_log ht0] at h₂ h₃
  norm_num [Nat.factorial] at h₂ h₃
  have ha : 10 ≤ c * log t := by
    rw [mul_comm, ← div_le_iff₀ hc]
    linarith
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 10)
  refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ log t * (2 + log t))).trans ?_
  have hb : log t * (log t * (2 + log t)) ≤ 10 * t := by linarith
  linarith [mul_le_mul_of_nonneg_left hb hc.le]

private lemma absorb_excess {c t : ℝ} (hc : 0 < c) (ht : exp (1 + 10 / c) < t) (n : ℕ) :
    (n : ℝ) * log t ≤ c * (t * jetScale n / log (t * jetScale n)) := by
  let x : ℝ := n + 1
  have hx : 1 ≤ x := by simp [x]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hl := log_nonneg hx
  have ht1 : 1 < t := (one_lt_exp_iff.mpr (by positivity)).trans ht
  have ht0 := zero_lt_one.trans ht1
  have hlt := log_pos ht1
  have hs : 1 ≤ jetScale n := one_le_mul_of_one_le_of_one_le hx (le_add_of_nonneg_right hl)
  have hp := log_pos (one_lt_mul_of_lt_of_le ht1 hs)
  have hr : log (t * jetScale n) ≤ (2 + log t) * (1 + log x) := by
    change log (t * (x * (1 + log x))) ≤ _
    rw [log_mul ht0.ne' (by positivity), log_mul hx0.ne' (by positivity)]
    linarith [log_le_self (by positivity : 0 ≤ 1 + log x), mul_nonneg hlt.le hl]
  rw [← mul_div_assoc, le_div_iff₀ hp]
  calc
    _ ≤ x * log t * ((2 + log t) * (1 + log x)) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ = log t * (2 + log t) * jetScale n := by unfold jetScale x; ring
    _ ≤ _ := by
      rw [← mul_assoc c]
      exact mul_le_mul_of_nonneg_right (log_excess hc ht) (by linarith)

/-- For `c > 0`, if `r ≥ 0`, `z ≤ 0`, and `z ≤ -c * (r / log r)` for `r ≥ 2`, the
moments `(2πr)^n exp z` are bounded by `jetWeight A n` for a single positive `A` depending
only on `c`. -/
public theorem exists_jetWeight_bound {c : ℝ} (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ r z : ℝ, 0 ≤ r → z ≤ 0 → (2 ≤ r → z ≤ -(c * (r / log r))) →
      ∀ n : ℕ, (2 * π * r) ^ n * exp z ≤ jetWeight A n := by
  let M := exp (1 + 10 / c)
  have hM : 2 ≤ M := by
    unfold M
    linarith [add_one_le_exp (1 + 10 / c), show 0 < 10 / c by positivity]
  have hM0 : 0 < M := by linarith
  refine ⟨2 * π * M, by positivity, ?_⟩
  intro r z hr hz hd n
  have hs := jetScale_pos n
  unfold jetWeight
  rw [mul_assoc (2 * π)]
  by_cases h : r ≤ M * jetScale n
  · exact (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr hz)).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h (by positivity)) _)
  let t := r / jetScale n
  have ht : M < t := (lt_div_iff₀ hs).mpr (lt_of_not_ge h)
  have ht0 : 0 < t := by linarith
  have he : t * jetScale n = r := div_mul_cancel₀ r hs.ne'
  have h₁ := absorb_excess hc ht n
  rw [he] at h₁
  have hs1 : 1 ≤ jetScale n := by simpa [jetScale] using jetScale_mono (Nat.zero_le n)
  have hr2 : 2 ≤ r := (le_mul_of_one_le_right (by norm_num) hs1).trans
    ((mul_le_mul_of_nonneg_right hM hs.le).trans (lt_of_not_ge h).le)
  have h₂ : t ^ n * exp z ≤ 1 := by
    rw [← exp_log ht0, ← exp_nat_mul, ← exp_add, exp_le_one_iff]
    linarith [hd hr2]
  rw [show 2 * π * r = (2 * π * jetScale n) * t by rw [← he]; ring, mul_pow, mul_assoc]
  refine (mul_le_of_le_one_right (by positivity) h₂).trans ?_
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hs.le (by linarith)) (by positivity)) _

end FractalUncertainty
