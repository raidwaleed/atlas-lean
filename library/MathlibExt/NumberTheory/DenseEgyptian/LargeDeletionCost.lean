/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Total cost of the large-denominator deletions

The local cardinality estimate is summable with room to spare even over all integers.
Factoring a difference of cubes bounds each reciprocal two-thirds power by the
corresponding increment of three times the cube root.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real

private theorem root_increment (k : ℕ) :
    1 / ((k + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤
      3 * (((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) - (k : ℝ) ^ (1 / 3 : ℝ)) := by
  let a := ((k + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)
  let b := (k : ℝ) ^ (1 / 3 : ℝ)
  have hroot {w : ℝ} (h : 0 ≤ w) : (w ^ (1 / 3 : ℝ)) ^ 3 = w := by
    rw [← rpow_mul_natCast h]; norm_num
  have ha : a ^ 3 = (k : ℝ) + 1 := by simpa [a] using hroot (w := ((k + 1 : ℕ) : ℝ)) (by positivity)
  have hb : b ^ 3 = k := hroot (by positivity)
  have hb₀ : 0 ≤ b := rpow_nonneg (Nat.cast_nonneg _) _
  have ha₀ : 0 < a := rpow_pos_of_pos (by positivity) _
  have hba : b ≤ a := rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (Nat.le_succ k)) (by norm_num)
  have h₂ : a ^ 2 = ((k + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp [a]; rw [← rpow_mul_natCast (by positivity)]; norm_num
  rw [← h₂]
  apply (div_le_iff₀ (sq_pos_of_pos ha₀)).mpr
  have he : (a - b) * (a ^ 2 + a * b + b ^ 2) = 1 := by nlinarith only [ha, hb]
  have hle : a ^ 2 + a * b + b ^ 2 ≤ 3 * a ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hba ha₀.le, pow_le_pow_left₀ hb₀ hba 2]
  nlinarith only [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hba), he]

private theorem sum_two_thirds (n : ℕ) :
    (∑ q ∈ Ioc 0 n, 1 / (q : ℝ) ^ (2 / 3 : ℝ)) ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    linarith only [ih, root_increment n]

/-- For `log x ≥ 1` and `Q ≤ x / (log x)^22`, the sum over `t < q ≤ Q` of the local
bounds `200 (x/q)^(2/3) (log x)^3` is at most `600 x / (log x)^4`. -/
public theorem sum_large_deletion_bounds {x : ℝ} (hx : 0 < x) (hlog : 1 ≤ log x) (t Q : ℕ)
    (hQ : (Q : ℝ) ≤ x / (log x) ^ 22) :
    (∑ q ∈ Ioc t Q, 200 * (x / q) ^ (2 / 3 : ℝ) * (log x) ^ 3) ≤
      600 * x / (log x) ^ 4 := by
  have hl₀ := zero_lt_one.trans_le hlog
  have hpow : (log x) ^ 21 ≤ (log x) ^ 22 := pow_le_pow_right₀ hlog (by decide)
  have h' := hQ.trans (div_le_div_of_nonneg_left hx.le (pow_pos hl₀ 21) hpow)
  have hQr := rpow_le_rpow (Nat.cast_nonneg _) h' (by norm_num : 0 ≤ (1 / 3 : ℝ))
  rw [div_rpow hx.le (pow_nonneg hl₀.le 21), ← rpow_natCast_mul hl₀.le,
    show (21 : ℕ) * (1 / 3 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, rpow_natCast] at hQr
  let c := 200 * x ^ (2 / 3 : ℝ) * (log x)^3
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hs : (∑ q ∈ Ioc t Q, 1 / (q : ℝ) ^ (2 / 3 : ℝ)) ≤ 3 * (Q : ℝ) ^ (1 / 3 : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc (Nat.zero_le t) le_rfl)
      (fun _ _ _ ↦ by positivity)).trans (sum_two_thirds Q)
  have hjoin : x ^ (2 / 3 : ℝ) * x ^ (1 / 3 : ℝ) = x := by rw [← rpow_add hx]; norm_num
  calc
    _ = c * ∑ q ∈ Ioc t Q, 1 / (q : ℝ) ^ (2 / 3 : ℝ) := by
      rw [mul_sum]; apply sum_congr rfl
      intro q _; rw [div_rpow hx.le (Nat.cast_nonneg _)]; dsimp [c]; ring
    _ ≤ c * (3 * (Q : ℝ) ^ (1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left hs hc
    _ ≤ c * (3 * (x ^ (1 / 3 : ℝ) / (log x)^7)) := by gcongr
    _ = _ := by dsimp [c]; field_simp; linear_combination 600 * hjoin

end MathlibExt.NumberTheory.DenseEgyptian
