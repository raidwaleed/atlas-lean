/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.SmallDescent
public import MathlibExt.NumberTheory.DenseEgyptian.PrimePowerTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Costs and heights at the logarithmic threshold

The lcm telescope handles the inner part of the descent. A uniform reciprocal-square
tail handles the outer part. Chebyshev's estimate controls the lcm at `⌊log y⌋`.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Real Finset Chebyshev

private theorem floor_log_atTop : Tendsto (fun y : ℝ ↦ ⌊log y⌋₊) atTop atTop :=
  tendsto_atTop.2 fun n ↦ (tendsto_log_atTop.eventually_ge_atTop (n : ℝ)).mono fun _ h ↦
    Nat.le_floor h

private theorem sum_cost_eq {t N : ℕ} (htN : t ≤ N) :
    (∑ q ∈ Ioc 0 N, layerCost t q) = 1 - (1 : ℚ) / t.lcmUpto +
      ∑ q ∈ (Ioc t N).filter IsPrimePow, (10 : ℚ) / q ^ 2 := by
  rw [← sum_Ioc_consecutive _ (Nat.zero_le t) htN, ← sum_primePower_cost t, sum_filter, sum_filter]
  congr 1
  · exact sum_congr rfl fun q hq ↦ by simp [layerCost, (mem_Ioc.mp hq).2]
  · exact sum_congr rfl fun q hq ↦ by simp [layerCost, (mem_Ioc.mp hq).1.not_ge]

/-- With `t = ⌊log y⌋`, the total reciprocal-cost budget through `⌊y⌋` is at most
`1 + 1 / log y` for all sufficiently large `y`. -/
public theorem eventually_small_layer_cost : ∀ᶠ y : ℝ in atTop,
    ((∑ q ∈ Ioc 0 ⌊y⌋₊, layerCost ⌊log y⌋₊ q : ℚ) : ℝ) ≤ 1 + 1 / log y := by
  filter_upwards [floor_log_atTop.eventually eventually_prime_power_tail_cost,
    floor_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop (1 : ℝ)] with y htail ht hy
  let t := ⌊log y⌋₊
  have hlog := log_pos hy
  have htN : t ≤ ⌊y⌋₊ := Nat.floor_mono ((log_le_sub_one_of_pos (zero_lt_one.trans hy)).trans
    (sub_le_self _ zero_le_one))
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have htlog : log y ≤ 2 * t := by linarith [Nat.lt_floor_add_one (log y)]
  have htail' := (htail ⌊y⌋₊).trans (one_div_le_one_div_of_le hlog htlog)
  have hL : 0 ≤ (1 : ℝ) / t.lcmUpto := by positivity
  rw [sum_cost_eq htN]
  push_cast
  change 1 - 1 / (t.lcmUpto : ℝ) + _ ≤ _
  linarith only [hL, htail']

/-- The lcm through `⌊log y⌋` is at most `y²` for all sufficiently large `y`. -/
public theorem eventually_lcm_log_le_sq : ∀ᶠ y : ℝ in atTop, (⌊log y⌋₊.lcmUpto : ℝ) ≤ y ^ 2 := by
  have hlog4 : log 4 < 2 := by
    have h₂ := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num; linarith
  have hpsi : ∀ᶠ x : ℝ in atTop, psi x ≤ 2 * x := by
    filter_upwards [isLittleO_psi_sub_theta_id.bound (sub_pos.mpr hlog4),
      eventually_ge_atTop (0 : ℝ)] with x hx hx₀
    change ‖psi x - theta x‖ ≤ _ * ‖x‖ at hx
    rw [norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x)), norm_eq_abs,
      abs_of_nonneg hx₀] at hx
    linarith [theta_le_log4_mul_x hx₀]
  filter_upwards [(tendsto_natCast_atTop_atTop.comp floor_log_atTop).eventually hpsi,
    eventually_gt_atTop (1 : ℝ)] with y h hy
  apply (log_le_log_iff (Nat.cast_pos.mpr (Nat.lcmUpto_pos _))
    (sq_pos_of_pos (zero_lt_one.trans hy))).mp
  rw [← psi_eq_log_lcmUpto, log_pow]
  have hf := Nat.floor_le (log_pos hy).le
  change psi (⌊log y⌋₊ : ℝ) ≤ 2 * (⌊log y⌋₊ : ℝ) at h
  norm_num only [Nat.cast_ofNat]
  linarith

end MathlibExt.NumberTheory.DenseEgyptian
