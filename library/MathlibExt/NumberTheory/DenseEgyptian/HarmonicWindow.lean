/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic sums with real interval endpoints

The error estimate allows the lower endpoint to be less than one. This matters when
the integers in a large-denominator interval are restricted to multiples of a large prime.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real

private theorem harmonic_floor_error {x : ℝ} (hx : 0 < x) :
    |(harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant| ≤ 2 / x := by
  by_cases h₁ : 1 ≤ x
  · let n := ⌊x⌋₊
    have hn : 1 ≤ n := Nat.le_floor (by simpa using h₁)
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ := zero_lt_one.trans_le hn₁
    have hf : (n : ℝ) ≤ x := Nat.floor_le hx.le
    have hg : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hlow := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
    simp only [eulerMascheroniSeq', (show n ≠ 0 by omega), ite_false] at hlow
    have hhigh := eulerMascheroniSeq_lt_eulerMascheroniConstant n
    change (harmonic n : ℝ) - log ((n : ℝ) + 1) < eulerMascheroniConstant at hhigh
    have hgap : log ((n : ℝ) + 1) - log n ≤ 1 / n := by
      rw [← log_div (by positivity) hn₀.ne']
      exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)
    have hsmall : 1 / (n : ℝ) ≤ 2 / x := (div_le_div_iff₀ hn₀ hx).mpr (by linarith)
    have hlog₁ := log_le_log hn₀ hf
    have hlog₂ := log_le_log hx hg.le
    change |(harmonic n : ℝ) - log x - eulerMascheroniConstant| ≤ _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Nat.floor_eq_zero.mpr (lt_of_not_ge h₁), harmonic_zero, Rat.cast_zero, zero_sub]
    have hlog := log_le_sub_one_of_pos (one_div_pos.mpr hx)
    rw [log_div one_ne_zero hx.ne', log_one, zero_sub] at hlog
    have hγ₁ := one_half_lt_eulerMascheroniConstant
    have hγ₂ := eulerMascheroniConstant_lt_two_thirds
    have hi : 1 ≤ 1 / x := (le_div_iff₀ hx).mpr (by linarith)
    have hl := log_nonpos hx.le (le_of_not_ge h₁)
    rw [show (2 : ℝ) / x = 2 * (1 / x) by ring]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem harmonic_Ioc (u v : ℕ) (huv : u ≤ v) :
    (∑ n ∈ Ioc u v, (1 : ℝ) / n) = (harmonic v : ℝ) - harmonic u := by
  have hpref (w : ℕ) : (harmonic w : ℝ) = ∑ n ∈ Ioc 0 w, (1 : ℝ) / n := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, ← Icc_add_one_left_eq_Ioc]
    simp only [zero_add, one_div, Rat.cast_inv, Rat.cast_natCast]
  rw [hpref, hpref, eq_sub_iff_add_eq, add_comm]
  exact sum_Ioc_consecutive _ (Nat.zero_le u) huv

/-- If `0 < u ≤ v`, the reciprocal sum on the natural interval `(u,v]` differs
from `log v − log u` by at most `4/u`. -/
public theorem harmonic_interval_error {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    |(∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, (1 : ℝ) / n) - (log v - log u)| ≤ 4 / u := by
  rw [harmonic_Ioc _ _ (Nat.floor_mono huv)]
  have hv := hu.trans_le huv
  have h₁ := abs_le.mp (harmonic_floor_error hu)
  have h₂ := abs_le.mp (harmonic_floor_error hv)
  have hle : 2 / v ≤ 2 / u := div_le_div_of_nonneg_left (by norm_num) hu huv
  rw [show (4 : ℝ) / u = 2 / u + 2 / u by ring]
  exact abs_le.mpr ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩

end MathlibExt.NumberTheory.DenseEgyptian
