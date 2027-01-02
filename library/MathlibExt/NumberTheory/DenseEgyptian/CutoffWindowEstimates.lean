/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.ProperExceptions
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Size and reciprocal deficit of the initial large-denominator set

At cutoff `x/(log x)^22`, the prime-only count gives the main term. The contribution
of all remaining proper-power exceptions is absorbed by the stated error.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Real Filter Topology Asymptotics Chebyshev

local notation "a₀" => exp (-1)
local notation "b₀" => (1 - a₀)
local notation "L" => (fun x : ℝ ↦ log (log x) / log x)
local notation "S" => (fun x : ℝ ↦ ∑ p ∈ largePrimes x, (1 : ℝ) / p)

private theorem prime_count_bound : ∀ᶠ x : ℝ in atTop,
    ((largePrimes x).card : ℝ) ≤ (log 4 + 1) * (x / log x) := by
  filter_upwards [eventually_primeCounting_le (ε := 1) zero_lt_one] with x h
  have hsub : largePrimes x ⊆ Nat.primesLE ⌊x⌋₊ := fun p hp ↦
    Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have hc := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  exact (Nat.cast_le.mpr hc).trans (h.trans_eq (by ring))

private theorem prime_mass_bound : ∀ᶠ x : ℝ in atTop,
    |S x - 22 * L x| ≤ (1040 + 2 * log 4) / log x := by
  filter_upwards [eventually_large_prime_mass, eventually_gt_atTop (1 : ℝ)] with x h hx
  have hl := log_pos hx
  apply (le_div_iff₀ hl).mpr
  have hmul : (S x - 22 * L x) * log x = log x * S x - 22 * log (log x) := by
    change (S x - 22 * (log (log x) / log x)) * log x = _
    field_simp
  calc
    _ = |(S x - 22 * L x) * log x| := by rw [abs_mul, abs_of_pos hl]
    _ ≤ _ := hmul ▸ h

/-- For `a = exp(−1)`, `b = 1 − a`, and `L(x) = log(log x)/log x`, the initial
cutoff window `(a x,x]` has cardinality `b x − 22 b x L(x) + O(x/log x)`.

Source: [G. Martin, *Denser Egyptian fractions* (p. 247, equation (24))][martin2000denser]. -/
public theorem cutoffWindow_card_estimate :
    (fun x : ℝ ↦ ((cutoffWindow (a₀ * x) x).card : ℝ) - (b₀ * x - 22 * b₀ * x * L x))
      =O[atTop] (fun x ↦ x / log x) := by
  let C := 1040 + 2 * log 4
  let P := log 4 + 1
  let E := 2 / log 2
  apply IsBigO.of_bound (1 + P + E + b₀ * C)
  filter_upwards [prime_mass_bound, prime_count_bound, eventually_exception_count,
    eventually_largePowerCutoff_bounds, tendsto_largePowerCutoff.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with x hS hP hE hz hZ hx
  let u := a₀ * x
  have hx₀ := zero_lt_one.trans hx
  have hu : 0 < u := mul_pos (exp_pos _) hx₀
  have hux : u ≤ x := mul_le_of_le_one_left hx₀.le (exp_le_one_iff.mpr (by norm_num))
  have hl := log_pos hx
  have h₁ : 1 ≤ x / log x := (le_div_iff₀ hl).mpr (by linarith [log_le_sub_one_of_pos hx₀])
  have htotal : ((cutoffWindow u x).card : ℝ) + (primeRemoved u x).card +
      (properExceptions u x).card = (integerWindow u x).card := by
    exact_mod_cast (cutoff_partition_card (u := u) hZ)
  have hwin := abs_le.mp (integerWindow_card_error hu.le hux)
  have hprime := abs_le.mp (primeRemoved_card_error hu.le hx₀ hux hz.1)
  have hexc := hE u hu.le
  have hpos := Nat.cast_nonneg (α := ℝ) (properExceptions u x).card
  have hmul : |(x - u) * (S x - 22 * L x)| ≤ b₀ * C * (x / log x) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hux)]
    exact (mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hux)).trans_eq (by dsimp only [u, C]; ring)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hmul
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos (div_pos hx₀ hl)]
  change |((cutoffWindow u x).card : ℝ) - _| ≤ _
  change ((largePrimes x).card : ℝ) ≤ P * (x / log x) at hP
  change ((properExceptions u x).card : ℝ) ≤ E * (x / log x) at hexc
  change -(↑(largePrimes x).card : ℝ) ≤ (primeRemoved u x).card - (x-u)*S x ∧
    (primeRemoved u x).card - (x-u)*S x ≤ (largePrimes x).card at hprime
  dsimp only [u] at hwin hprime hlo hhi htotal hexc hpos ⊢
  exact abs_le.mpr ⟨by linarith [hwin.1, hprime.2], by linarith [hwin.2, hprime.1]⟩

/-- For `a = exp(−1)` the reciprocal deficit of the initial window `(a x,x]` after the
large prime-power cutoff is `22 log(log x) / log x + O(1/log x)`.

Source: [G. Martin, *Denser Egyptian fractions* (pp. 247–248, equation (25))][martin2000denser]. -/
public theorem cutoffWindow_mass_estimate :
    (fun x : ℝ ↦ ((1 - ∑ n ∈ cutoffWindow (a₀ * x) x, (1 : ℚ) / n : ℚ) : ℝ) - 22 * L x)
      =O[atTop] (fun x ↦ 1 / log x) := by
  let C := 1040 + 2 * log 4
  let P := log 4 + 1
  let E := 2 / log 2
  apply IsBigO.of_bound (4 / a₀ + 4 * P / a₀ + E / a₀ + C)
  filter_upwards [prime_mass_bound, prime_count_bound, eventually_exception_count,
    eventually_largePowerCutoff_bounds, tendsto_largePowerCutoff.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with x hS hP hE hz hZ hx
  let u := a₀ * x
  let mass := fun s : Finset ℕ ↦ ∑ n ∈ s, (1 : ℝ) / n
  have ha := exp_pos (-1)
  have hx₀ := zero_lt_one.trans hx
  have hu : 0 < u := mul_pos ha hx₀
  have hux : u ≤ x := mul_le_of_le_one_left hx₀.le (exp_le_one_iff.mpr (by norm_num))
  have hl := log_pos hx
  have hlogid : log x - log u = 1 := by
    rw [show u = a₀ * x from rfl, log_mul ha.ne' hx₀.ne', log_exp]
    ring
  have hw := harmonic_interval_error hu hux
  change |mass (integerWindow u x) - (log x - log u)| ≤ _ at hw
  rw [hlogid] at hw
  have hwsmall : 4 / u ≤ 4 / a₀ / log x := calc
    _ = 4 / a₀ / x := by dsimp [u]; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hl (by linarith [log_le_sub_one_of_pos hx₀])
  have hpr := primeRemoved_mass_error hu hux hz.1
  change |mass (primeRemoved u x) - (log x - log u) * S x| ≤ _ at hpr
  rw [hlogid, one_mul] at hpr
  have hprsmall : (largePrimes x).card * (4 / u) ≤ 4 * P / a₀ / log x :=
    (mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ (4 : ℝ) / u)).trans_eq (by
      dsimp only [P, u]; field_simp)
  have hexc : mass (properExceptions u x) ≤ E / a₀ / log x := calc
    _ ≤ ∑ _ ∈ properExceptions u x, 1 / u := sum_le_sum fun n hn ↦
      one_div_le_one_div_of_le hu
        ((mem_integerWindow hu.le hx₀.le).mp (Finset.mem_sdiff.mp hn).1).1.le
    _ = ((properExceptions u x).card : ℝ) * (1 / u) := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (hE _ hu.le) (one_div_pos.mpr hu).le).trans_eq (by
      dsimp only [E, u]; field_simp)
  have hexc₀ : 0 ≤ mass (properExceptions u x) := sum_nonneg fun _ _ ↦ by positivity
  have htotal : mass (cutoffWindow u x) + mass (primeRemoved u x) + mass (properExceptions u x) =
      mass (integerWindow u x) := cutoff_partition_sum hZ _
  have h₁ := abs_le.mp (hw.trans hwsmall)
  have h₂ := abs_le.mp (hpr.trans hprsmall)
  change |S x - 22 * L x| ≤ C / log x at hS
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hS
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos (one_div_pos.mpr hl)]
  simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast]
  change |1 - mass (cutoffWindow u x) - 22 * L x| ≤ _
  simp only [div_eq_mul_inv] at h₁ h₂ hexc hs₁ hs₂ ⊢
  exact abs_le.mpr ⟨by linarith [h₁.2, h₂.1], by linarith [h₁.1, h₂.2]⟩

end MathlibExt.NumberTheory.DenseEgyptian
