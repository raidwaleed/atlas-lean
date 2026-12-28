/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound
import MathlibExt.NumberTheory.PrimeCounting.PrimeLogPartialSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocal prime mass between two fixed powers

Partial summation and Chebyshev bounds give a uniform positive lower bound on the
sum of `1 / p` for primes between `X^a` and `X^b` when `0 < a < b`.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Filter Topology Real MeasureTheory Chebyshev

private lemma theta_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ theta t / t ^ 2) volume a b := by
  simp_rw [div_eq_mul_inv]
  apply theta_mono.intervalIntegrable.mul_continuousOn
  apply (continuousOn_id.pow 2).inv₀
  intro t ht
  exact pow_ne_zero 2 (ha.trans_le ((Set.uIcc_of_le hab ▸ ht).1)).ne'

private lemma weighted_band_lower {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    (log b - log a) / 3 - log 4 ≤
      ∑ p ∈ Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊, log p / p := by
  have ha₀ : 0 < a := by linarith
  have hb₀ := ha₀.trans_le hab
  have hA := sum_log_div_prime_eq_theta_div_add_integral a
  have hB := sum_log_div_prime_eq_theta_div_add_integral b
  rw [← intervalIntegral.integral_of_le (show 1 ≤ a by linarith)] at hA
  rw [← intervalIntegral.integral_of_le (show 1 ≤ b by linarith)] at hB
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (theta_integrable zero_lt_one (show 1 ≤ a by linarith)) (theta_integrable ha₀ hab)
  have hsub := sum_sdiff (f := fun p : ℕ ↦ log p / p) (Nat.primesLE_mono (Nat.floor_mono hab))
  have hmono : (∫ t in a..b, (1 / 3 : ℝ) * t⁻¹) ≤ ∫ t in a..b, theta t / t ^ 2 := by
    refine intervalIntegral.integral_mono_on hab ?_ (theta_integrable ha₀ hab) ?_
    · exact (continuousOn_const.mul (continuousOn_id.inv₀ fun t ht ↦
        (ha₀.trans_le ((Set.uIcc_of_le hab ▸ ht).1)).ne')).intervalIntegrable
    · intro t ht
      have ht₀ := ha₀.trans_le ht.1
      have hθ := MetaMathlibExt.chebyshev_theta_gt_one_third t (ha.trans ht.1)
      apply (le_div_iff₀ (sq_pos_of_pos ht₀)).mpr
      calc
        1 / 3 * t⁻¹ * t ^ 2 = t / 3 := by field_simp
        _ ≤ theta t := hθ.le
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha₀ hb₀,
    log_div hb₀.ne' ha₀.ne'] at hmono
  have hu : theta a / a ≤ log 4 := (div_le_iff₀ ha₀).mpr (theta_le_log4_mul_x ha₀.le)
  have hl := div_nonneg (theta_nonneg b) hb₀.le
  linarith

/-- For fixed `0 < a < b` the primes `X^a < p ≤ X^b` eventually have reciprocal sum
at least `(b − a) / (6b)`. No asymptotic formula for that sum is needed. -/
public theorem eventually_prime_band_reciprocal {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ x : ℝ in atTop, (b - a) / (6 * b) ≤
      ∑ p ∈ Nat.primesLE ⌊x ^ b⌋₊ \ Nat.primesLE ⌊x ^ a⌋₊, (1 : ℝ) / p := by
  have hb := ha.trans hab
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_rpow_atTop ha).eventually_ge_atTop 3,
    tendsto_log_atTop.eventually_ge_atTop (6 * log 4 / (b - a))] with x hx hxa hlog
  have hx₀ := zero_lt_one.trans hx
  have hlx := log_pos hx
  have hpow := rpow_le_rpow_of_exponent_le hx.le hab.le
  have hlow := weighted_band_lower hxa hpow
  rw [log_rpow hx₀, log_rpow hx₀] at hlow
  have hsum : (∑ p ∈ Nat.primesLE ⌊x ^ b⌋₊ \ Nat.primesLE ⌊x ^ a⌋₊, log p / p) ≤
      (b * log x) * ∑ p ∈ Nat.primesLE ⌊x ^ b⌋₊ \ Nat.primesLE ⌊x ^ a⌋₊, (1 : ℝ) / p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hmem := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    have hpx := (Nat.cast_le.mpr hmem.1).trans (Nat.floor_le (rpow_nonneg hx₀.le b))
    have ht := log_le_log (show (0 : ℝ) < p by exact_mod_cast hmem.2.pos) hpx
    rw [log_rpow hx₀] at ht
    simpa only [div_eq_mul_inv, one_mul] using
      div_le_div_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) p)
  have herr := (div_le_iff₀ (sub_pos.mpr hab)).mp hlog
  calc
    (b - a) / (6 * b) = ((b - a) * log x / 6) / (b * log x) := by field_simp
    _ ≤ _ := (div_le_iff₀ (mul_pos hb hlx)).mpr (by linarith only [hlow, hsum, herr])

end MathlibExt.NumberTheory.DenseEgyptian
