/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The large-prime-power cutoff

At `z = x / (log x)^22`, proper prime powers make a negligible contribution to
reciprocal weights. The estimate uses `ψ − θ` rather than unique factorization into
a large prime power, which would fail for powers of the same prime.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Real Chebyshev

/-- The upper prime-power cutoff `x / (log x)^22` used before the large deletions. -/
@[expose] public noncomputable def largePowerCutoff (x : ℝ) := x / (log x) ^ 22

private theorem log_pow_le_sqrt (k : ℕ) : ∀ᶠ x : ℝ in atTop, (log x) ^ k ≤ √x := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := 1 / 2) (by norm_num)).bound zero_lt_one
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx₁
  simpa only [rpow_natCast, one_mul, norm_eq_abs, abs_of_nonneg (pow_nonneg (log_pos hx₁).le k),
    ← sqrt_eq_rpow, abs_of_nonneg (sqrt_nonneg x)] using hx

/-- Eventually the cutoff is between `√x` and `x`. -/
public theorem eventually_largePowerCutoff_bounds : ∀ᶠ x : ℝ in atTop,
    √x ≤ largePowerCutoff x ∧ largePowerCutoff x ≤ x := by
  filter_upwards [log_pow_le_sqrt 22, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1 : ℝ)] with x hp hl hx
  have hx₀ := zero_lt_one.trans hx
  have hs := sqrt_nonneg x
  refine ⟨(le_div_iff₀ (pow_pos (log_pos hx) 22)).mpr ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hp hs).trans_eq (mul_self_sqrt hx₀.le)
  · exact div_le_self hx₀.le (one_le_pow₀ hl)

/-- The large-prime-power cutoff tends to infinity. -/
public theorem tendsto_largePowerCutoff : Tendsto largePowerCutoff atTop atTop :=
  tendsto_atTop_mono' atTop (eventually_largePowerCutoff_bounds.mono fun _ h ↦ h.1)
    tendsto_sqrt_atTop

/-- For `x > 1`, the logarithm of the cutoff is `log x − 22 log(log x)`. -/
public theorem log_largePowerCutoff {x : ℝ} (hx : 1 < x) :
    log (largePowerCutoff x) = log x - 22 * log (log x) := by
  rw [largePowerCutoff, log_div (zero_lt_one.trans hx).ne' (pow_ne_zero _ (log_pos hx).ne'),
    log_pow]
  norm_num

/-- The weighted contribution from proper powers, normalized by the large cutoff, is
eventually at most `2 / log x`. -/
public theorem eventually_proper_power_error : ∀ᶠ x : ℝ in atTop,
    (psi x - theta x) / largePowerCutoff x ≤ 2 / log x := by
  filter_upwards [log_pow_le_sqrt 24, eventually_gt_atTop (1 : ℝ)] with x hp hx
  have hx₀ := zero_lt_one.trans hx
  have hl := log_pos hx
  have hz : 0 < largePowerCutoff x := div_pos hx₀ (pow_pos hl 22)
  apply (div_le_div_iff₀ hz hl).mpr
  refine (mul_le_mul_of_nonneg_right (psi_sub_theta_le hx.le) hl.le).trans ?_
  unfold largePowerCutoff
  field_simp
  have ht := mul_le_mul_of_nonneg_left hp (sqrt_nonneg x)
  rw [mul_self_sqrt hx₀.le] at ht
  nlinarith only [ht]

end MathlibExt.NumberTheory.DenseEgyptian
