/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.DenseEgyptian.Parameter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The count reserved for small prime powers

Twice the number of prime powers up to the fifth root of the cutoff is negligible
even on the scale `x / log x`.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Real Asymptotics Finset

local notation "L" => (fun t : ℝ ↦ log (log t) / log t)
local notation "a₀" => exp (-1)
local notation "b₀" => (1 - a₀)

/-- The positive prime powers `p^ν ≤ y` with `ν ≥ 1`, counted without multiplicity. -/
@[expose] public noncomputable def primePowersLE (y : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊y⌋₊).filter IsPrimePow

/-- The number of positive prime powers at most a nonnegative real `y` is at most `y`. -/
public theorem card_primePowersLE_le {y : ℝ} (hy : 0 ≤ y) : ((primePowersLE y).card : ℝ) ≤ y := by
  have h : (primePowersLE y).card ≤ ⌊y⌋₊ := by
    simpa [primePowersLE] using (card_filter_le (Ioc 0 ⌊y⌋₊) IsPrimePow)
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hy)

private theorem fifth_root_negligible :
    (fun x : ℝ ↦ x ^ (1 / 5 : ℝ)) =o[atTop] (fun x ↦ x / log x) := by
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact fun h ↦ False.elim ((div_pos (zero_lt_one.trans hx) (log_pos hx)).ne' h)
  · apply (isLittleO_log_rpow_atTop (show 0 < (4 / 5 : ℝ) by norm_num)).tendsto_div_nhds_zero.congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx₀ := zero_lt_one.trans hx
    rw [show (4 / 5 : ℝ) = 1 - 1 / 5 by norm_num, rpow_sub hx₀, rpow_one]
    field_simp [hx₀.ne', (log_pos hx).ne', (rpow_pos_of_pos hx₀ (1 / 5)).ne']

local notation "X" => (fun k : ℕ ↦ denominatorScale (k : ℝ))

private theorem tendsto_cutoff : Tendsto X atTop atTop :=
  tendsto_denominatorScale_atTop.comp tendsto_natCast_atTop_atTop

/-- The number of denominators left from `k` after reserving two per prime power up to
the fifth root of the corrected cutoff; subtraction is in `ℕ`.

Source: [G. Martin, *Denser Egyptian fractions* (p. 236, after (9))][martin2000denser]. -/
@[expose] public noncomputable def largeDenominatorBudget (k : ℕ) : ℕ :=
  k - 2 * (primePowersLE ((X k) ^ (1 / 5 : ℝ))).card

private theorem budget_loss_negligible :
    (fun k : ℕ ↦ (k : ℝ) - largeDenominatorBudget k) =o[atTop] (fun k ↦ X k / log (X k)) := by
  apply Asymptotics.IsBigO.trans_isLittleO _ (fifth_root_negligible.comp_tendsto tendsto_cutoff)
  apply IsBigO.of_bound 2
  filter_upwards [tendsto_cutoff.eventually_gt_atTop 0] with k hx
  let y := X k ^ (1 / 5 : ℝ)
  have hy : 0 < y := rpow_pos_of_pos hx _
  have hc := card_primePowersLE_le hy.le
  have hk : (k : ℝ) ≤ largeDenominatorBudget k + 2 * ((primePowersLE y).card : ℝ) := by
    exact_mod_cast (show k ≤ largeDenominatorBudget k + 2 * (primePowersLE y).card by
      dsimp [largeDenominatorBudget, y]; omega)
  have hR : (largeDenominatorBudget k : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le ..)
  change ‖(k : ℝ) - largeDenominatorBudget k‖ ≤ 2 * ‖y‖
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hR), Real.norm_eq_abs, abs_of_pos hy]
  linarith

private theorem budget_error :
    (fun k : ℕ ↦ (largeDenominatorBudget k : ℝ) - (b₀ * X k - 22 * b₀ * X k * L (X k)) -
      3 * a₀ * X k * L (X k)) =o[atTop] (fun k ↦ X k / log (X k)) := by
  apply ((denominatorScale_card_error.comp_tendsto tendsto_natCast_atTop_atTop).sub
    budget_loss_negligible).congr_left
  intro k
  dsimp only [Function.comp_apply]
  ring

private theorem inverse_log_negligible :
    (fun x : ℝ ↦ x / log x) =o[atTop] (fun x ↦ x * L x) := by
  have good := (tendsto_log_atTop.eventually_gt_atTop 1).and (eventually_gt_atTop (1 : ℝ))
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [good] with x h
    exact fun hz ↦ False.elim ((mul_pos (zero_lt_one.trans h.2)
      (div_pos (log_pos h.1) (zero_lt_one.trans h.1))).ne' hz)
  · apply (tendsto_log_atTop.comp tendsto_log_atTop).inv_tendsto_atTop.congr'
    filter_upwards [good] with x h
    change (log (log x))⁻¹ = (x / log x) / (x * (log (log x) / log x))
    field_simp [(zero_lt_one.trans h.2).ne', (log_pos h.2).ne', (log_pos h.1).ne']

private theorem log_error_lt {f : ℕ → ℝ} (h : f =O[atTop] (fun k ↦ X k / log (X k))) :
    ∀ᶠ k in atTop, |f k| < a₀ * X k * L (X k) := by
  have hs := h.trans_isLittleO (inverse_log_negligible.comp_tendsto tendsto_cutoff)
  filter_upwards [hs.bound (half_pos (exp_pos (-1))), tendsto_cutoff.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_cutoff).eventually_gt_atTop 1] with k he hx hlog
  change 1 < log (X k) at hlog
  have hg : 0 < X k * L (X k) :=
    mul_pos (zero_lt_one.trans hx) (div_pos (log_pos hlog) (log_pos hx))
  change ‖f k‖ ≤ a₀ / 2 * ‖X k * L (X k)‖ at he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hg] at he
  exact he.trans_lt (by rw [mul_assoc]; exact mul_lt_mul_of_pos_right (half_lt_self (exp_pos _)) hg)

/-- For all sufficiently large `k`, the corrected cutoff `x` and the natural-number budget
`R` obey equation (8) for reciprocal sum one.

Source: [G. Martin, *Denser Egyptian fractions* (pp. 235–236, (8)–(9))][martin2000denser]. -/
public theorem eventually_budget_window : ∀ᶠ k : ℕ in atTop,
    |b₀ * X k - (22 * b₀ - 3 * a₀) * X k * L (X k) - largeDenominatorBudget k| <
      a₀ * X k * L (X k) := by
  filter_upwards [log_error_lt budget_error.isBigO] with k h
  convert (abs_neg _).trans_lt h using 2
  ring

/-- If a retained count `N` has error `O(x / log x)` from `b x − 22 b x L(x)`,
where `L(x) = log(log x) / log x` and `b = 1 − exp(−1)`, then the number of
fillers required is `3 exp(−1) x L(x) + O(x / log x)`. -/
public theorem filler_count_estimate (N : ℕ → ℕ)
    (hN : (fun k ↦ (N k : ℝ) - (b₀ * X k - 22 * b₀ * X k * L (X k))) =O[atTop]
      (fun k ↦ X k / log (X k))) :
    (fun k ↦ ((largeDenominatorBudget k : ℝ) - N k) - 3 * a₀ * X k * L (X k)) =O[atTop]
      (fun k ↦ X k / log (X k)) := by
  apply (budget_error.isBigO.sub hN).congr_left
  intro k
  ring

/-- Under the retained-count estimate, the natural number of fillers is eventually positive
and less than `4 exp(−1) x log(log x) / log x`. -/
public theorem eventually_filler_count_bounds (N : ℕ → ℕ)
    (hN : (fun k ↦ (N k : ℝ) - (b₀ * X k - 22 * b₀ * X k * L (X k))) =O[atTop]
      (fun k ↦ X k / log (X k))) :
    ∀ᶠ k : ℕ in atTop, N k < largeDenominatorBudget k ∧
      ((largeDenominatorBudget k - N k : ℕ) : ℝ) < 4 * a₀ * X k * L (X k) := by
  filter_upwards [log_error_lt (filler_count_estimate N hN)] with k he
  obtain ⟨hlo, hhi⟩ := abs_lt.mp he
  have hpos : 0 < a₀ * X k * L (X k) := (abs_nonneg _).trans_lt he
  have hlt : N k < largeDenominatorBudget k := by
    exact_mod_cast (show (N k : ℝ) < largeDenominatorBudget k by linarith)
  refine ⟨hlt, ?_⟩
  rw [Nat.cast_sub hlt.le]
  linarith

end MathlibExt.NumberTheory.DenseEgyptian
