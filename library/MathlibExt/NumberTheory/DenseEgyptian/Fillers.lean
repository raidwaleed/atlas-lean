/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.PrimePowerBudget
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Filling to the prescribed cardinality

A supply of positive density below the retained interval yields an exact-size set of
fillers. Its reciprocal mass is bounded by eight times the logarithmic correction.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Real Asymptotics Finset

local notation "L" => (fun t : ℝ ↦ log (log t) / log t)
local notation "X" => (fun k : ℕ ↦ denominatorScale (k : ℝ))
local notation "a₀" => exp (-1)
local notation "b₀" => (1 - a₀)

private theorem filler_mass {x : ℝ} (hx : 0 < x) {s : Finset ℕ}
    (hc : (s.card : ℝ) ≤ 4 * a₀ * x * L x) (hm : ∀ n ∈ s, a₀ * x / 2 ≤ n) :
    (∑ n ∈ s, (1 : ℝ) / n) ≤ 8 * L x := by
  have hden : 0 < a₀ * x / 2 := half_pos (mul_pos (exp_pos _) hx)
  calc
    _ ≤ ∑ _ ∈ s, 1 / (a₀ * x / 2) :=
      sum_le_sum fun n hn ↦ one_div_le_one_div_of_le hden (hm n hn)
    _ = s.card * (1 / (a₀ * x / 2)) := by simp
    _ ≤ 4 * a₀ * x * L x * (1 / (a₀ * x / 2)) :=
      mul_le_mul_of_nonneg_right hc (one_div_pos.mpr hden).le
    _ = 8 * L x := by field_simp; ring

/-- Suppose the retained counts have the main term `b x − 22 b x L(x)` with error
`O(x / log x)`. For any supply `F` of at least `δ x` integers, `δ > 0`, all at least
`exp(−1) x / 2`, one can eventually fill the budget exactly with reciprocal cost at most `8 L(x)`.
Here `x` is the corrected cutoff, `b = 1 − exp(−1)`, and `L(x) = log(log x) / log x`. -/
public theorem eventually_choose_fillers (N : ℕ → ℕ) (F : ℕ → Finset ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hN : (fun k ↦ (N k : ℝ) - (b₀ * X k - 22 * b₀ * X k * L (X k))) =O[atTop]
      (fun k ↦ X k / log (X k)))
    (hF : ∀ᶠ k in atTop, δ * X k ≤ ((F k).card : ℝ) ∧ ∀ n ∈ F k, a₀ * X k / 2 ≤ n) :
    ∀ᶠ k in atTop, ∃ s ⊆ F k, N k + s.card = largeDenominatorBudget k ∧
      (∑ n ∈ s, (1 : ℝ) / n) ≤ 8 * L (X k) := by
  have hX : Tendsto X atTop atTop := tendsto_denominatorScale_atTop.comp tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun k ↦ L (X k)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_log_atTop.comp hX)
  have hsmall : Tendsto (fun k ↦ 4 * a₀ * L (X k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hL
  filter_upwards [eventually_filler_count_bounds N hN, hF, hsmall.eventually_le_const hδ,
    hX.eventually_gt_atTop 0] with k hN₁ hF₁ hL₁ hx
  have hf : (largeDenominatorBudget k - N k : ℕ) ≤ (F k).card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    calc
      _ ≤ 4 * a₀ * X k * L (X k) := hN₁.2.le
      _ = (4 * a₀ * L (X k)) * X k := by ring
      _ ≤ δ * X k := mul_le_mul_of_nonneg_right hL₁ hx.le
      _ ≤ _ := hF₁.1
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq hf
  refine ⟨s, hs, by omega, filler_mass hx ?_ fun n hn ↦ hF₁.2 n (hs hn)⟩
  simpa only [hc] using hN₁.2.le

/-- Suppose the reciprocal deficit before filling is `22 L(x) + O(1 / log x)` and
fillers cost between zero and `8 L(x)`. After filling, the deficit lies between
`14 L(x) − C / log x` and `22 L(x) + C / log x` for a fixed positive `C`. -/
public theorem filler_residual_bounds (D M : ℕ → ℝ)
    (hD : (fun k ↦ D k - 22 * L (X k)) =O[atTop] (fun k ↦ 1 / log (X k)))
    (hM : ∀ᶠ k in atTop, 0 ≤ M k ∧ M k ≤ 8 * L (X k)) :
    ∃ C > 0, ∀ᶠ k in atTop, 14 * L (X k) - C / log (X k) ≤ D k - M k ∧
      D k - M k ≤ 22 * L (X k) + C / log (X k) := by
  obtain ⟨C, hC, h⟩ := hD.exists_pos
  refine ⟨C, hC, ?_⟩
  have hX := tendsto_denominatorScale_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.bound, hM, hX.eventually_gt_atTop 1] with k he hm hx
  change 1 < X k at hx
  change ‖D k - 22 * L (X k)‖ ≤ C * ‖(1 : ℝ) / log (X k)‖ at he
  rw [norm_eq_abs, norm_eq_abs, abs_of_pos (one_div_pos.mpr (log_pos hx)), mul_one_div] at he
  obtain ⟨hl, hu⟩ := abs_le.mp he
  constructor <;> linarith [hm.1, hm.2]

/-- With before-filling deficit `22 L(x) + O(1 / log x)` and filler cost in `[0, 8 L(x)]`,
the residual eventually meets the numerical hypotheses for the small-prime-power stage:
it lies strictly between `1 / log(x^(1/5))` and `1`. -/
public theorem eventually_residual_in_window (D M : ℕ → ℝ)
    (hD : (fun k ↦ D k - 22 * L (X k)) =O[atTop] (fun k ↦ 1 / log (X k)))
    (hM : ∀ᶠ k in atTop, 0 ≤ M k ∧ M k ≤ 8 * L (X k)) :
    ∀ᶠ k in atTop, 1 / log (X k ^ (1 / 5 : ℝ)) < D k - M k ∧ D k - M k < 1 := by
  obtain ⟨C, hC, h⟩ := filler_residual_bounds D M hD hM
  have hX : Tendsto X atTop atTop := tendsto_denominatorScale_atTop.comp tendsto_natCast_atTop_atTop
  have hlog := tendsto_log_atTop.comp hX
  have hL : Tendsto (fun k ↦ L (X k)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have hu : Tendsto (fun k ↦ 22 * L (X k) + C / log (X k)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (22 : ℝ))).mul hL).add
      ((tendsto_const_nhds (x := C)).div_atTop hlog)
  filter_upwards [h, hX.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp hlog).eventually_gt_atTop ((C + 5) / 14),
    hu.eventually_lt_const zero_lt_one] with k hbound hx hlarge hsmall
  refine ⟨lt_of_lt_of_le ?_ hbound.1, hbound.2.trans_lt hsmall⟩
  change (C + 5) / 14 < log (log (X k)) at hlarge
  rw [log_rpow (zero_lt_one.trans hx)]
  have hx₀ := log_pos hx
  field_simp
  linarith

end MathlibExt.NumberTheory.DenseEgyptian
