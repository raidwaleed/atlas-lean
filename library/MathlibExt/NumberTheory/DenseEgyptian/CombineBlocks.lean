/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.SmallRepresentation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joining the large and small denominators at the tuned cutoff

The fifth-root choice puts the upper endpoint for the small denominators strictly
below the lower endpoint for the large ones. Their sizes then add without losses.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Real Finset

local notation "X" => (fun k : ℕ ↦ denominatorScale (k : ℝ))
local notation "Y" => (fun k : ℕ ↦ X k ^ (1 / 5 : ℝ))
local notation "a₀" => exp (-1)

private theorem subpower_ratio {s : ℝ} (hs : s < 1) :
    Tendsto (fun x : ℝ ↦ x ^ s / x) atTop (𝓝 0) := by
  apply (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [neg_sub, rpow_sub hx, rpow_one]

private theorem budget_exact : ∀ᶠ k : ℕ in atTop,
    largeDenominatorBudget k + 2 * (primePowersLE (Y k)).card = k := by
  have hX : Tendsto X atTop atTop := tendsto_denominatorScale_atTop.comp tendsto_natCast_atTop_atTop
  have hXk : Tendsto (fun k : ℕ ↦ X k / k) atTop (𝓝 (1 / (1 - a₀))) :=
    tendsto_denominatorScale_div.comp tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun k : ℕ ↦ Y k / X k) atTop (𝓝 0) :=
    (subpower_ratio (s := 1 / 5) (by norm_num)).comp hX
  have h : Tendsto (fun k : ℕ ↦ Y k / k) atTop (𝓝 0) := by
    apply (show Tendsto (fun k : ℕ ↦ Y k / X k * (X k / k)) atTop (𝓝 0) by
      simpa only [zero_mul] using h₁.mul hXk).congr'
    filter_upwards [hX.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with k hx hk
    field_simp
  filter_upwards [h.eventually_le_const (by norm_num : 0 < (1 / 2 : ℝ)),
    hX.eventually_gt_atTop 0, eventually_gt_atTop (0 : ℕ)] with k hy hx hk
  have hh : ((primePowersLE (Y k)).card : ℝ) ≤ Y k := card_primePowersLE_le (rpow_nonneg hx.le _)
  have hlim := (div_le_iff₀ (Nat.cast_pos.mpr hk)).mp hy
  have hnk : 2 * (primePowersLE (Y k)).card ≤ k := by
    exact_mod_cast (show (2 : ℝ) * (primePowersLE (Y k)).card ≤ k by linarith)
  exact Nat.sub_add_cancel hnk

private theorem separated_ranges : ∀ᶠ k : ℕ in atTop, 2 * (Y k) ^ 4 < a₀ * X k / 2 := by
  have hX : Tendsto X atTop atTop := tendsto_denominatorScale_atTop.comp tendsto_natCast_atTop_atTop
  have hr := (subpower_ratio (s := 4 / 5) (by norm_num)).comp hX
  filter_upwards [hr.eventually_lt_const (show 0 < a₀ / 4 by positivity),
    hX.eventually_gt_atTop 0] with k h hx
  change X k ^ (4 / 5 : ℝ) / X k < _ at h
  have he := (div_lt_iff₀ hx).mp h
  rw [← rpow_mul_natCast hx.le (1 / 5) 4, show (1 / 5 : ℝ) * (4 : ℕ) = 4 / 5 by norm_num]
  linarith

/-- If for every large `k` a retained block at the tuned cutoff `x` has the prescribed
budget, lies in `[exp(−1) x / 2, x]`, and has a rational deficit in `(1/log y,1)` with
denominator dividing the lcm through `⌊y⌋`, `y = x^(1/5)`, then for every large `k`
one has an exact `k`-term Egyptian expansion of one with all denominators at most `x`. -/
public theorem expansions_of_large_blocks
    (hR : ∀ᶠ k : ℕ in atTop, ∃ R : Finset ℕ, R.card = largeDenominatorBudget k ∧
      (∀ n ∈ R, a₀ * X k / 2 ≤ n ∧ (n : ℝ) ≤ X k) ∧
      let r := 1 - ∑ n ∈ R, (1 : ℚ) / n
      1 / log (Y k) < (r : ℝ) ∧ r < 1 ∧ r.den ∣ ⌊Y k⌋₊.lcmUpto) :
    ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ, E.card = k ∧ 0 ∉ E ∧
      (∑ n ∈ E, (1 : ℚ) / n) = 1 ∧ ∀ n ∈ E, (n : ℝ) ≤ X k := by
  have hX : Tendsto X atTop atTop := tendsto_denominatorScale_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto Y atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 5 : ℝ))).comp hX
  filter_upwards [hR, hY.eventually small_prime_power_representation, separated_ranges,
    budget_exact, hX.eventually_gt_atTop 0] with k hblock hsmall hsep hk hx
  obtain ⟨R, hRc, hRmax, hlo, hhi, hden⟩ := hblock
  obtain ⟨S, hSc, h₀, hs, hmax⟩ := hsmall _ hlo hhi hden
  have hdis : Disjoint R S := disjoint_left.mpr fun n hr h ↦
    (hRmax n hr).1.not_gt ((hmax n h).trans_lt hsep)
  refine ⟨R ∪ S, by rw [card_union_of_disjoint hdis, hRc, hSc]; exact hk, ?_, ?_, ?_⟩
  · intro h
    rcases mem_union.mp h with h | h
    · have he := (hRmax 0 h).1
      have ha : 0 < a₀ * X k / 2 := half_pos (mul_pos (exp_pos _) hx)
      exact ha.not_ge (by simpa only [Nat.cast_zero] using he)
    · exact h₀ h
  · rw [sum_union hdis, hs]
    ring
  · intro n hn
    rcases mem_union.mp hn with hn | hn
    · exact (hRmax _ hn).2
    · have ha := mul_le_of_le_one_left hx.le (exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
      exact (hmax _ hn).trans (hsep.le.trans (by linarith))

end MathlibExt.NumberTheory.DenseEgyptian
