/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.CutoffWindowEstimates
public import MathlibExt.NumberTheory.DenseEgyptian.LargeDeletionCost
public import MathlibExt.NumberTheory.DenseEgyptian.LargeDescent
public import MathlibExt.NumberTheory.DenseEgyptian.RetainedBlocks
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From local large-prime-power eviction to an exact expansion

The local hypothesis concerns one rational at one lcm threshold. All density,
counting, cost, disjointness and exact-length steps after that choice are proved.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Filter Topology Real Asymptotics

local notation "X" => (fun k : ℕ ↦ denominatorScale (k : ℝ))
local notation "Y" => (fun k : ℕ ↦ X k ^ (1 / 5 : ℝ))
local notation "a₀" => exp (-1)
local notation "b₀" => (1 - a₀)
local notation "L" => (fun x : ℝ ↦ log (log x) / log x)

/-- At real scale `x`, each prime power `q = j + 1` in the large range at which `w` has
exact lcm layer can be removed by subtracting at most `200 (x/q)^(2/3) (log x)^3`
unit fractions of the same layer, with denominators in `(x/e,x]`. -/
@[expose] public def LocalEvictionAt (x : ℝ) : Prop := ∀ j : ℕ,
    x ^ (1 / 5 : ℝ) < (j + 1 : ℕ) → ((j + 1 : ℕ) : ℝ) ≤ largePowerCutoff x →
    IsPrimePow (j + 1) → ∀ w : ℚ, w.den ∣ (j + 1).lcmUpto → ¬w.den ∣ j.lcmUpto →
    ∃ U : Finset ℕ, (U.card : ℝ) ≤ 200 * (x / (j + 1 : ℕ)) ^ (2 / 3 : ℝ) * (log x) ^ 3 ∧
      (∀ n ∈ U, a₀ * x < n ∧ (n : ℝ) ≤ x ∧ n ∣ (j + 1).lcmUpto ∧ ¬n ∣ j.lcmUpto) ∧
      (w - ∑ n ∈ U, (1 : ℚ) / n).den ∣ j.lcmUpto

private theorem select_removals {x : ℝ} (hx : 0 < x) (hl : 1 ≤ log x)
    (localStep : LocalEvictionAt x) :
    let A := cutoffWindow (a₀ * x) x
    ∃ V ⊆ A, (V.card : ℝ) ≤ 600 * x / (log x) ^ 4 ∧
      (1 - ∑ n ∈ A \ V, (1 : ℚ) / n).den ∣ ⌊x ^ (1 / 5 : ℝ)⌋₊.lcmUpto := by
  let Q := ⌊largePowerCutoff x⌋₊
  let t := ⌊x ^ (1 / 5 : ℝ)⌋₊
  let A := cutoffWindow (a₀ * x) x
  let B := fun q : ℕ ↦ 200 * (x / q) ^ (2 / 3 : ℝ) * (log x) ^ 3
  let r := 1 - ∑ n ∈ A, (1 : ℚ) / n
  have hax := mul_pos (exp_pos (-1)) hx
  have hz : 0 < largePowerCutoff x := div_pos hx (pow_pos (zero_lt_one.trans_le hl) 22)
  have hA {n : ℕ} (hn : n ∈ A) : 0 < n ∧ n ∣ Q.lcmUpto := by
    obtain ⟨h, hd⟩ := mem_filter.mp hn
    exact ⟨Nat.cast_pos.mp (hax.trans ((mem_integerWindow hax.le hx.le).mp h).1), hd⟩
  have hr : r.den ∣ Q.lcmUpto := sub_den_dvd_of_both (by simp) (sum_unit_den_dvd A fun _ ↦ hA)
  have hb (q : ℕ) : 0 ≤ B q := by dsimp only [B]; positivity
  obtain ⟨V, hVA, hcard, _, hres⟩ := exists_large_layer_deletion A t Q B hb (by
    intro j hj hQ hp w hw hprev
    have hlow := (Nat.floor_lt (rpow_nonneg hx.le (1 / 5 : ℝ))).mp hj
    obtain ⟨U, hc, hU, hden⟩ := localStep j hlow
      ((Nat.cast_le.mpr hQ).trans (Nat.floor_le hz.le)) hp w hw hprev
    refine ⟨U, ?_, hc, fun n hn ↦ (hU n hn).2.2, hden⟩
    intro n hn
    obtain ⟨h₁, h₂, hd, _⟩ := hU n hn
    exact mem_filter.mpr ⟨(mem_integerWindow hax.le hx.le).mpr ⟨h₁,h₂⟩,
      hd.trans (Nat.lcmUpto_dvd_lcmUpto hQ)⟩) r hr
  refine ⟨V, hVA, hcard.trans (sum_large_deletion_bounds hx hl t Q (Nat.floor_le hz.le)), ?_⟩
  have hs := sum_sdiff (f := fun n : ℕ ↦ (1 : ℚ) / n) hVA
  have he : r + ∑ n ∈ V, (1 : ℚ) / n = 1 - ∑ n ∈ A \ V, (1 : ℚ) / n := by
    dsimp only [r]; linarith
  rwa [he] at hres

/-- If the local large-prime-power eviction sets exist at all sufficiently large real
scales, then for every sufficiently large `k` there are `k` distinct positive unit fractions
summing to one, with all denominators at most the corrected cutoff. -/
public theorem expansions_of_local_eviction (hlocal : ∀ᶠ x : ℝ in atTop, LocalEvictionAt x) :
    ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ, E.card = k ∧ 0 ∉ E ∧
      (∑ n ∈ E, (1 : ℚ) / n) = 1 ∧ ∀ n ∈ E, (n : ℝ) ≤ X k := by
  classical
  let A := fun k : ℕ ↦ cutoffWindow (a₀ * X k) (X k)
  let P := fun (k : ℕ) (V : Finset ℕ) ↦ V ⊆ A k ∧ (V.card : ℝ) ≤ 600 * X k / (log (X k)) ^ 4 ∧
    (1 - ∑ n ∈ A k \ V, (1 : ℚ) / n).den ∣ ⌊Y k⌋₊.lcmUpto
  let V := fun k ↦ if h : ∃ U, P k U then h.choose else ∅
  have hsub (k : ℕ) : V k ⊆ A k := by
    dsimp only [V]; split
    · exact Exists.choose_spec ‹∃ U, P k U› |>.1
    · exact empty_subset _
  have hX : Tendsto X atTop atTop := tendsto_denominatorScale_atTop.comp tendsto_natCast_atTop_atTop
  have hgood : ∀ᶠ k in atTop, P k (V k) := by
    filter_upwards [hX.eventually hlocal, hX.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with k hs hx hl
    have he : ∃ U, P k U := select_removals hx hl hs
    simp only [V, dite_eq_left he] at *
    exact he.choose_spec
  have hcnt : (fun k ↦ ((V k).card : ℝ)) =O[atTop] (fun k ↦ X k / log (X k)) := by
    apply IsBigO.of_bound 600
    filter_upwards [hgood, hX.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with k hg hx hl
    change 1 ≤ log (X k) at hl
    rw [norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_eq_abs,
      abs_of_pos (div_pos hx (zero_lt_one.trans_le hl))]
    exact hg.2.1.trans ((div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hl)
      (le_self_pow₀ hl (by decide : 4 ≠ 0))).trans_eq (by ring))
  have hmass : (fun k ↦ (∑ n ∈ V k, (1 : ℝ) / n)) =O[atTop] (fun k ↦ 1 / log (X k)) := by
    apply IsBigO.of_bound (600 / a₀)
    filter_upwards [hgood, hX.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp hX).eventually_ge_atTop 1] with k hg hx hl
    change 1 ≤ log (X k) at hl
    have hax := mul_pos (exp_pos (-1)) hx
    have hlog := zero_lt_one.trans_le hl
    rw [norm_eq_abs, abs_of_nonneg (show 0 ≤ ∑ n ∈ V k, (1 : ℝ) / n by positivity), norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hlog)]
    calc
      _ ≤ ∑ _ ∈ V k, (1 : ℝ) / (a₀ * X k) := by
        apply sum_le_sum
        intro n hn
        have hw := (mem_filter.mp (hsub k hn)).1
        exact one_div_le_one_div_of_le hax ((mem_integerWindow hax.le hx.le).mp hw).1.le
      _ = (V k).card * (1 / (a₀ * X k)) := by simp
      _ ≤ (600 * X k / log (X k)) * (1 / (a₀ * X k)) := by
        apply mul_le_mul_of_nonneg_right _ (one_div_pos.mpr hax).le
        exact hg.2.1.trans (div_le_div_of_nonneg_left (by positivity) hlog
          (le_self_pow₀ hl (by decide : 4 ≠ 0)))
      _ = _ := by field_simp
  apply expansions_of_retained_estimates (fun k ↦ A k \ V k)
  · filter_upwards [hgood, hX.eventually_gt_atTop 0] with k hg hx
    refine ⟨?_, hg.2.2⟩
    intro n hn
    have hw := (mem_filter.mp (Finset.mem_sdiff.mp hn).1).1
    obtain ⟨h₁,h₂⟩ := (mem_integerWindow (mul_pos (exp_pos _) hx).le hx.le).mp hw
    exact ⟨h₁.le,h₂⟩
  · apply ((cutoffWindow_card_estimate.comp_tendsto hX).sub hcnt).congr_left
    intro k
    rw [card_sdiff_of_subset (hsub k), Nat.cast_sub (card_le_card (hsub k))]
    dsimp only [Function.comp_apply, A]
    ring
  · apply ((cutoffWindow_mass_estimate.comp_tendsto hX).add hmass).congr_left
    intro k
    have hs := sum_sdiff (f := fun n : ℕ ↦ (1 : ℝ) / n) (hsub k)
    dsimp only [Function.comp_apply]
    simp only [Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Rat.cast_div, Rat.cast_natCast]
    change (1 - (∑ n ∈ A k, (1 : ℝ) / n) - 22 * L (X k)) + _ = _
    linarith only [hs]

end MathlibExt.NumberTheory.DenseEgyptian
