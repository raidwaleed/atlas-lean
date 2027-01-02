/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.CombineBlocks
public import MathlibExt.NumberTheory.DenseEgyptian.FillerPool
public import MathlibExt.NumberTheory.DenseEgyptian.Fillers
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact expansions from the retained-set estimates

The large-denominator inputs are isolated: location, reduced denominator of the
remaining deficit, retained count, and retained mass. Once supplied, the filler
pool and the small-prime-power expansion discharge the remaining conditions.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Filter Topology Real Finset Asymptotics

local notation "X" => (fun k : ℕ ↦ denominatorScale (k : ℝ))
local notation "Y" => (fun k : ℕ ↦ X k ^ (1 / 5 : ℝ))
local notation "a₀" => exp (-1)
local notation "b₀" => (1 - a₀)
local notation "L" => (fun x : ℝ ↦ log (log x) / log x)

/-- The reduced denominator of a sum of distinct unit fractions divides `K` if every
positive denominator of the sum divides `K`. -/
public theorem sum_unit_den_dvd {K : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n ∧ n ∣ K) :
    (∑ n ∈ s, (1 : ℚ) / n).den ∣ K := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
    obtain ⟨hp, hd⟩ := hs n (mem_insert_self ..)
    rw [sum_insert hn]
    apply add_den_dvd_of_both _ (ih fun m hm ↦ hs m (mem_insert_of_mem hm))
    exact ((den_dvd_iff_repr hp).mpr ⟨1, by simp⟩).trans hd

/-- Let `A k` lie in `[x/e, x]` at the corrected cutoff `x`, with deficit denominator
dividing the lcm through `⌊x^(1/5)⌋`. If its cardinality has main term
`b x − 22 b x L(x)` with error `O(x/log x)` and its deficit has main term `22 L(x)`
with error `O(1/log x)`, then eventually one has exact `k`-term expansions bounded by `x`.
Here `b = 1 − exp(−1)` and `L(x) = log(log x) / log x`. -/
public theorem expansions_of_retained_estimates (A : ℕ → Finset ℕ)
    (hloc : ∀ᶠ k in atTop, (∀ n ∈ A k, a₀ * X k ≤ n ∧ (n : ℝ) ≤ X k) ∧
      (1 - ∑ n ∈ A k, (1 : ℚ) / n).den ∣ ⌊Y k⌋₊.lcmUpto)
    (hcard : (fun k ↦ ((A k).card : ℝ) - (b₀ * X k - 22 * b₀ * X k * L (X k))) =O[atTop]
      (fun k ↦ X k / log (X k)))
    (hmass : (fun k ↦ ((1 - ∑ n ∈ A k, (1 : ℚ) / n : ℚ) : ℝ) - 22 * L (X k)) =O[atTop]
      (fun k ↦ 1 / log (X k))) :
    ∀ᶠ k : ℕ in atTop, ∃ E : Finset ℕ, E.card = k ∧ 0 ∉ E ∧
      (∑ n ∈ E, (1 : ℚ) / n) = 1 ∧ ∀ n ∈ E, (n : ℝ) ≤ X k := by
  apply expansions_of_large_blocks
  have hX : Tendsto X atTop atTop := tendsto_denominatorScale_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨δ, hδ, hF⟩ := smallFillerPool_density
  have good := eventually_choose_fillers (fun k ↦ (A k).card) (fun k ↦ smallFillerPool (X k))
    hδ hcard (by
      filter_upwards [hX.eventually hF, hX.eventually_ge_atTop 1] with k h hk
      exact ⟨h, fun n hn ↦ (smallFillerPool_spec hk hn).1.1.le⟩)
  let D := fun k ↦ ((1 - ∑ n ∈ A k, (1 : ℚ) / n : ℚ) : ℝ)
  have hnonneg : ∀ᶠ k in atTop, 0 ≤ 8 * L (X k) := by
    filter_upwards [(tendsto_log_atTop.comp hX).eventually_gt_atTop 1] with k h
    change 1 < log (X k) at h
    exact mul_nonneg (by norm_num) (div_nonneg (log_pos h).le (zero_lt_one.trans h).le)
  have hlo := eventually_residual_in_window D (fun k ↦ 8 * L (X k)) hmass
    (hnonneg.mono fun _ h ↦ ⟨h, le_rfl⟩)
  have hhi := eventually_residual_in_window D (fun _ ↦ 0) hmass (hnonneg.mono fun _ h ↦ ⟨le_rfl, h⟩)
  filter_upwards [hloc, good, hlo, hhi, hX.eventually_ge_atTop 1] with k hloc₁ hg h₁ h₂ hx
  obtain ⟨U, hU, hUc, hcost⟩ := hg
  have hspec {n : ℕ} (hn : n ∈ U) := smallFillerPool_spec hx (hU hn)
  have hdis : Disjoint (A k) U := disjoint_left.mpr fun n ha hu ↦
    (hloc₁.1 n ha).1.not_gt (hspec hu).1.2
  have ha := mul_pos (exp_pos (-1)) (zero_lt_one.trans_le hx)
  have huDen := sum_unit_den_dvd U fun n hn ↦
    ⟨Nat.cast_pos.mp ((half_pos ha).trans (hspec hn).1.1), (hspec hn).2⟩
  refine ⟨A k ∪ U, (card_union_of_disjoint hdis).trans hUc, ?_, ?_⟩
  · intro n hn
    rcases mem_union.mp hn with h | h
    · exact ⟨(by linarith : a₀ * X k / 2 ≤ a₀ * X k).trans (hloc₁.1 n h).1, (hloc₁.1 n h).2⟩
    · exact ⟨(hspec h).1.1.le, (hspec h).1.2.le.trans (mul_le_of_le_one_left
        (zero_lt_one.trans_le hx).le (exp_le_one_iff.mpr (by norm_num)))⟩
  · rw [sum_union hdis, ← sub_sub]
    refine ⟨?_, ?_, sub_den_dvd_of_both hloc₁.2 huDen⟩
    · rw [Rat.cast_sub, Rat.cast_sum]
      simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
        h₁.1.trans_le (sub_le_sub_left hcost (D k))
    · have hnat : 0 ≤ ∑ n ∈ U, (1 : ℚ) / n := by positivity
      have hh : ((1 - ∑ n ∈ A k, (1 : ℚ) / n : ℚ) : ℝ) < 1 := by
        simpa only [sub_zero, D] using h₂.2
      exact (sub_le_self _ hnat).trans_lt (by exact_mod_cast hh)

end MathlibExt.NumberTheory.DenseEgyptian
