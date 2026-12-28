/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
import MathlibExt.NumberTheory.DenseEgyptian.CardBound
import MathlibExt.NumberTheory.DenseEgyptian.ExpansionLengths
import MathlibExt.NumberTheory.DenseEgyptian.LargeEviction
import Mathlib.Data.Finset.Max
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Least possible largest denominator of a unit-fraction expansion of one

The minimum is taken over expansions by distinct positive denominators of prescribed
cardinality. Its ratio to `e k / (e − 1)` tends to one. The lower estimate has an
additive error of one; the matching upper estimate uses the large and small
prime-power constructions for the rational number one.

Statement adapted from UnsolvedMath record UM-30006805 (`EP-285`), ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.

## References

* [G. Martin, *Denser Egyptian fractions* (pp. 231–236, Thm. 1 and Prop. 4)][martin2000denser].
-/

@[expose] public section

namespace MathlibExt.NumberTheory.EgyptianLargestDenominatorMinErdosProblem285Wanted

open Filter Topology

/-- `f(k)`: the least `n_k` such that `1 = 1/n₁ + ⋯ + 1/n_k` with integers `0 < n₁ < ⋯ < n_k`
(`0` when there is no such representation; not proved here: this happens only for `k = 0` and
`k = 2`, an elementary check). -/
noncomputable def minLargestDenominator (k : ℕ) : ℕ :=
  sInf {m | ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1 ∧ m ∈ S ∧
    ∀ n ∈ S, n ≤ m}

/-- Erdős Problem 285: `f(k) = (1 + o(1)) e k / (e - 1)`. -/
def minLargestDenominatorAsymptotic : Prop :=
  Tendsto (fun k : ℕ => (minLargestDenominator k : ℝ) / (Real.exp 1 / (Real.exp 1 - 1) * k))
    atTop (𝓝 1)

open MathlibExt.NumberTheory.DenseEgyptian

private theorem min_lower {k : ℕ} (hk : 3 ≤ k) :
    Real.exp 1 / (Real.exp 1 - 1) * k ≤ (minLargestDenominator k : ℝ) + 1 := by
  let A : Set ℕ := {m | ∃ S : Finset ℕ, S.card = k ∧ 0 ∉ S ∧
    ∑ n ∈ S, (1 : ℚ) / n = 1 ∧ m ∈ S ∧ ∀ n ∈ S, n ≤ m}
  have hA : A.Nonempty := exists_card_sum_one hk
  obtain ⟨s, hc, h₀, hs, _, hm⟩ := Nat.sInf_mem hA
  simpa only [minLargestDenominator, A, hc] using card_scaled_le_max_add_one s h₀ hm hs

private theorem min_lower_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 1 - ε ≤
      (minLargestDenominator k : ℝ) / (Real.exp 1 / (Real.exp 1 - 1) * k) := by
  let c := Real.exp 1 / (Real.exp 1 - 1)
  have hc : 0 < c := div_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε * c))
  filter_upwards [eventually_ge_atTop (max 3 N)] with k hk
  have hk₃ : 3 ≤ k := (le_max_left ..).trans hk
  have hkN : (N : ℝ) ≤ k := by exact_mod_cast (le_max_right 3 N).trans hk
  have hone := (div_lt_iff₀ (mul_pos hε hc)).mp (hN.trans_le hkN)
  have hbound : c * k ≤ (minLargestDenominator k : ℝ) + 1 := min_lower hk₃
  apply (le_div_iff₀ (mul_pos hc (by exact_mod_cast (show 0 < k by omega)))).mpr
  linarith only [hbound, hone]

open Real Finset

/--
Resolved true: the lower bound is trivial and Martin proved the matching upper bound `f(k) ≤ (1 +
o(1)) e k/(e - 1)`. erdosproblems.com/285 lists the problem as proved. Source: T. F. Bloom, Erdős
Problems, Problem #285, https://www.erdosproblems.com/285 (status PROVED (LEAN)); resolution: G.
Martin, Denser Egyptian fractions, Acta Arith. (2000), 231-260, erdosproblems.com/285: proved by
Martin [Ma00]; the lower bound f(k) ≥ (1 + o(1)) e k/(e - 1) is trivial,
https://www.erdosproblems.com/285.
-/
public theorem minLargestDenominatorAsymptotic_holds : minLargestDenominatorAsymptotic := by
  have hE := eventually_exact_expansion
  let c := exp 1 / (exp 1 - 1)
  have he : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  have hc : 0 < c := div_pos (exp_pos _) (sub_pos.mpr he)
  have hc_eq : 1 / (1 - exp (-1)) = c := by
    rw [exp_neg]
    dsimp [c]
    field_simp [(exp_pos 1).ne', (sub_pos.mpr he).ne']
  have hx : Tendsto (fun k : ℕ ↦ denominatorScale k / (k : ℝ)) atTop (𝓝 c) := by
    simpa only [Function.comp_def, hc_eq] using
      tendsto_denominatorScale_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hscale : Tendsto (fun k : ℕ ↦ denominatorScale k / (c * k)) atTop (𝓝 1) := by
    simpa only [div_div, mul_comm _ c, div_self hc.ne'] using hx.div_const c
  have hupper : ∀ᶠ k : ℕ in atTop, (minLargestDenominator k : ℝ) ≤ denominatorScale k := by
    filter_upwards [hE, eventually_gt_atTop (0 : ℕ)] with k he₁ hk
    obtain ⟨s, hc₁, h₀, hs, hmax⟩ := he₁
    have hne : s.Nonempty := card_pos.mp (hc₁ ▸ hk)
    have hm := max'_mem s hne
    have hmin : minLargestDenominator k ≤ s.max' hne := by
      apply Nat.sInf_le
      exact ⟨s, hc₁, h₀, hs, hm, fun n hn ↦ le_max' _ _ hn⟩
    exact (Nat.cast_le.mpr hmin).trans (hmax _ hm)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [min_lower_eventually (half_pos (sub_pos.mpr ha))] with k hk
    linarith
  · intro a ha
    filter_upwards [hupper, hscale.eventually_lt_const ha] with k hk hxk
    exact (div_le_div_of_nonneg_right hk (mul_nonneg hc.le (Nat.cast_nonneg _))).trans_lt hxk

end MathlibExt.NumberTheory.EgyptianLargestDenominatorMinErdosProblem285Wanted
