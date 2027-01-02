/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLargestDenominatorMinErdosProblem285
import MathlibExt.NumberTheory.DenseEgyptian.CardBound
import MathlibExt.NumberTheory.DenseEgyptian.LcmEviction
import MathlibExt.NumberTheory.DenseEgyptian.PrimePowerBudget
import MathlibExt.NumberTheory.DenseEgyptian.SquarefreeBlock
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
# Examples for the largest denominator of an Egyptian expansion

Three distinct unit fractions first represent one at maximum denominator six.
The three largest denominators at that cutoff have strictly smaller reciprocal sum.
-/

open Finset MathlibExt.NumberTheory.DenseEgyptian
open MathlibExt.NumberTheory.EgyptianLargestDenominatorMinErdosProblem285Wanted

example : minLargestDenominator 3 = 6 := by
  let W : Set ℕ := {m | ∃ s : Finset ℕ, s.card = 3 ∧ 0 ∉ s ∧ ∑ n ∈ s, (1 : ℚ) / n = 1 ∧
    m ∈ s ∧ ∀ n ∈ s, n ≤ m}
  have h₆ : 6 ∈ W := ⟨{2, 3, 6}, by decide, by decide, by norm_num [sum_insert],
    by decide, by decide⟩
  have hbad : ¬∃ s ∈ (Icc 1 5 : Finset ℕ).powerset, s.card = 3 ∧ ∑ n ∈ s, (1 : ℚ) / n = 1 :=
    by decide +kernel
  change sInf W = 6
  apply le_antisymm (Nat.sInf_le h₆)
  by_contra! hlt
  obtain ⟨s, hc, hzero, hsum, _, hm⟩ := Nat.sInf_mem (show W.Nonempty from ⟨6, h₆⟩)
  exact hbad ⟨s, mem_powerset.mpr fun n hn ↦ mem_Icc.mpr
    ⟨Nat.pos_of_ne_zero (fun he ↦ hzero (he ▸ hn)), by have h := hm n hn; omega⟩, hc, hsum⟩

example : minLargestDenominatorAsymptotic := minLargestDenominatorAsymptotic_holds

example : ¬ ∃ s ∈ (Icc 1 5 : Finset ℕ).powerset,
    s.card = 3 ∧ ∑ n ∈ s, (1 : ℚ) / n = 1 := by decide +kernel

example : Real.exp 1 / (Real.exp 1 - 1) * 3 ≤ (6 : ℝ) + 1 := by
  have H := card_scaled_le_max_add_one (m := 6) ({2, 3, 6} : Finset ℕ)
    (by decide) (by decide) (by norm_num [sum_insert])
  simpa using H

example : ∑ n ∈ (Icc 4 6 : Finset ℕ), (1 : ℚ) / n = 37 / 60 := by decide +kernel

example : ∑ n ∈ ({2, 3, 7, 42} : Finset ℕ), (1 : ℚ) / n = 1 := by norm_num [sum_insert]

example : primePowersLE 12 = {2, 3, 4, 5, 7, 8, 9, 11} := by
  unfold primePowersLE
  norm_num only [Nat.floor_ofNat]
  decide +kernel

example : denominatorScale (Real.exp 1) = Real.exp 1 / (1 - Real.exp (-1)) := by
  simp [denominatorScale, div_eq_mul_inv]

example : ((1 / 5 : ℚ) - 1 / 30).den ∣ Nat.lcmUpto 4 ∧
    30 ∣ Nat.lcmUpto 5 ∧ ¬ 30 ∣ Nat.lcmUpto 4 := by decide +kernel

example : 30 ∈ smoothSquarefreeBlock 35 5 := by
  rw [mem_smoothSquarefreeBlock (by norm_num)]
  norm_num [show Squarefree 30 by decide +kernel, show Nat.maxPrimeFac 30 = 5 by decide +kernel]

example : 20 ∉ smoothSquarefreeBlock 35 5 := by
  intro h
  exact (by decide +kernel : ¬Squarefree 20) ((mem_smoothSquarefreeBlock (by norm_num)).mp h).2.1

example : ((1 / 7 : ℚ) - ∑ n ∈ ({28, 42} : Finset ℕ), (1 : ℚ) / n).den = 12 ∧
    12 ∣ Nat.lcmUpto 6 ∧ ¬28 ∣ Nat.lcmUpto 6 ∧ ¬42 ∣ Nat.lcmUpto 6 := by decide +kernel
