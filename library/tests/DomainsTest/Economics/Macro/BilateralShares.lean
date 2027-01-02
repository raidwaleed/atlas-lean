/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Macro.BilateralShares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open BilateralShares MathlibExt.Economics.Macro.FisherIndex

noncomputable section

-- Only the first good is purchased in the base period and only the second later.
private def base : Period (Fin 2) where
  p := ![1, 3]
  q := ![2, 0]
  pos := by intro i; fin_cases i <;> norm_num
  nonneg := by intro i; fin_cases i <;> norm_num
  someGood := ⟨0, by norm_num⟩

private def later : Period (Fin 2) where
  p := ![2, 6]
  q := ![0, 1]
  pos := by intro i; fin_cases i <;> norm_num
  nonneg := by intro i; fin_cases i <;> norm_num
  someGood := ⟨1, by norm_num⟩

example : ¬ Strict base later ∧ share base 1 = 0 ∧ share later 0 = 0 ∧
    tornqvist base later = 2 := by
  refine ⟨fun h => ?_, ?_, ?_, tornqvist_of_price_scale _ _ (by norm_num) ?_⟩
  · have h₁ := h.1 1
    norm_num [base] at h₁
  · simp [share, base]
  · simp [share, later]
  · intro i
    fin_cases i <;> norm_num [base, later]

-- Fisher factor reversal is valid on the very same baskets with zeros.
example : fisherIndex base.p later.p base.q later.q Finset.univ *
    fisherIndex base.q later.q base.p later.p Finset.univ = 3 := by
  rw [fisher_product]
  norm_num [base, later, dotProduct, Fin.sum_univ_two]

example : tornqvist later base = 1 / 2 := by
  rw [tornqvist_reverse, tornqvist_of_price_scale base later (c := 2) (by norm_num)
    (by intro i; fin_cases i <;> norm_num [base, later]), one_div]

variable {I : Type*} [Fintype I] (x y : Period I)

-- Equal positive shares must use the diagonal branch rather than a zero divided by zero.
example (h : Strict x y) (heq : share x = share y) (i : I) : weight x y h i = share x i := by
  have hm (j : I) : meanShare x y h j = share x j := by
    simp [meanShare, logMean, heq]
  simp only [weight, Convexity.StdSimplex.normalizeWeightsOrZero_eq_div, hm,
    (share_distribution x).2.2, div_one]

example (h : Strict x y) :
    satoVartia x y h * satoVartia y x h.symm = 1 ∧
    quantityT x y h * quantityT y x h.symm = 1 ∧
    quantitySV x y h * quantitySV y x h.symm = 1 := by
  obtain ⟨hp, ht, hq⟩ := strict_reverse x y h
  rw [hp, ht, hq]
  exact ⟨mul_inv_cancel₀ (satoVartia_formula x y h).1.ne',
    mul_inv_cancel₀ (quantityT_formula x y h).1.ne',
    mul_inv_cancel₀ (quantitySV_formula x y h).1.ne'⟩

end
