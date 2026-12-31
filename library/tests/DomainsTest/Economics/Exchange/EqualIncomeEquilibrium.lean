/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Exchange.EqualIncomeEquilibrium
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Common budgets, indifference and free disposal -/

namespace DomainsTest.Economics.Exchange.EqualIncomeEquilibrium

open MathlibExt.Economics.Exchange

private def indifferent (_ : Fin 2) (_ _ : Fin 2 → ℝ) : Prop := True
private def supply : Fin 2 → ℝ := ![4, 2]
private def price : Fin 2 → ℝ := ![1, 0]
private def split (_ : Fin 2) : Fin 2 → ℝ := ![2, 1]
private def partialSplit (_ : Fin 2) : Fin 2 → ℝ := ![2, 0]

-- No negative quantity is affordable, even for a good priced at zero.
example : ![2, -1] ∉ commonIncomeBudget 2 supply price := by
  intro h
  have h₁ := h.1 1
  norm_num at h₁

-- Any nonnegative quantity of the free good is affordable, even in excess of supply.
private theorem indifferent_demand (i : Fin 2) (a : ℝ) (ha : 0 ≤ a) :
    rationalDemand (indifferent i) (commonIncomeBudget 2 supply price) ![2, a] := by
  refine ⟨fun _ _ _ _ => Or.inl trivial, fun _ _ _ _ _ _ _ _ => trivial,
    ⟨?_, ?_⟩, fun _ _ => trivial⟩
  · intro j; fin_cases j <;> norm_num [ha]
  · norm_num [dotProduct, Fin.sum_univ_two, price, supply]

private theorem exact_split : equalIncomeEquilibrium indifferent supply price split := by
  refine ⟨by decide, by decide, ?_, ?_, ?_, fun i => indifferent_demand i 1 zero_le_one⟩
  · intro j; fin_cases j <;> norm_num [supply, price]
  · norm_num [dotProduct, Fin.sum_univ_two, price, supply]
  · funext j; fin_cases j <;> norm_num [Fin.sum_univ_two, split, supply]

-- The same price and split fail if more of the free good is strictly preferred.
example : ¬ equalIncomeEquilibrium (fun _ u v => v 1 ≤ u 1) supply price split := by
  intro h
  have hbetter := (h.2.2.2.2.2 0).2.2.2 ![2, 100]
    (indifferent_demand 0 100 (by norm_num)).2.2.1
  norm_num [split] at hbetter

example : equalIncomeEquilibrium indifferent supply ((3 : ℝ) • price) split :=
  (equalIncomeEquilibrium_smul_iff (by norm_num : (0 : ℝ) < 3)).2 exact_split

example : ∀ i, price ⬝ᵥ split i = 2 := by
  intro i
  rw [exact_split.budget_binds]
  norm_num [dotProduct, Fin.sum_univ_two, price, supply]

-- Nonzero prices do not suffice when all supply is in the zero-price good.
example : ¬ equalIncomeEquilibrium indifferent ![0, 2] price (fun _ => ![0, 1]) := by
  intro h
  have hv := h.2.2.2.1
  norm_num [dotProduct, Fin.sum_univ_two, price] at hv

-- Discarding a free good is permitted only under the disposal convention.
example : equalIncomeEquilibriumWithDisposal indifferent supply price partialSplit ∧
    ¬ equalIncomeEquilibrium indifferent supply price partialSplit := by
  constructor
  · refine ⟨by decide, by decide, exact_split.2.2.1, exact_split.2.2.2.1, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> norm_num [Fin.sum_univ_two, partialSplit, supply]
    · intro j; fin_cases j <;> norm_num [Fin.sum_univ_two, partialSplit, supply, price]
    · exact fun i => indifferent_demand i 0 le_rfl
  · intro h
    have hc := congrFun h.2.2.2.2.1 1
    norm_num [Fin.sum_univ_two, partialSplit, supply] at hc

-- Even with indifference and affordability, a discarded good cannot have a positive price.
example : ¬ equalIncomeEquilibriumWithDisposal indifferent supply ![1, 1] partialSplit := by
  intro h
  have hz := h.2.2.2.2.2.1 1 (by norm_num [Fin.sum_univ_two, partialSplit, supply])
  norm_num at hz

end DomainsTest.Economics.Exchange.EqualIncomeEquilibrium
