/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.Inequality.GeneralizedGini
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Test for generalized Gini indices

* With the weights `2, 1` a transfer from the richer to the poorer of two people, of at most the
  difference of their nonnegative incomes, does not lower the welfare.
* With the weights `1, 2` some transfer of at most half the difference lowers it.
-/

open MathlibExt.Economics.Inequality

example (x : Fin 2 → ℝ) (hx : ∀ k, 0 ≤ x k) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ x 1 - x 0) :
    rankWelfare ![2, 1] x ≤ rankWelfare ![2, 1] (transfer x 0 1 δ) := by
  refine (weymark_generalizedGini ![2, 1]).1.2.1 ?_ x 0 1 δ hx (by decide) h0 h1
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num

example : ¬ ∀ (x : Fin 2 → ℝ) (i j : Fin 2) (δ : ℝ), (∀ k, 0 ≤ x k) → i ≠ j → 0 ≤ δ →
    2 * δ ≤ x j - x i → rankWelfare ![1, 2] x ≤ rankWelfare ![1, 2] (transfer x i j δ) := by
  intro h
  have h1 := (weymark_generalizedGini ![1, 2]).1.1.mp h (show (0 : Fin 2) ≤ 1 by decide)
  norm_num at h1
