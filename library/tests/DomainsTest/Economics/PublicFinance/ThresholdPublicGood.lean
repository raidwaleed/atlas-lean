/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.PublicFinance.ThresholdPublicGood
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Tests for the threshold public good

Throughout, there are three players and the threshold is two contributors.

* At the cost `3/8`, the profile in which players `0` and `1` contribute is a Nash equilibrium with
  the sum `9/4` of the payoffs.
* At the cost `3/8`, exactly two `q` in `(0, 1)` satisfy `φ(q) = 3/8`, and `1/4` is one of them.
* At the cost `1/2` exactly one `q` in `(0, 1)` satisfies `φ(q) = 1/2`.
* At the cost `3/5` no `q` in `(0, 1)` satisfies `φ(q) = 3/5`.
-/

namespace DomainsTest.Economics.PublicFinance.ThresholdPublicGood

open Domains.Economics.ThresholdPublicGood

example : (game 3 2 (3 / 8)).IsNash ![true, true, false] ∧
    ∑ i, payoff 3 2 (3 / 8) i ![true, true, false] = 9 / 4 := by
  have h := (threshold_public_good_equilibria (n := 3) (k := 2) (c := 3 / 8) (by norm_num)
    one_le_two (by norm_num) (by norm_num) (by norm_num)).1 ![true, true, false] (by decide)
  refine ⟨h.1, h.2.1.trans ?_⟩
  norm_num

private theorem pivotProb_eq (q : ℝ) : pivotProb 3 2 q = 2 * q * (1 - q) := by
  norm_num [pivotProb]

private theorem count {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (c < pivotProb 3 2 (1 / 2) → {q : ℝ | 0 < q ∧ q < 1 ∧ pivotProb 3 2 q = c}.ncard = 2) ∧
      (c = pivotProb 3 2 (1 / 2) → {q : ℝ | 0 < q ∧ q < 1 ∧ pivotProb 3 2 q = c}.ncard = 1) ∧
      (pivotProb 3 2 (1 / 2) < c → {q : ℝ | 0 < q ∧ q < 1 ∧ pivotProb 3 2 q = c} = ∅) := by
  have h := (threshold_public_good_equilibria (n := 3) (k := 2) (c := c) (by norm_num) one_le_two
    (by norm_num) hc0 hc1).2.2.2.1 le_rfl (by norm_num)
  norm_num only at h ⊢
  exact h

example : {q : ℝ | 0 < q ∧ q < 1 ∧ pivotProb 3 2 q = 3 / 8}.ncard = 2 ∧
    pivotProb 3 2 (1 / 4) = 3 / 8 := by
  refine ⟨(count (by norm_num) (by norm_num)).1 ?_, ?_⟩ <;> rw [pivotProb_eq] <;> norm_num

example : {q : ℝ | 0 < q ∧ q < 1 ∧ pivotProb 3 2 q = 1 / 2}.ncard = 1 := by
  refine (count (by norm_num) (by norm_num)).2.1 ?_
  rw [pivotProb_eq]
  norm_num

example : {q : ℝ | 0 < q ∧ q < 1 ∧ pivotProb 3 2 q = 3 / 5} = ∅ := by
  refine (count (by norm_num) (by norm_num)).2.2 ?_
  rw [pivotProb_eq]
  norm_num

end DomainsTest.Economics.PublicFinance.ThresholdPublicGood
