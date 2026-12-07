/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GeneralizedHofstadterOrderComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Topology

namespace MetaMathlibExt.GeneralizedHofstadterOrderCompleteTest

-- Positive test for `hofstadterF_le_succ` at `k = 2`, `n = 5`.
example : hofstadterF 2 5 ≤ hofstadterF 3 5 :=
  hofstadterF_le_succ (k := 2) (by decide) 5

-- Positive test for `hofstadter_limits` at `k = 1`, `j = 2`, `α = 1 / 2`, `β = 2`.
example :
    Tendsto (fun n : ℕ => ((hofstadterF 1)^[2] n : ℝ) / n) atTop (𝓝 ((1 / 2 : ℝ) ^ 2)) ∧
      Tendsto (fun n : ℕ => ((hofL 1)^[2] n : ℝ) / n) atTop (𝓝 ((2 : ℝ) ^ 2)) := by
  have h := hofstadter_limits (k := 1) le_rfl 2 (α := (1 / 2 : ℝ)) (β := (2 : ℝ))
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  exact ⟨h.1, h.2.1⟩

-- Positive test for `hofstadterF_iterate_eventual_order_succ` at `k = 1`.
example :
    ∀ᶠ n in atTop, hofstadterF 1 n < hofstadterF 2 n := by
  have hα' : 0 < (Real.sqrt 5 - 1) / 2 ∧
      ((Real.sqrt 5 - 1) / 2) ^ 2 + (Real.sqrt 5 - 1) / 2 - 1 = 0 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    constructor
    · have : (1 : ℝ) < Real.sqrt 5 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    · nlinarith [h5]
  exact (hofstadterF_iterate_eventual_order_succ (k := 1) le_rfl
    (α := (1 / 2 : ℝ)) (α' := (Real.sqrt 5 - 1) / 2)
    ⟨by norm_num, by norm_num⟩ hα').1

-- Positive test for `hofstadter_single_antecedent_count` at `k = 1`, `n = 4`.
open Classical in
example :
    ((Finset.range 4).filter fun j => Nat.card {m // hofstadterF 1 m = j} = 1).card =
      4 - (hofstadterF 1)^[0] 3 :=
  ((hofstadter_single_antecedent_count (k := 1) le_rfl (α := (1 / 2 : ℝ)) (β := (2 : ℝ))
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).1 4 (by decide)).2

-- Positive test for `hofL_iterate_witness_gt` at `k = 2`, `j = 4`.
example :
    (hofL 3)^[5] 3 < (hofL 2)^[4] 3 :=
  (hofL_iterate_witness_gt (k := 2) (by decide)).1 4 (by decide) (by decide)

-- Negative boundary test for `hofL_iterate_witness_gt` (at `a = 1`):
-- dropping `2 * k + 2 ≤ j` at `k = 1`, `j = 3` (`j = 2k + 1`) makes the strict inequality fail.
example : ¬ ((hofL 2)^[4] 1 < (hofL 1)^[3] 1) := by
  have heq : (hofL 1)^[3] 1 = (hofL 2)^[4] 1 :=
    (hofL_iterate_one_succ_sub (k := 1) le_rfl).2.2.1
  omega

-- Second negative boundary test for `hofL_iterate_witness_gt`:
-- dropping `2 * k + 2 ≤ j` at `k = 2`, `j = 2` (`j ≤ k + 1`) gives
-- `(hofL 3)^[3] 1 = (hofL 2)^[2] 1 + 1`, reversing the inequality.
example : ¬ ((hofL 3)^[3] 1 < (hofL 2)^[2] 1) := by
  have h1 : (((hofL 3)^[3] 1 : ℕ) : ℤ) - (((hofL 2)^[2] 1 : ℕ) : ℤ) = 1 :=
    (hofL_iterate_one_succ_sub (k := 2) (by decide)).1 2 (by decide)
  omega

end MetaMathlibExt.GeneralizedHofstadterOrderCompleteTest
