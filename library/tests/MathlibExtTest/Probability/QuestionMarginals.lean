/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.QuestionMarginals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace QuestionMarginalsTest

private noncomputable def weights (x : Fin 3 × Fin 3) : ℝ :=
  if x = (0, 0) ∨ x = (1, 0) then 1 / 4 else if x = (1, 1) then 1 / 2 else 0

private noncomputable def law : PMF (Fin 3 × Fin 3) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (weights x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · norm_num [Fintype.sum_prod_type, Fin.sum_univ_three, weights]
    · intro x _
      unfold weights
      split_ifs <;> norm_num)

-- Question 2 has zero mass. The row test alone would allow C = 2/3, but column 0 rules it out.
example {C : ℝ} : law.IsDiagonallyDominant C ↔ 0 < C ∧ C ≤ 1 / 2 := by
  norm_num [PMF.IsDiagonallyDominant, law, PMF.ofFintype_apply, Fin.forall_fin_succ,
    Fin.sum_univ_three, weights, ENNReal.toReal_ofReal, max_def]
  intro _
  constructor
  · rintro ⟨h, _⟩
    linarith
  · intro h
    constructor <;> linarith

-- A point mass off the diagonal fails dominance, even though the first marginal vanishes at 1.
example {C : ℝ} (hC : 0 < C) : ¬(PMF.pure ((0, 1) : Fin 2 × Fin 2)).IsDiagonallyDominant C := by
  intro h
  have hle := (PMF.diagonal_dominance_criterion _ hC).2.1 h
  norm_num [Fin.sum_univ_two, PMF.pure_apply] at hle
  exact hC.not_ge hle

end QuestionMarginalsTest
