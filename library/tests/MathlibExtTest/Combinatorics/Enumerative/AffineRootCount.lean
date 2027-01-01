/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.AffineRootCount
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.Denumerable

/-!
# A two-variable system over the rationals
-/

open MathlibExt.Combinatorics.AffineRootCount MvPolynomial

private noncomputable def system (i : Fin 2) : MvPolynomial (Fin 2) ℚ :=
  if i = 0 then X 0 * X 1 else X 0

private def limits (i : Fin 2) : ℕ := if i = 0 then 2 else 1

-- At parameter zero every point of the form (0,y) is a solution.
example (y : ℚ) : ∀ i : Fin 2, eval ![0, y] (system i) + 0 * ![0, y] i ^ limits i = 0 := by
  intro i
  fin_cases i <;> simp [system]

-- Some rational parameter gives at most two distinct rational solutions.
example : ∃ t : ℚ,
    {x : Fin 2 → ℚ | ∀ i, eval x (system i) + t * x i ^ limits i = 0}.encard ≤ 2 := by
  have hd (i : Fin 2) : (system i).totalDegree ≤ limits i := by
    unfold system limits
    split
    · exact (totalDegree_mul _ _).trans (by simp)
    · simp
  obtain ⟨E, _, h, bound⟩ := affine_root_count_after_perturbation 2 limits system hd
  obtain ⟨t, ht⟩ := h inferInstance
  exact ⟨t, by simpa [Fin.prod_univ_two, limits] using bound t ht⟩
