/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.EntrywiseExpPSDComplete

namespace MathlibExt.LinearAlgebra.EntrywiseExpPSDCompleteTest

open scoped MatrixOrder Matrix
open MathlibExt.LinearAlgebra.EntrywiseExpPSDComplete.LinearAlgebra

/-- Positive test 1: a strictly positive definite 2×2 matrix with nonzero off-diagonal entries
maps to a positive semidefinite matrix under entrywise `Real.exp`. -/
example : ((!![(2 : ℝ), 1; 1, 2]).map Real.exp).PosSemidef := by
  apply posSemidef_map_exp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x => ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.star_apply, star_trivial]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Positive test 2: a rank-1 PSD matrix with negative off-diagonal entries maps to a PSD
matrix under entrywise `Real.exp`. -/
example : ((!![(1 : ℝ), -1; -1, 1]).map Real.exp).PosSemidef := by
  apply posSemidef_map_exp
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x => ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.star_apply, star_trivial]
  nlinarith [sq_nonneg (x 0 - x 1)]

/-- Negative boundary test: dropping `A.PosSemidef` (keeping only `A.IsHermitian`) fails.
The symmetric indefinite matrix `C = !![0, 1; 1, 0]` has entrywise exponential
`!![1, exp 1; exp 1, 1]`, which is not positive semidefinite since `2 - 2 * exp 1 < 0`. -/
example : ¬ ((!![(0 : ℝ), 1; 1, 0]).map Real.exp).PosSemidef := by
  intro h
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 ![(1 : ℝ), -1]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.star_apply, star_trivial, Real.exp_zero] at hq
  have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

end MathlibExt.LinearAlgebra.EntrywiseExpPSDCompleteTest
