/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LaguerreSymbol
import MathlibExt.Combinatorics.Enumerative.BinomialInversion
import Mathlib.Tactic.NormNum

/-! # Laguerre normalization, diagonal maps and the negative-exponential convention -/

namespace MathlibExtTest.LaguerreSymbol

open MathlibExt Polynomial Finset

variable (α : ℝ)

private theorem zeroth : laguerre α 0 = 1 := by
  simp [laguerre]

private theorem first : laguerre α 1 = C (1 + α) - X := by
  simp [laguerre, sum_range_succ, sub_eq_add_neg]

-- A nonintegral parameter distinguishes generalized from natural binomial coefficients.
example : (laguerre (1 / 2) 2).coeff 0 = 15 / 8 := by
  rw [laguerre_eq_prod]
  norm_num [sum_range_succ, prod_range_succ, Nat.factorial]

example (hα : -1 < α) : laguerreDiagonal α (fun _ => 1) = LinearMap.id := by
  apply (existsUnique_laguerreDiagonal α hα (fun _ => 1)).unique
  · exact ⟨hα, laguerreDiagonal_apply _ _⟩
  · exact ⟨hα, fun n => (one_smul ℝ (laguerre α n)).symm⟩

-- Retaining only the zeroth basis vector gives a constant output on every polynomial.
example (p : ℝ[X]) : ∃ c : ℝ, laguerreDiagonal α (fun n => if n = 0 then 1 else 0) p = C c := by
  refine ⟨p.sum fun n c => c * n.factorial * Ring.choose (n + α) n, ?_⟩
  rw [laguerreDiagonal_eq_sum, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [zeroth]
  · intro i _ hi
    simp [hi]

example (T : ℝ[X] →ₗ[ℝ] ℝ[X]) :
    PowerSeries.coeff 0 (exponentialSymbol T) = T 1 ∧
    PowerSeries.coeff 1 (exponentialSymbol T) = -T X ∧
    PowerSeries.coeff 2 (exponentialSymbol T) = C (1 / 2) * T (X ^ 2) := by
  norm_num [coeff_exponentialSymbol, Nat.factorial]

-- For the eigenvalues n, only the first binomial difference survives. This checks both
-- the index shift by y and the substitution X(1+y), in all formal degrees.
example (hα : -1 < α) :
    let z := PowerSeries.C (X : ℝ[X]) * (1 + PowerSeries.X)
    exponentialSymbol (laguerreDiagonal α (fun n => n)) =
      exponentialSymbol LinearMap.id * (PowerSeries.X * (PowerSeries.C (C (1 + α)) - z)) := by
  intro z
  have hd := (MetaMathlibExt.binomial_inversion_iff (fun n => (n : ℝ))
    (fun j => if j = 1 then 1 else 0)).mp (by
      intro n
      cases n <;> simp [mul_ite])
  rw [laguerre_symbol_expansion α hα]
  dsimp only
  congr 1
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk]
  simp_rw [← hd]
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · rw [PowerSeries.coeff_succ_X_mul, first, map_sub, aeval_X, aeval_C,
        PowerSeries.algebraMap_apply, ← Polynomial.C_eq_algebraMap]
      simp [z]
    · intro i _ hi
      simp [hi]

end MathlibExtTest.LaguerreSymbol
