/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

/-! # Tests for the spectral arbitrariness of Tyaglov's sign pattern -/

open Matrix Polynomial
open MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Wanted

-- The proved theorem has the stated type.
example : tyaglovPatternSpectrallyArbitrary := tyaglovPatternSpectrallyArbitrary_holds

-- In order two, `X² - 5 X + 6` is realized with strict signs, so the trace is 5 and the
-- determinant is 6 although the lower diagonal entry is negative.
example : ∃ A : Matrix (Fin 2) (Fin 2) ℝ, 0 < A 0 0 ∧ 0 < A 0 1 ∧ A 1 0 < 0 ∧ A 1 1 < 0 ∧
    A.trace = 5 ∧ A.det = 6 := by
  have hd : (X ^ 2 - 5 * X + 6 : ℝ[X]).natDegree = 2 := by compute_degree!
  have hm : (X ^ 2 - 5 * X + 6 : ℝ[X]).Monic := by monicity!
  obtain ⟨A, hs, hA⟩ := tyaglovPatternSpectrallyArbitrary_holds 2 le_rfl _ hm hd
  refine ⟨A, sign_eq_one_iff.mp (hs 0 0), sign_eq_one_iff.mp (hs 0 1),
    sign_eq_neg_one_iff.mp (hs 1 0), sign_eq_neg_one_iff.mp (hs 1 1), ?_, ?_⟩
  · have h := A.trace_eq_neg_charpoly_coeff
    rw [hA] at h
    simpa [coeff_X, coeff_ofNat_mul, coeff_ofNat_succ] using h
  · have h := A.det_eq_sign_charpoly_coeff
    rw [hA] at h
    simpa [coeff_X, coeff_ofNat_mul] using h

-- In order three, the middle diagonal entry and the far corner vanish, yet `(X - 1) ^ 3` is
-- realized: a prescribed nonzero triple root.
example : ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A 1 1 = 0 ∧ A 0 2 = 0 ∧ 0 < A 1 2 ∧ A 2 1 < 0 ∧
    A.charpoly = (X - C 1) ^ 3 := by
  obtain ⟨A, hs, hA⟩ := tyaglovPatternSpectrallyArbitrary_holds 3 (by decide)
    ((X - C 1) ^ 3) ((monic_X_sub_C 1).pow 3) (by rw [natDegree_pow, natDegree_X_sub_C])
  exact ⟨A, sign_eq_zero_iff.mp (hs 1 1), sign_eq_zero_iff.mp (hs 0 2),
    sign_eq_one_iff.mp (hs 1 2), sign_eq_neg_one_iff.mp (hs 2 1), hA⟩

-- The bound `2 ≤ n` is needed: in order one the pattern is `(+)`, and `X + 1` is not realized.
example : ¬ ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
    (∀ i j, SignType.sign (A i j) = tyaglovPattern 1 i j) ∧ A.charpoly = X + C 1 := by
  rintro ⟨A, hs, hA⟩
  have hpos : 0 < A 0 0 := sign_eq_one_iff.mp (hs 0 0)
  have h := congrArg (eval 0) hA
  simp [Matrix.charpoly] at h
  linarith
