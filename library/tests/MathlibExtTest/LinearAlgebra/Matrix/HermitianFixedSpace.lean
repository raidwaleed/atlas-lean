/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Idempotent
import MathlibExt.LinearAlgebra.Matrix.HermitianFixedSpace

/-! # Tests for fixed points of Hermitian conjugation sums -/

open Matrix

/-- A matrix fixed by pinching along a projection and its complement commutes with the
projection, without any self-adjointness hypothesis on the fixed matrix. -/
example {d : ℕ} (P Y : Matrix (Fin d) (Fin d) ℂ) (hP : P.IsHermitian)
    (h : IsIdempotentElem P) (hY : P * Y * P + (1 - P) * Y * (1 - P) = Y) :
    P * Y = Y * P := by
  refine commute_of_sum_hermitian_mul_eq_self ![P, 1 - P] ?_ ?_ Y ?_ 0
  · exact Fin.forall_fin_two.mpr ⟨hP, isHermitian_one.sub hP⟩
  · simp [Fin.sum_univ_two, sq, h.eq, h.one_sub.eq]
  · simpa [Fin.sum_univ_two] using hY

/-- The family consisting of the identity and zero fixes every matrix. -/
example {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℂ) (j : Fin 2) :
    ![1, 0] j * Y = Y * ![1, 0] j := by
  refine commute_of_sum_hermitian_mul_eq_self ![1, 0] ?_ ?_ Y ?_ j
  · exact Fin.forall_fin_two.mpr ⟨isHermitian_one, isHermitian_zero⟩
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
