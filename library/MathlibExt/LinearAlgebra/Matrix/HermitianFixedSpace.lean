/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.Analysis.InnerProductSpace.NormalCommutator

/-!
# Fixed points of a unital sum of Hermitian conjugations

`Matrix.commute_of_sum_hermitian_mul_eq_self` applies to all fixed matrices, not just
Hermitian ones.
-/

open scoped ComplexOrder

namespace Matrix

/-- Let `a` be a finite family of Hermitian complex matrices whose squares sum to the identity.
Every complex matrix `Y` fixed by `Y ↦ ∑ i, a i * Y * a i` commutes with each `a j`. -/
public theorem commute_of_sum_hermitian_mul_eq_self {d m : ℕ}
    (a : Fin m → Matrix (Fin d) (Fin d) ℂ) (ha : ∀ i, (a i).IsHermitian)
    (h1 : ∑ i, a i ^ 2 = 1) (Y : Matrix (Fin d) (Fin d) ℂ)
    (hY : ∑ i, a i * Y * a i = Y) (j : Fin m) : a j * Y = Y * a j := by
  let C (i : Fin m) := a i * Y - Y * a i
  have hsum : ∑ i, (a i * C i - C i * a i) = 0 := by
    calc
      _ = ((∑ i, a i ^ 2) * Y - ∑ i, a i * Y * a i) -
          ((∑ i, a i * Y * a i) - Y * ∑ i, a i ^ 2) := by
        simp only [C, sq, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by simp only [h1, hY, one_mul, mul_one, sub_self]
  have htrace : ∑ i, ((C i)ᴴ * C i).trace = 0 := by
    calc
      _ = (Yᴴ * ∑ i, (a i * C i - C i * a i)).trace := by
        rw [Matrix.mul_sum, trace_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simpa only [(ha i).eq] using trace_conjTranspose_mul_sub_mul_mul (a i) Y (C i)
      _ = 0 := by rw [hsum, Matrix.mul_zero, trace_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ (posSemidef_conjTranspose_mul_self (C i)).trace_nonneg)).mp htrace
  exact sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp (hz j (Finset.mem_univ j)))

end Matrix
