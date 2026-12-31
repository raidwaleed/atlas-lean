/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.LinearAlgebra.Matrix.ToLin
import MathlibExt.LinearAlgebra.Matrix.ReducedRowEchelon

/-!
# Polynomial bases with distinct least exponents
-/

open Polynomial Matrix

namespace MathlibExt

open LinearAlgebra.Matrix.ReducedRowEchelonWanted

/-- Over any field, an invertible change of columns of a finite linearly independent
family of polynomials gives polynomials with strictly increasing least exponents `d j`.
All coefficients below `d j` in column `j` vanish, and the coefficients at the selected
exponents form the identity matrix. The family may be empty. -/
public theorem exists_basis_distinct_least_coefficients {K : Type*} [Field K] (r : ℕ)
    (f : Fin r → K[X]) (hf : LinearIndependent K f) :
    ∃ (A : Matrix (Fin r) (Fin r) K) (d : Fin r → ℕ), IsUnit A ∧ StrictMono d ∧
      let g := fun j => ∑ k, f k * C (A k j)
      (∀ j m, m < d j → (g j).coeff m = 0) ∧
      (∀ i j, (g j).coeff (d i) = if i = j then 1 else 0) ∧
      ∀ j, (g j).natTrailingDegree = d j := by
  let N := Finset.univ.sup (fun k => (f k).natDegree) + 1
  have hN (k : Fin r) : (f k).natDegree < N :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun k => (f k).natDegree) (Finset.mem_univ k))
  let M := Matrix.of fun k (m : Fin N) => (f k).coeff m.val
  obtain ⟨_, P, hR, hP, rfl⟩ := exists_isReducedRowEchelon_rowEquivalent M
  -- The row operation P on coefficients acts on the polynomial family by Pᵀ on the right.
  let g := fun j => ∑ k, f k * C (P j k)
  have hg (j : Fin r) : g j ≠ 0 := by
    intro hz
    apply (Matrix.linearIndependent_rows_of_isUnit hP).ne_zero j
    exact funext (Fintype.linearIndependent_iff.mp hf (P j) (by
      simpa only [g, smul_eq_C_mul, mul_comm] using hz))
  have hcoeff (j : Fin r) (m : Fin N) : (g j).coeff m.val = (P * M) j m := by
    simp only [g, finsetSum_coeff, coeff_mul_C, Matrix.mul_apply, M, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hpivot (j : Fin r) : ∃ c, (P * M).IsLeadingEntry j c := by
    apply Matrix.row_ne_zero_iff_exists_isLeadingEntry.mp
    intro hz
    apply hg j
    ext m
    rw [coeff_zero]
    by_cases hm : m < N
    · exact (hcoeff j ⟨m, hm⟩).trans (congrFun hz ⟨m, hm⟩)
    · rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro k _
      rw [coeff_mul_C, coeff_eq_zero_of_natDegree_lt ((hN k).trans_le (le_of_not_gt hm)), zero_mul]
  choose c hc using hpivot
  have hmono : StrictMono c := by
    intro i j hij
    by_contra! hji
    exact (hc j).2 (hR.isRowEchelon hij fun m hm => (hc i).1 m (hm.trans_le hji))
  have hlow (j : Fin r) (m : ℕ) (hm : m < (c j).val) : (g j).coeff m = 0 :=
    (hcoeff j ⟨m, hm.trans (c j).isLt⟩).trans ((hc j).1 _ hm)
  refine ⟨Pᵀ, fun j => (c j).val, P.isUnit_transpose.mpr hP, fun _ _ h => hmono h,
    hlow, ?_, ?_⟩
  · intro i j
    refine (hcoeff j (c i)).trans ?_
    simpa only [Matrix.col_apply, Pi.single_apply, eq_comm] using
      congrFun (hR.col_eq_single_of_isLeadingEntry (hc i)) j
  · intro j
    have hne : (g j).coeff (c j).val ≠ 0 := (hcoeff j (c j)).trans_ne (hc j).2
    exact le_antisymm (natTrailingDegree_le_of_ne_zero hne) (le_natTrailingDegree (hg j) (hlow j))

/-- For `r ≥ 1` linearly independent polynomials over a field, an invertible right change of
basis gives strictly increasing least exponents, zeros below each least exponent and the
identity matrix of coefficients at those exponents. The lower bound on `r` matches the page;
`exists_basis_distinct_least_coefficients` also allows the empty family. -/
public theorem exists_basis_distinct_least_coefficients_of_pos {K : Type*} [Field K] {r : ℕ}
    (_hr : 1 ≤ r) (f : Fin r → K[X]) (hf : LinearIndependent K f) :
    ∃ (A : Matrix (Fin r) (Fin r) K) (d : Fin r → ℕ), IsUnit A ∧ StrictMono d ∧
      let g := fun j => ∑ k, f k * C (A k j)
      (∀ j m, m < d j → (g j).coeff m = 0) ∧
      (∀ i j, (g j).coeff (d i) = if i = j then 1 else 0) ∧
      ∀ j, (g j).natTrailingDegree = d j :=
  exists_basis_distinct_least_coefficients r f hf

end MathlibExt
