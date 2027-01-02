/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.Algebra.Polynomial.Wronskian
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer
import MathlibExt.LinearAlgebra.Matrix.ReducedRowEchelon

/-!
# Least exponents of polynomial bases and Wronskians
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

private lemma exists_derivative_factor {K : Type*} [Field K] (p : K[X]) (i : ℕ) :
    ∃ q : K[X], X ^ i * derivative^[i] p = X ^ p.natTrailingDegree * q ∧
      constantCoeff q = p.trailingCoeff * (p.natTrailingDegree.descFactorial i : K) := by
  have hcoeff (m : ℕ) : (X ^ i * derivative^[i] p).coeff m =
      p.coeff m * (m.descFactorial i : K) := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul, mul_comm]
    · rw [Nat.descFactorial_of_lt (lt_of_not_ge h), Nat.cast_zero, mul_zero]
  have hdiv : X ^ p.natTrailingDegree ∣ X ^ i * derivative^[i] p := by
    refine X_pow_dvd_iff.mpr fun m hm => ?_
    rw [hcoeff, coeff_eq_zero_of_lt_natTrailingDegree hm, zero_mul]
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨q, hq, ?_⟩
  have h := hcoeff p.natTrailingDegree
  rw [hq, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at h
  exact h

-- Scale derivative column i by X^i in the library's transposed convention. Removing the
-- common power of X from each polynomial row leaves a falling-factorial matrix at zero.
private lemma exists_wronskian_factor {K : Type*} [Field K] {r : ℕ} (g : Fin r → K[X]) :
    let d := fun j => (g j).natTrailingDegree
    ∃ w : K[X], X ^ r.choose 2 * MetaMathlibExt.polynomialWronskian g = X ^ (∑ j, d j) * w ∧
      w.coeff 0 = (∏ j, (g j).trailingCoeff) * (vandermonde fun j => (d j : K)).det := by
  intro d
  choose b hb hb0 using fun j (i : Fin r) => exists_derivative_factor (g j) i.val
  let B := Matrix.of b
  refine ⟨B.det, ?_, ?_⟩
  · let M := Matrix.of fun j i : Fin r => derivative^[i.val] (g j)
    have hmat : (Matrix.of fun j i : Fin r => X ^ i.val * M j i) =
        Matrix.of fun j i : Fin r => X ^ d j * B j i := by
      ext j i : 1
      exact hb j i
    have h := congrArg Matrix.det hmat
    rw [det_mul_row, det_mul_column, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      Fin.sum_univ_eq_sum_range (fun i => i) r, Finset.sum_range_id, ← Nat.choose_two_right] at h
    exact h
  · let V := Matrix.of fun j i : Fin r => (descPochhammer K i.val).eval (d j : K)
    have hmat : constantCoeff.mapMatrix B =
        Matrix.of fun j i : Fin r => (g j).trailingCoeff * V j i := by
      ext j i
      change constantCoeff (b j i) = (g j).trailingCoeff * (descPochhammer K i.val).eval (d j : K)
      rw [descPochhammer_eval_eq_descFactorial]
      exact hb0 j i
    rw [← constantCoeff_apply, RingHom.map_det, hmat, det_mul_column,
      det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun i : Fin r => descPochhammer K i.val)
        (fun _ => descPochhammer_natDegree K _) (fun _ => monic_descPochhammer K _)]

/-- Over a field of characteristic zero, let the nonzero polynomials `g j` have pairwise
distinct least exponents `d j`, in any order. Their sum of exponents is at least `r.choose 2`.
At the difference `N`, the Wronskian with ordinary derivative orders down the rows has
nonzero coefficient equal to the product of the trailing coefficients times the Vandermonde
product of the `d j` in column order. All lower coefficients vanish, also for `r = 0`. -/
public theorem wronskian_lowest_coefficient {K : Type*} [Field K] [CharZero K] (r : ℕ)
    (g : Fin r → K[X]) (hg : ∀ j, g j ≠ 0) :
    let d := fun j => (g j).natTrailingDegree
    let W := (Matrix.of fun i j : Fin r => derivative^[i.val] (g j)).det
    let e := ∑ j, d j
    let N := e - r.choose 2
    Function.Injective d → r.choose 2 ≤ e ∧ (∀ m < N, W.coeff m = 0) ∧
      W.coeff N = (∏ j, (g j).coeff (d j)) *
        ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((d j : K) - (d i : K)) ∧ W.coeff N ≠ 0 := by
  intro d W e N hd
  obtain ⟨w, hw, hw0⟩ := exists_wronskian_factor g
  have hn : w.coeff 0 ≠ 0 := by
    rw [hw0]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ =>
      coeff_natTrailingDegree_ne_zero.mpr (hg j))
      (det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp hd))
  have hW : MetaMathlibExt.polynomialWronskian g = W := by
    unfold W
    rw [← det_transpose]
    rfl
  rw [hW] at hw
  change X ^ r.choose 2 * W = X ^ e * w at hw
  -- The coefficient at e is nonzero, so natural subtraction below does not truncate.
  have he := congrArg (fun p : K[X] => p.coeff e) hw
  rw [coeff_X_pow_mul', coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at he
  have hle : r.choose 2 ≤ e := by
    by_contra h
    rw [ite_eq_right h] at he
    exact hn he.symm
  rw [ite_eq_left hle] at he
  refine ⟨hle, ?_, he.trans ?_, he.trans_ne hn⟩
  · intro m hm
    have h := congrArg (fun p : K[X] => p.coeff (m + r.choose 2)) hw
    rw [coeff_X_pow_mul, coeff_X_pow_mul', ite_eq_right (not_le.mpr (Nat.lt_sub_iff_add_lt.mp hm))]
      at h
    exact h
  · rw [hw0, det_vandermonde]
    rfl

/-- For a nonempty family of nonzero polynomials over a characteristic-zero field with
pairwise distinct least exponents, the first nonzero Wronskian coefficient is the product
of their trailing coefficients and the signed Vandermonde product in the given column order.
Its index is the sum of the least exponents minus `r.choose 2`, which is nonnegative.
The page assumes `1 ≤ r`; `wronskian_lowest_coefficient` also covers the empty determinant. -/
public theorem wronskian_lowest_coefficient_of_pos {K : Type*} [Field K] [CharZero K] {r : ℕ}
    (_hr : 1 ≤ r) (g : Fin r → K[X]) (hg : ∀ j, g j ≠ 0) :
    let d := fun j => (g j).natTrailingDegree
    let W := (Matrix.of fun i j : Fin r => derivative^[i.val] (g j)).det
    let e := ∑ j, d j
    let N := e - r.choose 2
    Function.Injective d → r.choose 2 ≤ e ∧ (∀ m < N, W.coeff m = 0) ∧
      W.coeff N = (∏ j, (g j).coeff (d j)) *
        ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((d j : K) - (d i : K)) ∧ W.coeff N ≠ 0 :=
  wronskian_lowest_coefficient r g hg

end MathlibExt
