/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.UnbiasedComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open PhyslibExt.QuantumInfo.UnbiasedComplement
open scoped InnerProductSpace Matrix

namespace PhyslibExtTest.QuantumInfo.UnbiasedComplement

/-- An amplitude of squared modulus one half. -/
private def w : ℂ := ⟨1 / 2, 1 / 2⟩

/-- The two Hadamard columns with a common phase. -/
private def columns (j : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![w, if j = 0 then w else -w]

private lemma orthonormal_columns : Orthonormal ℂ columns := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [columns, dotProduct, Fin.sum_univ_two, w, RCLike.star_def,
      Complex.mul_re, Complex.mul_im]

/-- Computational and Hadamard bases of a qubit. -/
private def pair : Fin 2 → ONB 2 :=
  ![EuclideanSpace.basisFun _ _, OrthonormalBasis.mk orthonormal_columns
    (orthonormal_columns.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge]

private lemma unbiased_pair : Pairwise fun i j => Unbiased (pair i) (pair j) := by
  have h : Unbiased (pair 0) (pair 1) := by
    intro i j
    simp only [pair, Matrix.cons_val_zero, Matrix.cons_val_one, OrthonormalBasis.coe_mk,
      EuclideanSpace.basisFun_inner]
    fin_cases i <;> fin_cases j <;> norm_num [columns, Complex.sq_norm, Complex.normSq_apply, w]
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  · exact h
  · intro p q
    rw [norm_inner_symm]
    exact h q p

example : traceless (pair 0) ⟂ traceless (pair 1) :=
  traceless_orthogonal le_rfl _ _ (unbiased_pair (by decide))

example : ¬Unbiased (pair 0) (pair 0) := by
  intro h
  have he := h 0 0
  norm_num [(pair 0).inner_eq_ite] at he

/-- An actual two-element basis of the remaining space. -/
private def a : OrthonormalBasis (Fin 2) ℝ (remaining pair) :=
  (stdOrthonormalBasis ℝ (remaining pair)).reindex
    (finCongr (remaining_dimension le_rfl pair unbiased_pair).1)

-- A non-Hermitian matrix unit with an imaginary coefficient.
example : (∑ j, (a j : Herm 2).mat * Matrix.single 0 1 Complex.I * (a j : Herm 2).mat) ∈
    complexSpan (remaining pair) :=
  (conjugation_projection le_rfl pair unbiased_pair a _).1

example : (∑ j, (a j : Herm 2).mat ^ 2) = 1 := sum_sq le_rfl pair unbiased_pair a

example (B : Fin 4 → ONB 2) : ¬Pairwise fun i j => Unbiased (B i) (B j) := by
  intro h
  have := cardinality_bound le_rfl B h
  omega

-- Retaining only the computational basis breaks the identity already at `Y = 1`.
example :
    let B := fun _ : Fin 1 => pair 0
    let b := stdOrthonormalBasis ℝ (remaining B)
    (∑ j, (b j : Herm 2).mat ^ 2) ≠ ∑ j, (b j : Herm 2).mat.trace • (b j : Herm 2).mat := by
  intro B b
  have h : Pairwise fun i j => Unbiased (B i) (B j) := fun i j hij =>
    (hij (Subsingleton.elim i j)).elim
  simpa [sq] using conjugation_ne_of_fewer le_rfl (by decide) B h b

end PhyslibExtTest.QuantumInfo.UnbiasedComplement
