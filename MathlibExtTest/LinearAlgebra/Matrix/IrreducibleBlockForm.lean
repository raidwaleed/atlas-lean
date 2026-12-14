/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.Matrix.IrreducibleBlockForm

/-! # Tests for `isSupportIrreducible_iff_no_permuted_zero_lower_block`

Focused positive nonzero tests for both directions of
`isSupportIrreducible_iff_no_permuted_zero_lower_block` on concrete $2 \times 2$ real matrices,
plus a genuine negative boundary test showing that dropping the nontriviality condition $0 < k$
breaks the equivalence for a support-irreducible matrix.
-/

namespace MetaMathlibExt.Matrix.Test

/-- Positive nonzero test (forward direction): the $2 \times 2$ matrix
$A = \begin{pmatrix} 0 & 2 \\ 3 & 0 \end{pmatrix}$ over $\mathbb{R}$ is support-irreducible,
so no permutation conjugates $A$ into a block upper triangular matrix with a positive-size zero
lower-left block. -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 3, 0]
    IsSupportIrreducible A ∧
    ¬ ∃ (σ : Equiv.Perm (Fin 2)) (k : ℕ), 0 < k ∧ k < 2 ∧
      ∀ i j : Fin 2, k ≤ i.val → j.val < k →
        (σ.permMatrix ℝ * A * (σ.permMatrix ℝ).transpose) i j = 0 := by
  intro A
  have hirr : IsSupportIrreducible A := by
    refine IsSupportIrreducible.of_forall_ne_zero fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  exact ⟨hirr, (isSupportIrreducible_iff_no_permuted_zero_lower_block (by omega) A).mp hirr⟩

/-- Positive nonzero test (backward direction): the upper triangular matrix
$B = \begin{pmatrix} 1 & 2 \\ 0 & 3 \end{pmatrix}$ over $\mathbb{R}$ has a zero lower-left
$1 \times 1$ block under $\sigma = 1$, $k = 1$, hence is not support-irreducible. -/
example :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 0, 3]
    ¬ IsSupportIrreducible B := by
  intro B h
  have hno := (isSupportIrreducible_iff_no_permuted_zero_lower_block (by omega) B).mp h
  apply hno
  refine ⟨1, 1, by omega, by omega, fun i j hi hj => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [B] at hi hj ⊢

/-- Negative boundary test: dropping only $0 < k$ makes the characterization fail for the
support-irreducible matrix $A = \begin{pmatrix} 0 & 2 \\ 3 & 0 \end{pmatrix}$ (taking $k = 0$
makes the lower-left block condition vacuous). -/
example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 3, 0]
    IsSupportIrreducible A ∧
    ∃ (σ : Equiv.Perm (Fin 2)) (k : ℕ), k < 2 ∧
      ∀ i j : Fin 2, k ≤ i.val → j.val < k →
        (σ.permMatrix ℝ * A * (σ.permMatrix ℝ).transpose) i j = 0 := by
  intro A
  have hirr : IsSupportIrreducible A := by
    refine IsSupportIrreducible.of_forall_ne_zero fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> simp [A] at hij ⊢
  exact ⟨hirr, ⟨1, 0, by omega, fun _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩⟩

end MetaMathlibExt.Matrix.Test
