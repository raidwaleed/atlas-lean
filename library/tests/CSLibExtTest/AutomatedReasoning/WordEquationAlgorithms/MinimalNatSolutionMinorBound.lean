/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.MinimalNatSolutionMinorBound
import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.MinorBoundIdentityRows
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the determinant bound for minimal natural solutions

If the inequality matrix is the identity, it is enough to bound the determinants of the square
submatrices of the equality matrix. The equation $2x - 3y = 1$ has the minimal natural solution
$(2, 1)$, and the theorem applies to it with $M = 3$. A natural solution that is not minimal need
not satisfy the bound: in one variable without constraints, $M = 1$ is allowed and $w = 0$, but
every natural number is a solution.
-/

public section

namespace CSLibExtTest.AutomatedReasoning.WordEquationAlgorithms.MinimalNatSolutionMinorBound

open Cslib.AutomatedReasoning.MinimalSolutions Matrix

example {m r : ℕ} (hr : 1 ≤ r) {A : Matrix (Fin m) (Fin r) ℤ} {b : Fin m → ℤ} {d : Fin r → ℤ}
    {M : ℝ} (hM : 1 ≤ M)
    (hA : ∀ (k : ℕ) (f : Fin k → Fin m) (g : Fin k → Fin r), StrictMono f → StrictMono g →
      |((A.submatrix f g).det : ℝ)| ≤ M)
    {q : Fin r → ℤ} (hq : IsComponentwiseMinimalNatSolution A 1 b d q) (j : Fin r) :
    (q j : ℝ) ≤ (∑ i, |(b i : ℝ)| + ∑ i, |(d i : ℝ)| + r) * M :=
  hq.le_of_abs_det_submatrix_le hr (abs_det_submatrix_append_one_le A hM hA) j

private theorem isComponentwiseMinimalNatSolution_two_one : IsComponentwiseMinimalNatSolution
    !![2, -3] (0 : Matrix (Fin 0) (Fin 2) ℤ) ![1] ![] ![2, 1] := by
  refine ⟨⟨by decide, by decide, fun i => i.elim0⟩, fun y ⟨h0, hA, _⟩ hle => ?_⟩
  have h1 : 2 * y 0 + -3 * y 1 = 1 := by simpa [mulVec, dotProduct] using congrFun hA 0
  have h2 : 0 ≤ y 1 := h0 1
  have h3 : y 0 ≤ 2 := hle 0
  intro j
  fin_cases j
  · change (2 : ℤ) ≤ y 0
    omega
  · change (1 : ℤ) ≤ y 1
    omega

example (j : Fin 2) : ((![2, 1] j : ℤ) : ℝ) ≤ (1 + 0 + 2) * 3 := by
  have h := isComponentwiseMinimalNatSolution_two_one.le_of_abs_det_submatrix_le (M := 3)
    (by decide) (fun k f g hf hg => ?_) j
  · simpa using h
  · match k with
    | 0 => simp
    | 1 =>
      have hf0 : f 0 = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [det_fin_one, submatrix_apply, hf0]
      generalize g 0 = l
      fin_cases l <;> norm_num [Fin.append, Fin.addCases]
    | k + 2 =>
      have := hf (show (0 : Fin (k + 2)) < 1 from Fin.mk_lt_mk.2 zero_lt_one)
      exact absurd (Subsingleton.elim (α := Fin 1) (f 0) (f 1)) this.ne

example (A C : Matrix (Fin 0) (Fin 1) ℤ) (b d : Fin 0 → ℤ) :
    (∀ (k : ℕ) (f : Fin k → Fin (0 + 0)) (g : Fin k → Fin 1), StrictMono f → StrictMono g →
      |(((of (Fin.append A C)).submatrix f g).det : ℝ)| ≤ 1) ∧
    ∃ q : Fin 1 → ℤ, ((∀ j, 0 ≤ q j) ∧ A *ᵥ q = b ∧ ∀ i, d i ≤ (C *ᵥ q) i) ∧
      ¬ (q 0 : ℝ) ≤ (∑ i, |(b i : ℝ)| + ∑ i, |(d i : ℝ)| + (1 : ℕ)) * 1 := by
  refine ⟨fun k f g _ _ => ?_, ![5], ⟨by decide, Subsingleton.elim _ _, fun i => i.elim0⟩, by
    norm_num⟩
  cases k with
  | zero => simp
  | succ k => exact (f 0).elim0

end CSLibExtTest.AutomatedReasoning.WordEquationAlgorithms.MinimalNatSolutionMinorBound
