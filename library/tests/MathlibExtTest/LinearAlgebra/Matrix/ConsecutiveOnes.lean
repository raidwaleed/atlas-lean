/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import MathlibExt.LinearAlgebra.Matrix.ConsecutiveOnes

open ConsecutiveOnes

-- Swapping the last two rows closes the gap in column 0 and leaves column 1 consecutive.
-- Column 2 has no ones.
example : (!![1, 0, 0; 0, 1, 0; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ).IsTotallyUnimodular := by
  refine consecutive_implies_tu _ ?_ ⟨Equiv.swap 1 2, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · simp only [Set.ordConnected_def, Set.subset_def, Set.mem_Icc, Set.mem_ofPred]
    decide

example {n : Type*} [Finite n] (A : Matrix Empty n ℤ) : A.IsTotallyUnimodular := by
  refine consecutive_implies_tu A (fun i => nomatch i) ⟨(Fintype.equivFin _).symm, ?_⟩
  simp [Set.ordConnected_def]

example {m : Type*} [Fintype m] (A : Matrix m Empty ℤ) : A.IsTotallyUnimodular :=
  consecutive_implies_tu A (fun _ j => nomatch j) ⟨(Fintype.equivFin _).symm, fun j => nomatch j⟩
