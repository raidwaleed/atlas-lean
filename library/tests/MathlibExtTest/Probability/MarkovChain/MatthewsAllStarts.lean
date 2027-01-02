/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.MatthewsAllStarts

/-! # Boundary cases and outside starts for Matthews' bounds -/

open Finset MathlibExt MathlibExt.Probability.FiniteMarkovChain.Matthews
open scoped ENNReal

namespace MatthewsAllStartsTest

private theorem reachable (M : ℕ) (i j : Fin (M + 1)) :
    ∃ n : ℕ, 0 < ((StochasticMatrix.uniform M).toMatrix ^ n) i j := by
  refine ⟨1, ?_⟩
  rw [pow_one]
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos _))

/-- The single-state chain has covered every state at time zero. -/
example : coverTailSum (StochasticMatrix.uniform 0).toMatrix univ 0 = 0 := by
  rw [← meanCover_eq_coverTailSum]
  have h := (matthews_bounds_all_starts _ (reachable 0) 0).1
  simpa using h

/-- A singleton tested from outside has a positive hitting time. The lower-bound
expression is nevertheless zero since there are no distinct pairs and `H_0 = 0`. -/
example :
    let A : Finset (Fin 3) := {1}
    let P := StochasticMatrix.uniform 2
    (⨅ i ∈ A, ⨅ j ∈ A, ⨅ (_ : i ≠ j), meanCover P {j} i) *
      ENNReal.ofReal (harmonic (A.card - 1)) = 0 ∧ 1 ≤ (meanCover P A 0).toReal := by
  intro A P
  refine ⟨by simp [A], ?_⟩
  have h := (cover_equations P (reachable 2) A 0).2.2
  have h₀ : 0 ∉ A := by simp [A]
  have hA : A ≠ ∅ := by simp [A]
  rw [erase_eq_of_notMem h₀, ite_eq_right hA] at h
  rw [h]
  exact le_add_of_nonneg_right
    (sum_nonneg fun i _ ↦ mul_nonneg (P.nonneg _ i) ENNReal.toReal_nonneg)

/-- Starting at zero, the pair of targets one and two gives the lower bound with
harmonic factor `H_1 = 1`, using both orders but neither diagonal entry. -/
example :
    let P := StochasticMatrix.uniform 2
    min (meanCover P {2} 1) (meanCover P {1} 2) ≤ meanCover P univ 0 := by
  have h := (matthews_bounds_all_starts _ (reachable 2) 0).2 {1, 2}
  have size : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  rw [size, Finset.iInf_insert, Finset.iInf_singleton] at h
  simp only [Finset.iInf_insert, Finset.iInf_singleton] at h
  simpa [harmonic, show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide] using h

/-- For a chain on Boolean states the upper harmonic factor is already one. -/
example (P : Matrix Bool Bool ℝ) (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ i, ∑ j, P i j = 1)
    (hi : ∀ i j, ∃ n : ℕ, 0 < (P ^ n) i j) (x : Bool) :
    coverTailSum P univ x ≤ ⨆ i, ⨆ j, coverTailSum P {j} i := by
  have h := (matthews_cover_all_starts P (by decide) hn hs hi x).1
  simpa using h

end MatthewsAllStartsTest
