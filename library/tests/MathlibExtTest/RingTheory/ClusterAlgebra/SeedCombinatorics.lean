/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.ClusterAlgebra.SeedCombinatorics
import MathlibExt.RingTheory.ClusterAlgebra.Mutation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Tests for acyclicity and standard exchange monomials -/

open MathlibExt.RingTheory.ClusterAlgebra

/-- The path `0 → 1 → 2` is acyclic, but mutating at `1` gives `0 → 2 → 1 → 0`. -/
example :
    let B : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 1; 0, -1, 0]
    IsAcyclicSeed B ∧ ¬ IsAcyclicSeed (matrixMutation 1 B) := by
  intro B
  constructor
  · apply Digraph.isAcyclic_iff_exists_isTopologicalOrder.mpr
    refine ⟨Equiv.refl (Fin 3), ?_⟩
    intro i j
    change 0 < B i j → i < j
    fin_cases i <;> fin_cases j <;> decide
  · intro h
    let C := matrixMutation 1 B
    apply (isAcyclicSeed_iff_no_return C).mp h 0 2 (by decide)
    have h₂₁ : (exchangeDigraph C).Adj 2 1 := show 0 < C 2 1 by decide
    have h₁₀ : (exchangeDigraph C).Adj 1 0 := show 0 < C 1 0 by decide
    exact (Relation.ReflTransGen.single h₂₁).tail h₁₀

/-- For the rank-two seed, the standard label selects `x₀'` and `x₁²`. -/
example (x y : ℚ) :
    let partner := fun j => (seedMutation j (![x, y], !![0, 1; -1, 0])).1 j
    IsStandardMonomial ![0, 2] ![1, 0] ∧
      exchangeMonomial ![x, y] partner ![0, 2] ![1, 0] = (1 + y) / x * y ^ 2 := by
  constructor
  · unfold IsStandardMonomial
    decide
  · simp [exchangeMonomial, seedMutation, Fin.prod_univ_two]

example : IsStandardMonomial (0 : Fin 1 → ℕ) 0 := fun _ => Or.inl rfl

example : ¬ IsStandardMonomial ![0, 2] ![0, 1] := by
  intro h
  have hd := (isStandardMonomial_iff_disjoint _ _).mp h
  have hu : (1 : Fin 2) ∈ Function.support ![(0 : ℕ), 2] := by simp
  exact Set.disjoint_left.mp hd hu (by simp)
