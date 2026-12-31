/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.TrailingWronskian

open MathlibExt Polynomial

-- Two independent polynomials admit a normalized pair even in positive characteristic.
example {K : Type*} [Field K] (f : Fin 2 → K[X]) (hf : LinearIndependent K f) :
    ∃ A : Matrix (Fin 2) (Fin 2) K, IsUnit A ∧
      let g := fun j => ∑ k, f k * C (A k j)
      (g 0).natTrailingDegree < (g 1).natTrailingDegree ∧
      (g 0).coeff (g 1).natTrailingDegree = 0 ∧ (g 1).trailingCoeff = 1 := by
  obtain ⟨A, d, hA, hd, _, hp, he⟩ :=
    exists_basis_distinct_least_coefficients_of_pos (by decide) f hf
  refine ⟨A, hA, ?_⟩
  dsimp only
  rw [trailingCoeff, he 0, he 1, hp 1 0, hp 1 1]
  exact ⟨hd (by decide), by simp, by simp⟩
