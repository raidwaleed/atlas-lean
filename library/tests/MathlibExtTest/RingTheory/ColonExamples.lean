/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.ColonExamples

open Polynomial in
-- The union contains one, but the greatest ideal with the same eventual powers does not.
example (F : Type*) [Field F] :
    let Q := Ideal.span ({(X : F[X]) ^ 2} : Set F[X])
    let I := Ideal.span {Ideal.Quotient.mk Q X}
    (∃ k : ℕ, 1 ≤ k ∧ (1 : F[X] ⧸ Q) ∈ (I ^ (k + 1)).colon (I ^ k : Ideal _)) ∧
      (1 : F[X] ⧸ Q) ∉ I := by
  intro Q I
  obtain ⟨_, h, hn⟩ := Ideal.nilpotent_colon_union F
  refine ⟨?_, fun h₁ ↦ hn 1 h₁ (one_mem _)⟩
  obtain ⟨k, hk, hmem⟩ := Set.mem_iUnion₂.mp (h.symm ▸ Set.mem_univ (1 : F[X] ⧸ Q))
  exact ⟨k, hk, hmem⟩

open MvPolynomial in
-- The degree-four monomial absent from the generating list belongs to the closure.
example (F : Type*) [Field F] :
    let x := (X (0 : Fin 2) : MvPolynomial (Fin 2) F)
    let y := (X (1 : Fin 2) : MvPolynomial (Fin 2) F)
    let J := Ideal.span {x ^ 4, x ^ 3 * y, x * y ^ 3, y ^ 4}
    x ^ 2 * y ^ 2 ∈ ⋃ k ≥ (1 : ℕ), ((J ^ (k + 1)).colon (J ^ k : Ideal _) : Set _) := by
  intro x y J
  rw [Ideal.quartic_colon_union F]
  have hx : x ∈ Ideal.span {x, y} := Ideal.subset_span (by simp)
  have hy : y ∈ Ideal.span {x, y} := Ideal.subset_span (by simp)
  rw [show 4 = 2 + 2 from rfl, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx 2) (Ideal.pow_mem_pow hy 2)
