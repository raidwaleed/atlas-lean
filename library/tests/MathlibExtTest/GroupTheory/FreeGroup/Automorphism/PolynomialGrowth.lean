/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.Automorphism.PolynomialGrowth
import Mathlib.Tactic.Linarith

/-!
# Triangular covers for inner automorphisms

Conjugating by a fixed element at each step adds at most twice its word length. This gives a
linear bound before cyclic reduction and so tests the theorem in every rank, including zero.
-/

namespace MathlibExtTest.GroupTheory.FreeGroupAutomorphism

open FreeGroup (of norm norm_one norm_mul_le norm_inv_eq reduceCyclically)

example {n : ℕ} (g : FreeGroup (Fin n)) :
    ∃ d : ℕ, 0 < d ∧ ∃ (S : Type) (_ : Finite S) (r : S → ℕ) (α : MulAut (FreeGroup S)),
      (∀ s : S, let H := Subgroup.closure (of '' {t | r t < r s})
        ∃ u ∈ H, ∃ v ∈ H, α (of s) = u * of s * v) ∧
      ∃ j : FreeGroup (Fin n) →* FreeGroup S, Function.Injective j ∧
        ∀ w, j ((MulAut.conj g ^ d) w) = α (j w) := by
  apply FreeGroup.exists_triangularCover_of_polynomialGrowth
  intro w
  refine ⟨norm w + 2 * norm g, 1, fun k => ?_⟩
  have h (m : ℕ) : norm ((MulAut.conj g ^ m) w) ≤ norm w + m * (2 * norm g) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, MulAut.conj_apply]
      exact (norm_mul_le _ _).trans (by
        rw [norm_inv_eq]
        linarith [norm_mul_le g ((MulAut.conj g ^ m) w)])
  have hl := congrArg List.length
    (reduceCyclically.conj_conjugator_reduceCyclically ((MulAut.conj g ^ k) w).toWord)
  simp only [List.length_append] at hl
  rw [pow_one]
  have hle := h k
  rw [norm] at hle
  nlinarith

end MathlibExtTest.GroupTheory.FreeGroupAutomorphism
