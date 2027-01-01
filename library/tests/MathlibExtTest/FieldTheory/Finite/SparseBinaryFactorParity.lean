/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.ComputeDegree
import MathlibExt.FieldTheory.Finite.SparseBinaryFactorParity

/-! Tests for `MathlibExt.FieldTheory.Finite.SparseBinaryFactorParity`. -/

open Polynomial

/-- The exponent `1` is allowed for every odd degree above `3`. -/
private theorem isBluherExponentSet_one {n : ℕ} (h : 3 < n) : IsBluherExponentSet n {1} := by
  intro i hi
  obtain rfl := Finset.mem_singleton.1 hi
  exact ⟨one_pos, by omega, Or.inl ⟨odd_one, by omega⟩⟩

/-- The exponent `2` is not allowed for the degree `5`. -/
example : ¬ IsBluherExponentSet 5 {2} := by
  intro h
  rcases (h 2 (by simp)).2.2 with h1 | h1
  · exact absurd h1.1 (by decide)
  · exact absurd h1 (by decide)

/-- `X ^ 5 + X + 1` is reducible over the field with two elements. -/
example : ¬ Irreducible (X ^ 5 + X + 1 : (ZMod 2)[X]) := by
  have h := ((isBluherExponentSet_one (n := 5) (by decide)).parity_card_irreducible_dvd
    (by decide)).2.2 (by decide)
  simpa [ofExponents] using h.2

/-- `X ^ 7 + X + 1` has an odd number of irreducible factors over the field with two elements. -/
example : Odd (Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ X ^ 7 + X + 1}) := by
  have h := ((isBluherExponentSet_one (n := 7) (by decide)).parity_card_irreducible_dvd
    (by decide)).2.1 (by decide)
  simpa [ofExponents] using h

/-- Without intermediate exponents: the discriminant of `X ^ 3 + 1` is `5` modulo eight. -/
example : (ofExponents ℤ 3 ∅).discr ≡ 5 [ZMOD 8] :=
  ((show IsBluherExponentSet 3 ∅ from fun _ h => absurd h (Finset.notMem_empty _)).discr_modEq
    (by decide)).2.2 (by decide)

/-- A determinant modulo eight with even entries off the diagonal. -/
example (a b : ZMod 8) : Matrix.det !![a, 2; 4, b] = a * b := by
  rw [Matrix.det_eq_prod_diag_of_even (by decide)]
  · simp
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | exact ⟨1, by simp; rfl⟩ |
      exact ⟨2, by simp; rfl⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (simp; rfl)

/-- The resultant of two monic polynomials need not be `1` modulo eight. -/
example : ¬ resultant (X : ℤ[X]) (X + C 2) ≡ 1 [ZMOD 8] := by
  have h := resultant_X_sub_C_left (X + C 2 : ℤ[X]) 1 0 (natDegree_X_add_C _).le
  rw [eval_add, eval_X, eval_C, zero_add, C_0, sub_zero] at h
  rw [natDegree_X, natDegree_X_add_C, h]
  decide
