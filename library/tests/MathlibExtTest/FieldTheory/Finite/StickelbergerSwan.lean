/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.ComputeDegree
import MathlibExt.FieldTheory.Finite.StickelbergerSwan

/-! Tests for `MathlibExt.FieldTheory.Finite.StickelbergerSwan`. -/

open Polynomial

private theorem discr_sq_add_X (c : ℤ) : (X ^ 2 + X + C c : ℤ[X]).discr = 1 - 4 * c := by
  rw [discr_of_degree_eq_two (by compute_degree!)]
  have h (k : ℕ) (hk : k ≠ 0) : (C c).coeff k = 0 := coeff_C_of_ne_zero hk
  simp only [coeff_add, coeff_X_pow, coeff_X, h 1 one_ne_zero, h 2 two_ne_zero, coeff_C_zero]
  norm_num

/-- The discriminant of `X ^ 2 + X + 1` is `-3`, and over the field with two elements it has an odd
number of irreducible factors. -/
example : Odd (Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ X ^ 2 + X + 1}) := by
  have h : (X ^ 2 + X + C 1 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  obtain ⟨h1, -, h2⟩ := card_irreducible_dvd_modEq_natDegree_iff h (f := X ^ 2 + X + 1) (by simp)
  rw [discr_sq_add_X] at h1 h2
  have h3 := h2 (h1.2 (by decide))
  rw [hd] at h3
  rw [← Nat.not_even_iff_odd, Nat.even_iff]
  exact fun h4 => absurd (h3.1 h4) (by decide)

/-- The discriminant of `X ^ 2 + X` is `1`, and it has an even number of irreducible factors. -/
example : Even (Nat.card {g : (ZMod 2)[X] // g.Monic ∧ Irreducible g ∧ g ∣ X ^ 2 + X}) := by
  have h : (X ^ 2 + X + C 0 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
  obtain ⟨h1, -, h2⟩ := card_irreducible_dvd_modEq_natDegree_iff h (f := X ^ 2 + X) (by simp)
  rw [discr_sq_add_X] at h1 h2
  have h3 := (h2 (h1.2 (by decide))).2 (by decide)
  rw [hd] at h3
  exact Nat.even_iff.2 h3

/-- For the discriminant of a lift, the residue `1` modulo eight does not depend on the lift. -/
example {F G : ℤ[X]} (hF : F.Monic) (hG : G.Monic)
    (h : F.map (Int.castRingHom (ZMod 2)) = G.map (Int.castRingHom (ZMod 2))) (ho : Odd F.discr) :
    F.discr ≡ 1 [ZMOD 8] ↔ G.discr ≡ 1 [ZMOD 8] := by
  obtain ⟨h1, -, h2⟩ := card_irreducible_dvd_modEq_natDegree_iff hF h
  obtain ⟨-, -, h3⟩ := card_irreducible_dvd_modEq_natDegree_iff hG rfl
  exact (h2 (h1.2 ho)).symm.trans (h3 (h1.2 ho))
