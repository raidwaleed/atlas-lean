/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Order.QuadraticCone
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

open MathlibExt

private lemma nonneg_closed (a : ℚ) (ha : 0 ≤ a) (b : ℚ) (hb : 0 ≤ b) :
    0 ≤ a + b ∧ 0 ≤ a * b := ⟨add_nonneg ha hb, mul_nonneg ha hb⟩

-- Adjoining 1 changes nothing, while adjoining −1 destroys properness.
example :
    let P := {x : ℚ | 0 ≤ x}
    let S := fun d : ℚ ↦ {x | ∃ s ∈ P, ∃ t ∈ P, x = s + d * t}
    S 1 = P ∧ -1 ∉ P ∧ -1 ∈ S (-1) := by
  intro P S
  have h (d : ℚ) := preordering_adjoin_element P d ⟨sq_nonneg, nonneg_closed⟩
  exact ⟨(h 1).2.1 (by norm_num [P]), by norm_num [P], (h (-1)).2.2 rfl⟩

-- Over the extension by a square root of −1 every rational is represented.
example (u : AlgebraicClosure ℚ) (hu : u ^ 2 = -1) (r : ℚ) :
    ∃ (n : ℕ) (p : Fin n → ℚ) (z : Fin n → AlgebraicClosure ℚ),
      (∀ i, 0 ≤ p i ∧ z i ∈ IntermediateField.adjoin ℚ {u}) ∧
      algebraMap ℚ _ r = ∑ i, algebraMap ℚ _ (p i) * z i ^ 2 := by
  have h := quadratic_weighted_squares {x : ℚ | 0 ≤ x} (-1) u sq_nonneg
    nonneg_closed (fun hs ↦ (not_le.mpr neg_one_lt_zero) hs.nonneg) (by simpa using hu)
  apply (h.2.2 r).mpr
  rcases le_total 0 r with hr | hr
  · exact ⟨r, hr, 0, by simp, by simp⟩
  · exact ⟨0, by simp, -r, show (0 : ℚ) ≤ -r from neg_nonneg.mpr hr, by simp⟩

-- A zero radicand needs neither a strict inequality nor a quadratic extension.
example :
    let E := IntermediateField.adjoin ℚ {(0 : AlgebraicClosure ℚ)}
    ∃ _ : LinearOrder E, IsStrictOrderedRing E ∧
      ∀ a b : ℚ, algebraMap ℚ E a ≤ algebraMap ℚ E b ↔ a ≤ b :=
  (field_order_adjoin_sqrt_iff (0 : ℚ) (0 : AlgebraicClosure ℚ) (by simp)).mpr le_rfl

example : ∃ u : AlgebraicClosure ℚ, u ^ 2 = 2 ∧
    let E := IntermediateField.adjoin ℚ {u}
    ∃ _ : LinearOrder E, IsStrictOrderedRing E ∧
      ∀ a b : ℚ, algebraMap ℚ E a ≤ algebraMap ℚ E b ↔ a ≤ b := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure ℚ) (n := 2) (by decide)
  exact ⟨u, hu, (field_order_adjoin_sqrt_iff (2 : ℚ) u (by simpa using hu)).mpr (by norm_num)⟩

example (u : AlgebraicClosure ℚ) (hu : u ^ 2 = -1) :
    let E := IntermediateField.adjoin ℚ {u}
    ¬ ∃ _ : LinearOrder E, IsStrictOrderedRing E ∧
      ∀ a b : ℚ, algebraMap ℚ E a ≤ algebraMap ℚ E b ↔ a ≤ b := by
  intro E h
  exact (not_le.mpr neg_one_lt_zero)
    ((field_order_adjoin_sqrt_iff (-1 : ℚ) u (by simpa using hu)).mp h)
