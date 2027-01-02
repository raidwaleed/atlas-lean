/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.LineAction
import Mathlib.Topology.Order.IntermediateValue

/-!
# Endpoint characters in real-line coordinates

On each tail the action of a word is translation by an integer. Negating the translation
on the right makes the two characters correspond to the same slope convention at opposite
ends. An element on which they agree has a fixed point, by the intermediate value theorem.
-/

@[expose] public noncomputable section

namespace ThompsonSpreadOne

open CannonFloydParry

/-- The left translation and the negative of the right translation, in that order. -/
def endpoints : ThompsonGroupF →* Multiplicative ℤ × Multiplicative ℤ :=
  liftPair (Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1) (.all ..) (.all ..)

/-- The two endpoint characters agree on this subgroup. -/
def diagonal : Subgroup ThompsonGroupF :=
  ((MonoidHom.fst _ _).comp endpoints).eqLocus ((MonoidHom.snd _ _).comp endpoints)

private abbrev left (g : ThompsonGroupF) : ℝ := ((endpoints g).1.toAdd : ℤ)
private abbrev right (g : ThompsonGroupF) : ℝ := ((endpoints g).2.toAdd : ℤ)

private def withTails : Subgroup ThompsonGroupF where
  carrier := {g | ∃ a b : ℝ, (∀ t ≤ a, lineAction g t = t + left g) ∧
    (∀ t ≥ b, lineAction g t = t - right g)}
  one_mem' := ⟨0, 0, by simp [left], by simp [right]⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    refine ⟨min c (a - left g), max d (b + right g), ?_, ?_⟩
    · intro t ht
      obtain ⟨h₁, h₂⟩ := le_min_iff.mp ht
      rw [map_mul, Homeomorph.mul_apply, hc t h₁, ha _ (by linarith)]
      simp [left, add_comm, add_left_comm]
    · intro t ht
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp ht
      rw [map_mul, Homeomorph.mul_apply, hd t h₁, hb _ (by linarith)]
      simp [right, sub_sub, add_comm]
  inv_mem' := by
    rintro f ⟨a, b, ha, hb⟩
    refine ⟨a + left f, b - right f, ?_, ?_⟩
    · intro t ht
      rw [map_inv, Homeomorph.inv_apply, Homeomorph.symm_apply_eq]
      rw [show left f⁻¹ = -left f by simp [left], ← sub_eq_add_neg]
      rw [ha (t - left f) (by linarith)]; ring
    · intro t ht
      rw [map_inv, Homeomorph.inv_apply, Homeomorph.symm_apply_eq]
      rw [show right f⁻¹ = -right f by simp [right], sub_neg_eq_add]
      rw [hb (t + right f) (by linarith)]; ring

/-- The behavior of every element of the presentation sufficiently far in either direction. -/
theorem tail_translations (g : ThompsonGroupF) :
    ∃ a b : ℝ, (∀ t ≤ a, lineAction g t = t + ((endpoints g).1.toAdd : ℤ)) ∧
      (∀ t ≥ b, lineAction g t = t - ((endpoints g).2.toAdd : ℤ)) := by
  apply PresentedGroup.generated_by _ withTails _ g
  intro i
  change ∃ a b : ℝ, (∀ t ≤ a, lineAction (PresentedGroup.of i) t = t + left _) ∧
    (∀ t ≥ b, lineAction (PresentedGroup.of i) t = t - right _)
  simp only [lineAction_of, left, right, endpoints, liftPair_of]
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    refine ⟨0, 0, ?_, ?_⟩ <;> intro t _ <;> change t - 1 = _ <;> norm_num [sub_eq_add_neg]
  · simp only [hi, ↓reduceIte]
    refine ⟨0, 3, ?_, ?_⟩
    · intro t ht
      simp [bend, ht]
    · intro t ht
      simp [bend, show ¬t ≤ 0 by linarith, show ¬t ≤ 2 by linarith]

/-- Opposite translations at the two ends force a fixed point, even if the translation is zero. -/
theorem exists_fixed (g : diagonal) : ∃ t : ℝ, lineAction g.val t = t := by
  obtain ⟨a, b, ha, hb⟩ := tail_translations g.val
  have he : (endpoints g.val).1 = (endpoints g.val).2 := g.property
  rw [← he] at hb
  have h₁ := ha a le_rfl
  have h₂ := hb b le_rfl
  rcases le_total (0 : ℝ) ((endpoints g.val).1.toAdd : ℤ) with h | h
  · exact intermediate_value_univ₂ (lineAction g.val).continuous continuous_id
      (a := b) (b := a) (by change lineAction g.val b ≤ b; linarith)
      (by change a ≤ lineAction g.val a; linarith)
  · exact intermediate_value_univ₂ (lineAction g.val).continuous continuous_id
      (a := a) (b := b) (by change lineAction g.val a ≤ a; linarith)
      (by change b ≤ lineAction g.val b; linarith)

end ThompsonSpreadOne
