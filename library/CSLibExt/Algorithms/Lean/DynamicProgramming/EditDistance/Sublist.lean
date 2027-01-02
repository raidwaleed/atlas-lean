/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Bounds

/-!
# Sublists and unit-cost edit distance

A sublist marks positions in the source. Keeping the marked positions that survive an edit
script gives a common sublist, even when equal letters occur at different positions.
-/

public section

namespace Cslib.Algorithms.Lean

variable {α : Type*} [BEq α] [LawfulBEq α]

/-- **Distance to a sublist.** Deleting the extra entries is optimal for transforming a list
into one of its sublists. -/
theorem editDistance_add_length_of_sublist {u x : List α} (h : u.Sublist x) :
    (editDistance x u).ret.distance + u.length = x.length := by
  refine Nat.le_antisymm ?_ ?_
  · induction h with
    | slnil => simp [editDistance_self]
    | @cons u x a _ ih =>
      have hd := editDistance_append_le [a] x [] u
      simp only [List.singleton_append, List.nil_append, editDistance_nil_right,
        List.length_cons, List.length_nil] at hd ⊢
      omega
    | @cons_cons u x a _ ih =>
      have hd := editDistance_append_le [a] x [a] u
      simp only [List.singleton_append, editDistance_self, List.length_cons] at hd ⊢
      omega
  · rw [editDistance_comm, Nat.add_comm]
    exact length_le_length_add_editDistance _ _

private theorem retain {s : EditScript α} {u x y : List α} (hs : s.apply? x = some y)
    (hu : u.Sublist x) :
    ∃ v : List α, v.Sublist u ∧ v.Sublist y ∧ u.length ≤ v.length + s.cost ∧
      u.length + y.length ≤ v.length + s.cost + x.length := by
  induction s generalizing u x y with
  | nil =>
    cases x <;> simp only [EditScript.apply?, Option.some.injEq, reduceCtorEq] at hs
    subst y
    exact ⟨u, .refl _, hu, by simp, by simp⟩
  | cons step s ih =>
    -- A deletion or substitution can discard at most one marked position.
    have drop {a : α} {x u : List α} (h : u.Sublist (a :: x)) :
        ∃ w : List α, w.Sublist x ∧ w.Sublist u ∧ u.length ≤ w.length + 1 := by
      cases h with
      | cons _ hw => exact ⟨_, hw, .refl _, by omega⟩
      | cons_cons _ hw => exact ⟨_, hw, .cons _ (.refl _), by simp⟩
    cases step with
    | insert a =>
      rw [EditScript.apply?] at hs
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
      obtain ⟨v, hv, h, h₁, h₂⟩ := ih hz hu
      refine ⟨v, hv, h.cons a, ?_, ?_⟩ <;>
        simp only [EditScript.cost, EditStep.cost, List.length_cons] <;> omega
    | keep a =>
      cases x with
      | nil => simp [EditScript.apply?] at hs
      | cons b x =>
        rw [EditScript.apply?] at hs
        split at hs <;> try contradiction
        have hab : a = b := eq_of_beq (by assumption)
        subst b
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
        cases hu with
        | cons _ hu =>
          obtain ⟨v, hv, h, h₁, h₂⟩ := ih hz hu
          refine ⟨v, hv, h.cons a, ?_, ?_⟩ <;>
            simp only [EditScript.cost, EditStep.cost, List.length_cons] <;> omega
        | cons_cons _ hu =>
          obtain ⟨v, hv, h, h₁, h₂⟩ := ih hz hu
          refine ⟨a :: v, hv.cons_cons a, h.cons_cons a, ?_, ?_⟩ <;>
            simp only [EditScript.cost, EditStep.cost, List.length_cons] <;> omega
    | delete a =>
      cases x with
      | nil => simp [EditScript.apply?] at hs
      | cons b x =>
        rw [EditScript.apply?] at hs
        split at hs <;> try contradiction
        obtain ⟨w, hw, hwu, hwlen⟩ := drop hu
        obtain ⟨v, hv, h, h₁, h₂⟩ := ih hs hw
        refine ⟨v, hv.trans hwu, h, ?_, ?_⟩ <;>
          simp only [EditScript.cost, EditStep.cost, List.length_cons] <;> omega
    | substitute a b =>
      cases x with
      | nil => simp [EditScript.apply?] at hs
      | cons c x =>
        rw [EditScript.apply?] at hs
        split at hs <;> try contradiction
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hs
        obtain ⟨w, hw, hwu, hwlen⟩ := drop hu
        obtain ⟨v, hv, h, h₁, h₂⟩ := ih hz hw
        refine ⟨v, hv.trans hwu, h.cons b, ?_, ?_⟩ <;>
          simp only [EditScript.cost, EditStep.cost, List.length_cons] <;> omega

/-- **Retaining a sublist across edits.** Given a sublist `u` of `x`, one can delete at most
`d` entries from `u` to obtain a sublist of `y`, where `d` is the unit edit distance from `x`
to `y`. When `y` is longer, the loss bound improves by the difference in lengths. -/
theorem exists_sublist_of_editDistance {u x : List α} (hu : u.Sublist x) (y : List α) :
    ∃ v : List α, v.Sublist u ∧ v.Sublist y ∧
      u.length ≤ v.length + (editDistance x y).ret.distance ∧
      u.length + y.length ≤ v.length + (editDistance x y).ret.distance + x.length := by
  simpa only [editDistance_script_cost] using retain (editDistance_script_applies x y) hu

end Cslib.Algorithms.Lean
