/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.BinarySegment

/-! Check two-field validity, the fresh binding at a cut, and an allocated endpoint. -/

open BinarySegment Cslib.SeparationLogic.InductiveEntailment

variable {L : Type*}

example {bot x y : L} {mark : Bool → L} {h : Heap L} {w : List Bool}
    (he : enc bot mark h x y w) : Heap.Valid 2 bot h := by
  obtain ⟨_, a, _, _, hn, _, hd, hf⟩ := he
  refine ⟨?_, ?_, ?_⟩
  · refine ((Set.toFinite (Set.univ : Set (Fin w.length))).image (fun i => a i.val)).subset ?_
    intro l hl
    obtain ⟨i, hi, rfl⟩ := (hd l).mp hl
    exact ⟨⟨i, hi⟩, Set.mem_univ _, rfl⟩
  · by_contra hbot
    obtain ⟨i, hi, e⟩ := (hd bot).mp hbot
    exact hn i hi.le e
  · intro l record hr
    obtain ⟨i, hi, rfl⟩ := (hd l).mp (hr.trans_ne (Option.some_ne_none _))
    rw [← Option.some.inj ((hf i hi).symm.trans hr)]
    rfl

example (s : Store L) (bot : L) (x y z : Variable) (bit : Bool → Variable)
    (hx : x ≠ z) (hy : y ≠ z) (hb : ∀ b, bit b ≠ z) (h : Heap L)
    (u v : List Bool) (hu : u ≠ []) (hv : v ≠ []) :
    let val := fun (t : Store L) i => (t i).getD bot
    enc bot (val s ∘ bit) h (val s x) (val s y) (u ++ v) ↔
      ∃ c g k, c ≠ bot ∧ Heap.Disjoint g k ∧ h = Heap.union g k ∧
        let t := Function.update s z (some c)
        enc bot (val t ∘ bit) g (val t x) (val t z) u ∧
        enc bot (val t ∘ bit) k (val t z) (val t y) v := by
  intro val
  have same (c : L) : val (Function.update s z (some c)) ∘ bit = val s ∘ bit := by
    funext b
    simp [val, Function.update_of_ne (hb b)]
  simp only [same, val, Function.update_of_ne hx, Function.update_of_ne hy, Function.update_self,
    Option.getD_some]
  exact interior_cut _ _ _ _ _ _ _ hu hv

-- The two letter values coincide, and the last link points back to the first cell.
example : enc (0 : ℕ) (fun _ => 1)
    (fun l => if l = 1 then some [1, 2] else if l = 2 then some [1, 1] else none)
    1 1 [false, true] := by
  refine ⟨by simp, fun i => if i = 1 then 2 else 1, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i _
    dsimp only
    split <;> decide
  · intro i hi j hj e
    simp only [Set.mem_Iio, List.length_cons, List.length_nil] at hi hj
    dsimp only at e
    split_ifs at e <;> omega
  · intro l
    by_cases h₁ : l = 1
    · exact iff_of_true (by simp [h₁]) ⟨0, by decide, h₁.symm⟩
    by_cases h₂ : l = 2
    · exact iff_of_true (by simp [h₂]) ⟨1, by decide, h₂.symm⟩
    simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂, ite_eq_iff]
  · intro i hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by simp at hi; omega
    all_goals rfl
