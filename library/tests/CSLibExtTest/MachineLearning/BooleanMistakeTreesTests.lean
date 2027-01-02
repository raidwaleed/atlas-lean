/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.BooleanMistakeTrees
import Mathlib.Tactic

/-!
# Tests for mistake trees with Boolean labels

* The two constants on one point shatter the tree of depth one, checked on its two root-to-leaf
  paths. They also realize the mistake tree of depth one whose branches carry the opposite labels.
* One hypothesis has no tree of depth one, and the empty class not even a single leaf. All functions
  on two points have a tree of depth two.
* The Littlestone dimension of a nonempty class is the greatest depth of a shattered tree when it is
  finite, and it is infinite when these depths are unbounded.
-/

namespace CSLibExtTest.MachineLearning.BooleanMistakeTrees

open Cslib.MachineLearning.PACLearning Cslib.MachineLearning.Littlestone

variable {X : Type*}

-- On one point, the two constants shatter the tree of depth one: its paths are `0` and `1`.
example : IsLittlestoneTree ({fun _ => true, fun _ => false} : ConceptClass Unit Bool) (1 : ℕ)
    fun _ => () := by
  rw [isLittlestoneTree_natCast_iff]
  intro y hy
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hy
  exact ⟨fun _ => b, by cases b <;> simp, fun i => by simp⟩

-- They also realize the mistake tree whose branch in the direction `b` carries the label `!b`.
example : IsMistakeTree ({fun _ => true, fun _ => false} : ConceptClass Unit Bool) 1
    (fun _ => ()) fun _ b => !b := by
  refine ⟨fun _ => by simp, fun y hy => ?_⟩
  match y, hy with
  | [], _ => exact ⟨fun _ => true, by simp, fun i => i.elim0⟩
  | [b], _ => exact ⟨fun _ => !b, by cases b <;> simp, fun i => by simp⟩

-- One hypothesis gives the root only one label.
example (f : X → Bool) : ¬HasLittlestoneTree ({f} : ConceptClass X Bool) (1 : ℕ) := by
  rw [← hasMistakeTree_bool_iff, hasMistakeTree_succ_iff]
  rintro ⟨r, y₀, y₁, hne, h₀, h₁⟩
  obtain ⟨g, rfl, hg⟩ := hasMistakeTree_zero_iff.1 h₀
  obtain ⟨g', rfl, hg'⟩ := hasMistakeTree_zero_iff.1 h₁
  exact hne (hg.symm.trans hg')

-- The empty class has no tree, not even a single leaf, and its dimension is `0`.
example : ¬HasLittlestoneTree (∅ : ConceptClass X Bool) (0 : ℕ) := by
  rw [← hasMistakeTree_bool_iff, hasMistakeTree_zero_iff]
  exact Set.not_nonempty_empty

example : littlestoneDimension (∅ : ConceptClass X Bool) = 0 := by
  rw [← multiclassLittlestoneDimension_bool, multiclassLittlestoneDimension_empty]

-- All functions on two points shatter the tree that asks the first point and then the second one.
example : HasLittlestoneTree (Set.univ : ConceptClass Bool Bool) (2 : ℕ) := by
  have h (b c : Bool) : HasMistakeTree {h ∈ {h ∈ (Set.univ : ConceptClass Bool Bool) |
      h false = b} | h true = c} 0 :=
    hasMistakeTree_zero_iff.2 ⟨fun x => bif x then c else b, ⟨Set.mem_univ _, rfl⟩, rfl⟩
  have h' (b : Bool) : HasMistakeTree {h ∈ (Set.univ : ConceptClass Bool Bool) | h false = b} 1 :=
    hasMistakeTree_succ_iff.2 ⟨true, false, true, Bool.false_ne_true, h b false, h b true⟩
  exact hasMistakeTree_bool_iff.1
    (hasMistakeTree_succ_iff.2 ⟨false, false, true, Bool.false_ne_true, h' false, h' true⟩)

-- If the dimension is finite, it is the greatest depth of a shattered tree.
example {H : ConceptClass X Bool} (hH : H.Nonempty) (d : ℕ) :
    littlestoneDimension H = d ↔ IsGreatest {n : ℕ | HasLittlestoneTree H n} d := by
  simp only [IsGreatest, upperBounds, Set.mem_ofPred_eq, ← natCast_le_littlestoneDimension_iff hH]
  constructor
  · intro h
    simp [h]
  · rintro ⟨hle, hub⟩
    refine le_antisymm (ENat.forall_natCast_le_iff_le.1 fun n hn => ?_) hle
    exact_mod_cast hub hn

-- The dimension is infinite if and only if the depths of the shattered trees are unbounded.
example {H : ConceptClass X Bool} (hH : H.Nonempty) :
    littlestoneDimension H = ⊤ ↔ ¬BddAbove {n : ℕ | HasLittlestoneTree H n} := by
  simp only [not_bddAbove_iff, Set.mem_ofPred_eq, ← natCast_le_littlestoneDimension_iff hH]
  refine ⟨fun h n => ⟨n + 1, by simp [h], by omega⟩, fun h =>
    ENat.eq_top_iff_forall_ge.2 fun n => ?_⟩
  obtain ⟨m, hm, hnm⟩ := h n
  exact le_trans (by exact_mod_cast hnm.le) hm

end CSLibExtTest.MachineLearning.BooleanMistakeTrees
