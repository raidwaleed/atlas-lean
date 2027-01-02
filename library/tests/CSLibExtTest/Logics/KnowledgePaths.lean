/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.KnowledgePaths

/-! # Path lengths, terminal worlds, and the empty group -/

open KnowledgePaths Cslib.Epistemic Relation Set

-- The only edge is false → true. No path has length two, even from false.
private def edge (w v : Bool) : Prop := w = false ∧ v = true

example : false ∉ box edge ∅ ∧ false ∈ (box edge)^[2] ∅ := by
  refine ⟨fun h => h true ⟨rfl, rfl⟩, ?_⟩
  rw [(both_path_conventions edge ∅).2.2.2.1 2]
  intro z hz
  obtain ⟨y, hy, hyz⟩ := hz.succ'
  obtain ⟨_, h, _⟩ := hyz.succ'
  exact Bool.noConfusion (hy.2.symm.trans h.1)

-- Repeating one world is a path of every length when it has a loop.
example (n : ℕ) : () ∉ (box (fun _ _ : Unit => True))^[n] ∅ := by
  rw [(both_path_conventions _ _).2.2.2.1]
  have hp : RelatesInSteps (fun _ _ : Unit => True) () () n := by
    induction n with
    | zero => exact .refl _
    | succ n ih => exact .tail _ _ _ n ih trivial
  exact fun h => h () hp

example {W Atom Agent : Type*} (M : Model W Atom Agent) (P : Set W) :
    box (TransGen (groupRel M ∅)) P = univ ∧ box (ReflTransGen (groupRel M ∅)) P = P := by
  obtain ⟨_, _, _, _, _, he, _⟩ := common_knowledge_greatest_fixed_point M ∅ P
  exact he rfl

-- The existing satisfaction clause tests the initial world as well.
example {W Atom Agent : Type*} (M : Model W Atom Agent) (G : Set Agent) (φ : Formula Atom Agent) :
    {w | Sat M (.common G φ) w} =
      {w | Sat M φ w} ∩ box (TransGen (groupRel M G)) {w | Sat M φ w} := by
  obtain ⟨_, _, _, hc, _⟩ := common_knowledge_greatest_fixed_point M G {w | Sat M φ w}
  exact hc
