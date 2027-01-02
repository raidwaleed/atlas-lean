/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathlibExt.Combinatorics.Cuts.AugmentedNetwork

open MathlibExt

-- Even at weight zero, the two parallel arcs from false to true rule out isolation.
example :
    let cap := fun A : Finset Bool =>
      (∑ v : Bool, if true ≠ v ∧ v ∉ A then (1 : ℝ) else 0) +
        ∑ v : Bool, if false ≠ v ∧ v ∈ A then (1 : ℝ) else 0
    ∃ A, (∀ B, cap A ≤ cap B) ∧ false ∈ A ∧ true ∉ A := by
  intro cap
  have h := original_arc_min_cut_iff (fun _ : Bool => false) (fun _ => true) (fun _ => 0)
    (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (by simp) (by simp)
  obtain ⟨A, hmin, hs, ht⟩ := h.mpr (by decide)
  refine ⟨A, ?_, hs false (by decide), ht true (by decide)⟩
  simpa [cap] using hmin

-- With one vertex and no arcs, every cut crosses one of the two new arcs.
example :
    let cap := fun A : Finset Unit =>
      (∑ v : Unit, if v ∉ A then (1 : ℝ) else 0) + ∑ v : Unit, if v ∈ A then (1 : ℝ) else 0
    ¬ ∃ A, (∀ B, cap A ≤ cap B) ∧ (∀ v : Unit, v ∈ A) ∧ (∀ v : Unit, v ∉ A) := by
  intro cap
  have h := original_arc_min_cut_iff (V := Unit) (E := Empty) Empty.elim Empty.elim
    (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (by simp) (by simp)
  have hnot := mt h.mp (not_not.mpr ⟨(), by simp⟩)
  simpa [cap] using hnot
