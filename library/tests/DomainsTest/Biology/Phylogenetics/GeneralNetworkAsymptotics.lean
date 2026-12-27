/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics

/-! # Boundary cases for the general network count -/

open Domains.Biology.Phylogenetics.GeneralNetworkAsymptotics
open WantedExt.Biology.GeneralPhylogeneticNetworkCountWanted

-- A pair of parallel arcs feeds the reticulation, which has one leaf child.
private def parallel : NetworkMatrix 3 := fun u v =>
  if u = 0 ∧ v = 1 then 2 else if u = 1 ∧ v = 2 then 1 else 0

private theorem valid_parallel : Valid 1 parallel := by
  refine ⟨?_, ⟨0, by decide, by decide⟩, by decide, ?_⟩
  · have step : ∀ u v, parallel u v ≠ 0 → u < v := by decide
    have inc {u v} (e : Relation.TransGen (fun a b => parallel a b ≠ 0) u v) : u < v := by
      induction e with
      | single h => exact step _ _ h
      | tail _ h ih => exact ih.trans (step _ _ h)
    exact fun v h => (lt_irrefl v) (inc h)
  · rw [Nat.card_eq_fintype_card]
    decide

example : Realizes 1 3 1 parallel (fun _ => 2) := by
  apply realizes_iff.mpr
  refine ⟨valid_parallel, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  simp only [Set.mem_range]
  decide

example : Exceptional parallel ∧ ¬ TreeChild parallel := by
  have h : Exceptional parallel := Or.inr ⟨0, 1, rfl⟩
  exact ⟨h, (exceptional_iff valid_parallel).mp h⟩

example : totalCodes 2 2 = 720 := by
  have h := codes_factorial (I := Fin 2) (n := 5) (ℓ := 2) (by decide) (by decide)
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) h

example (k m : ℕ) : vertexCount k (2 * m) (fun _ => True) = 0 :=
  vertex_even _ _ (even_two_mul _) _

-- The same leading constant applies to the unrestricted and tree-child leaf counts.
example : Asymptotics.IsEquivalent Filter.atTop
    (fun ℓ : ℕ => (leafCount 3 ℓ (fun _ => True) : ℝ))
    (fun ℓ : ℕ => (leafCount 3 ℓ TreeChild : ℝ)) := by
  obtain ⟨d, -, -, -, h⟩ := generalNetworkCount_isEquivalent
  obtain ⟨-, -, ha, -, ht, -, -⟩ := h 3 (by decide)
  exact ha.trans ht.symm
