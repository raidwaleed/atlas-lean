/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.RigidDistanceEnergy

/-! # Degenerate sets, reversed segments, and the identity translation -/

namespace RigidDistanceEnergy

example (a : ℂ) : (energySet {a}).ncard = 0 := by
  rw [(ordered_energy_fibers_all {a}).2.2.2.2.2]
  simp

example {a b : ℂ} (hab : a ≠ b) : ∃! g : Motion, carries ((a, b), (b, a)) g := by
  have hn : 2 ≤ ({a, b} : Finset ℂ).card := by simp [hab]
  apply (ordered_energy_fibers {a, b} hn).1
  exact ⟨by simp, by simp, by simp, by simp, dist_pos.mpr hab, dist_comm _ _⟩

private noncomputable def identityMotion : Motion := (⟨1, norm_one⟩, 0)

example (P : Finset ℂ) (hn : 2 ≤ P.card) :
    identityMotion ∈ rich P 2 \ rotates P 2 ∧
    {q ∈ energySet P | carries q identityMotion}.ncard = P.card * (P.card - 1) := by
  have h : count P identityMotion = P.card := by
    have he : act identityMotion = id := by funext x; simp [act, identityMotion]
    simp [count, he]
  have hr : identityMotion ∈ rich P 2 := hn.trans h.ge
  refine ⟨⟨hr, fun hg => hg.2 rfl⟩, ?_⟩
  rw [(ordered_energy_fibers P hn).2.2.1 identityMotion hr, h]

example (P : Finset ℂ) (hn : 2 ≤ P.card) :
    (∑ᶠ g : ↥(rich P 2 \ rotates P 2), count P g.val * (count P g.val - 1)) ≤
      P.card ^ 2 * (P.card - 1) :=
  (rich_rotations_distance_bound.1 P hn).1

example (P : Finset ℂ) (hn : P.card = 2) (C : ℝ) (hC : 0 < C)
    (hr : ((rotates P 2).ncard : ℝ) ≤ C * (2 : ℝ) ^ 3 / (2 : ℝ) ^ 2) :
    ((energySet P).ncard : ℝ) ≤ (2 : ℝ) ^ 3 * (1 + 2 * C * Real.log 2) := by
  have h := (rich_rotations_distance_bound.1 P hn.ge).2 C hC
  simp only [hn, Finset.Icc_self, Finset.mem_singleton, Nat.cast_ofNat, forall_eq] at h
  exact (h hr).1

end RigidDistanceEnergy
