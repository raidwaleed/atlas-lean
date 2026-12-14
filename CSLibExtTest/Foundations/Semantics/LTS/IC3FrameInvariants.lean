/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LTS.IC3FrameInvariants

/-!
# Tests for `CSLibExt.Foundations.Semantics.LTS.IC3FrameInvariants`

1. Positive nonzero test (`test_ic3_preservation_and_convergence`):
   On a 3-state LTS (`0 ↔ 1`, `2 → 2`, `initial = {0}`, `safe = {0, 1}`), applies
   `ic3_frameInvariants_preservation_convergence` to the frame sequence
   $F_0 = \{0\}, F_1 = F_2 = \{0, 1\}$ ($k = 2$) to derive:
   - inductive safety `lts.InductiveFrom initial (F 1)` and `lts.reachableFrom initial ⊆ safe`,
   - preservation of `ic3FramesInv` under `ic3NewFrame` (extending to $k + 1 = 3$).
2. Genuine negative boundary test (`test_boundary_without_convergence_unsafe_in_two_steps`):
   On a 3-state chain LTS (`0 → 1 → 2`, `initial = {0}`, `safe = {0, 1}`), length-0 and length-1
   safety checks both pass and `ic3FramesInv` holds for $k = 1$ with $F_0 = \{0\}, F_1 = \{0, 1\}$,
   but dropping adjacent-frame convergence ($F_0 \ne F_1$) allows unsafe state `2` to be reached
   in 2 steps (`¬ lts.reachableFrom initial ⊆ safe`).
-/

namespace CSLibExtTest.Foundations.Semantics.LTS.IC3FrameInvariants

open Cslib.LTS

/-- 3-state safe LTS: `0 ↔ 1` (safe cycle) and isolated unsafe state `2 → 2`. -/
private def safeCycleLTS : Cslib.LTS (Fin 3) Unit where
  Tr s _ t := (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) ∨ (s = 2 ∧ t = 2)

private def safeFrames : ℕ → Set (Fin 3)
  | 0 => {0}
  | _ => {0, 1}

/-- Positive nonzero test: `ic3_frameInvariants_preservation_convergence` yields inductive safety
and `ic3NewFrame` preservation on `safeCycleLTS`. -/
theorem test_ic3_preservation_and_convergence :
    safeCycleLTS.InductiveFrom {0} (safeFrames 1) ∧
      safeCycleLTS.reachableFrom {0} ⊆ {0, 1} ∧
      safeCycleLTS.ic3FramesInv {0} {0, 1} 3 (fun j => if j = 3 then {0, 1} else safeFrames j) := by
  have hthm := safeCycleLTS.ic3_frameInvariants_preservation_convergence {0} {0, 1} 2 safeFrames
  rcases hthm with ⟨s, hs, hns⟩ | ⟨s, a, t, hs, htr, hnt⟩ | ⟨_, _, hpres⟩
  · exfalso; simp only [Set.mem_singleton_iff] at hs; subst hs; exact hns (by simp)
  · exfalso
    simp only [Set.mem_singleton_iff] at hs; subst hs
    rcases htr with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hnt (by simp)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · have hinv : safeCycleLTS.ic3FramesInv {0} {0, 1} 2 safeFrames := by
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro i hi s hs
        match i with
        | 0 => simp only [safeFrames, Set.mem_singleton_iff] at hs; subst hs; simp [safeFrames]
        | 1 => exact hs
        | _ + 2 => omega
      · intro i hi s hs
        match i with
        | 0 => simp only [safeFrames, Set.mem_singleton_iff] at hs; subst hs; simp
        | 1 => exact hs
        | _ + 2 => omega
      · intro i hi s a t hs htr
        have hs01 : s = 0 ∨ s = 1 := by
          match i with
          | 0 => left; simpa [safeFrames] using hs
          | 1 => simpa [safeFrames] using hs
          | _ + 2 => omega
        rcases hs01 with rfl | rfl
        · rcases htr with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · simp [safeFrames]
          · exact absurd h (by decide)
          · exact absurd h (by decide)
        · rcases htr with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · exact absurd h (by decide)
          · simp [safeFrames]
          · exact absurd h (by decide)
    obtain ⟨_, _, hnew, hconv⟩ := hpres hinv
    have hc := hconv 1 (by omega) rfl
    have hnew_rule : safeCycleLTS.ic3NewFrame {0, 1} 2 safeFrames
        (fun j => if j = 3 then {0, 1} else safeFrames j) := by
      refine ⟨Set.Subset.rfl, ?_, by simp, fun j hj => by simp [show j ≠ 3 by omega]⟩
      intro s a t hs htr
      have hs01 : s = 0 ∨ s = 1 := by simpa [safeFrames] using hs
      rcases hs01 with rfl | rfl
      · rcases htr with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · simp
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      · rcases htr with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact absurd h (by decide)
        · simp
        · exact absurd h (by decide)
    exact ⟨hc.1, hc.2.2, hnew _ hnew_rule⟩

/-- 3-state chain LTS `0 → 1 → 2` with `initial = {0}` and `safe = {0, 1}`: length-0 and length-1
checks pass and `ic3FramesInv` holds for `k = 1`, but without frame convergence (`F 0 ≠ F 1`),
unsafe state `2` is reachable in 2 steps. -/
private def unsafeChainLTS : Cslib.LTS (Fin 3) Unit where
  Tr s _ t := (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 2)

theorem test_boundary_without_convergence_unsafe_in_two_steps :
    unsafeChainLTS.ic3FramesInv {0} {0, 1} 1 safeFrames ∧
      ¬ (unsafeChainLTS.reachableFrom {0} ⊆ {0, 1}) := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · intro i hi s hs
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [safeFrames, Set.mem_singleton_iff] at hs; subst hs; simp [safeFrames]
    · intro i hi s hs
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [safeFrames, Set.mem_singleton_iff] at hs; subst hs; simp
    · intro i hi s a t hs htr
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [safeFrames, Set.mem_singleton_iff] at hs; subst hs
      rcases htr with ⟨_, rfl⟩ | ⟨h, _⟩
      · simp [safeFrames]
      · exact absurd h (by decide)
  · intro hsub
    have h01 : unsafeChainLTS.Tr 0 () 1 := Or.inl ⟨rfl, rfl⟩
    have h12 : unsafeChainLTS.Tr 1 () 2 := Or.inr ⟨rfl, rfl⟩
    have hreach2 : (2 : Fin 3) ∈ unsafeChainLTS.reachableFrom {0} :=
      ⟨0, Set.mem_singleton 0,
        CanReach.trans ⟨[()], MTr.single unsafeChainLTS h01⟩
          ⟨[()], MTr.single unsafeChainLTS h12⟩⟩
    have h2safe : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hsub hreach2
    simp at h2safe

end CSLibExtTest.Foundations.Semantics.LTS.IC3FrameInvariants
