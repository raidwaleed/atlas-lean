/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SubstitutionPaths

/-! # Tests for substitutions in arbitrary order and paths of length zero -/

open SubstitutionPaths

-- Change the last position first. Dropping the next word leaves two differences.
example :
    let x : Fin 3 → Bool := fun _ => false
    let y : Fin 3 → Bool := fun _ => true
    let u := walk x y [2, 0, 1]
    Finset.univ.filter (fun i => u 1 i ≠ u 3 i) = ({0, 1} : Finset (Fin 3)) ∧
      hammingDist (u 1) (u 3) ≠ 1 := by
  intro x y u
  have h := walk_distance x y [2, 0, 1] (by decide) (by decide)
  obtain ⟨hs, _, hone⟩ := h.2.2.2.2.1 1 3 (by decide) (by decide)
  exact ⟨hs.trans (by decide), fun he => (by decide : 3 ≠ 1 + 1) (hone.mp he)⟩

-- Even an empty alphabet admits the empty word and a zero-step path to itself.
example (x : Fin 0 → Empty) :
    IsLeast {m : ℕ | ∃ u : ℕ → Fin 0 → Empty, u 0 = x ∧ u m = x ∧
      ∀ k < m, hammingDist (u k) (u (k + 1)) = 1} 0 := by
  simpa only [hammingDist_self] using (least_substitutions x x).1
