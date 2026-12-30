/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.GroupTapeMachine

/-! # Tests of machines with a group as their tape -/

namespace CSLibExtTest.Computability.Decidability.GroupTapeMachine

open Cslib.Decidability SymbolicDynamics.GroupSubshift

variable {G S Q A : Type*} [Group G] [Finite S] [Finite Q] [Finite A]
  {Γ : GeneratingAlphabet G S}

-- A machine whose initial state is accepting accepts every input, after zero steps.
example (M : GroupTapeMachine Γ Q A) (h : M.start ∈ M.accept) (F : Finset G) (p : F → A) :
    M.Accepts F p := by
  unfold GroupTapeMachine.Accepts
  exact ⟨0, by simpa [GroupTapeMachine.initial] using h⟩

-- On the empty input the head scans a blank first; one step with `δ ⊔ q₀ = (b, r, s)` writes `b`
-- at `1`, moves the head to `Γ.val s` and enters the state `r`.
example (M : GroupTapeMachine Γ Q A) (p : (∅ : Finset G) → A) (b : A) (r : Q) (s : S)
    (hδ : M.δ M.blank M.start = (b, r, s)) :
    (M.step (M.initial ∅ p)).1 1 = b ∧ (M.step (M.initial ∅ p)).2.1 = Γ.val s ∧
      (M.step (M.initial ∅ p)).2.2 = r := by
  simp [GroupTapeMachine.step, GroupTapeMachine.initial, hδ]

-- A configuration is a tape, a head position and a state.
example (x : G → A) (h : G) (q : Q) : GroupTapeMachine.Configuration G Q A := (x, h, q)

-- On the empty input the initial tape is blank everywhere.
example (M : GroupTapeMachine Γ Q A) (g : G) :
    (M.initial ∅ GroupTapeMachine.emptyInput).1 g = M.blank := by
  simp [GroupTapeMachine.initial]

-- A machine whose initial state is accepting accepts the empty input.
example (M : GroupTapeMachine Γ Q A) (h : M.start ∈ M.accept) :
    M.Accepts ∅ GroupTapeMachine.emptyInput := by
  unfold GroupTapeMachine.Accepts
  exact ⟨0, by simpa [GroupTapeMachine.initial] using h⟩

end CSLibExtTest.Computability.Decidability.GroupTapeMachine
