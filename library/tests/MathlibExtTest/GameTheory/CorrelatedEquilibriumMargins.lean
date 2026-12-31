/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CorrelatedEquilibriumMargins

/-!
# Tests for obedience margins

* A game with two players and two strategies each has $8$ obedience rows.
* For any finite game with rational payoffs, a correlated equilibrium has nonnegative margins.
* With no players, the correlated equilibria are the vectors of mass one at the empty profile.

Each example states its assumptions in its docstring.
-/

namespace MathlibExtTest.GameTheory.CorrelatedEquilibriumMargins

open MathlibExt.GameTheory.CorrelatedEquilibrium

/-- Two players with two strategies each have $2^2 + 2^2 = 8$ obedience rows. -/
example : Fintype.card (Σ _ : Fin 2, Fin 2 × Fin 2) = 8 := by
  rw [LPTests.card_obedienceRows]
  rfl

/-- For finitely many players with finite strategy sets and rational payoffs $u$, every
correlated equilibrium for the costs $-u$ has nonnegative obedience margins. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] (u : ι → (∀ i, S i) → ℚ) (x : (∀ i, S i) → ℝ)
    (hx : IsCorrelatedEq (fun i s => -(u i s : ℝ)) x 0) (i : ι) (j k : S i) :
    0 ≤ obedienceMargin u x i j k := by
  obtain ⟨-, -, z, hz, heq⟩ := (isCorrelatedEq_iff_exists_margins u x).1 hx
  linarith [hz i j k, heq i j k]

/-- With no players and any payoffs, a vector on profiles is a correlated equilibrium exactly when
it gives the empty profile mass one. -/
example (u : Fin 0 → (Fin 0 → Fin 2) → ℚ) (x : (Fin 0 → Fin 2) → ℝ) :
    IsCorrelatedEq (fun i s => -(u i s : ℝ)) x 0 ↔ x finZeroElim = 1 := by
  rw [isCorrelatedEq_iff_exists_margins]
  constructor
  · rintro ⟨-, h1, -⟩
    rw [Fintype.sum_unique] at h1
    exact (congrArg x (Subsingleton.elim _ _)).trans h1
  · intro h
    refine ⟨fun s => ?_, ?_, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    · rw [Subsingleton.elim s finZeroElim, h]
      exact zero_le_one
    · rw [Fintype.sum_unique]
      exact (congrArg x (Subsingleton.elim _ _)).trans h

end MathlibExtTest.GameTheory.CorrelatedEquilibriumMargins
