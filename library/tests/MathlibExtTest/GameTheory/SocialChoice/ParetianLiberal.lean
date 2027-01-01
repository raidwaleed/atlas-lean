/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ParetianLiberal

/-!
# Tests for Sen's impossibility of a Paretian liberal

Ranking by a numerical score is an ordering with the expected strict part. The rule that makes
all alternatives socially indifferent is a social decision function but violates the weak Pareto
principle, and with one individual minimal liberalism cannot hold. The theorem applies to two
individuals and two alternatives.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.ParetianLiberal

open WantedExt.GameTheory.WelfareRightsAggregationWanted

/-- Ranking natural numbers by size, a larger number being better. -/
def bySize : ℕ → ℕ → Prop := fun a b => b ≤ a

example : IsOrdering bySize :=
  ⟨fun a b => le_total b a, fun _ _ _ h₁ h₂ => le_trans h₂ h₁⟩

example : StrictPart bySize 2 1 ∧ ¬ StrictPart bySize 1 1 := by
  simp [StrictPart, bySize]

/-- The rule under which all alternatives are socially indifferent. -/
def indifferent {X : Type} {n : ℕ} : (Fin n → X → X → Prop) → X → X → Prop :=
  fun _ _ _ => True

example {X : Type} {n : ℕ} : IsSocialDecisionFunction (indifferent (X := X) (n := n)) := by
  intro R _
  refine ⟨fun _ => trivial, fun _ _ => Or.inl trivial, fun x h => ?_⟩
  cases h with
  | single h => exact h.2 trivial
  | tail _ h => exact h.2 trivial

example : ¬ SatisfiesWeakParetoSDF (indifferent (X := Bool) (n := 1)) := by
  intro h
  have := h (fun _ a b => a = true ∨ b = false)
    (fun _ => ⟨by decide, by decide⟩) true false (fun _ => by simp [StrictPart])
  exact this.2 trivial

example {X : Type} (f : (Fin 1 → X → X → Prop) → X → X → Prop) :
    ¬ SatisfiesMinimalLiberalism f := by
  rintro ⟨j, k, hjk, -⟩
  exact hjk (Subsingleton.elim j k)

example : ¬ ∃ f : (Fin 2 → Bool → Bool → Prop) → Bool → Bool → Prop,
    IsSocialDecisionFunction f ∧ SatisfiesWeakParetoSDF f ∧ SatisfiesMinimalLiberalism f :=
  sen_impossibility_paretian_liberal

end MathlibExtTest.GameTheory.SocialChoice.ParetianLiberal
