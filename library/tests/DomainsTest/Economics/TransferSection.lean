/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.TransferSection

open TransferSection MathlibExt.Economics

variable {I : Type*} [Fintype I] {L s J : ℕ} (E : Economy I L s J)
  (p : Price L s) (M : RealGrassmannian J s)

-- The exempt consumer faces exactly the ordinary nonnegative budget set.
example : E.budget p M E.exempt =
    Consumer.nonnegBudgetSet p.val (p.val ⬝ᵥ E.endowment E.exempt) := by
  simp [Economy.budget]

-- Every other consumer's maximizing plan satisfies the transfer constraint.
example (i : I) (hi : i ≠ E.exempt) :
    (fun r => stateValue p r fun l => (E.demand p M i).val (l, some r) -
      E.endowment i (l, some r)) ∈ (M : Submodule ℝ (Fin s → ℝ)) :=
  (E.demand p M i).property.1.2 hi

-- V does not see any redistribution of date-zero prices.
example (q : Price L s) (h : ∀ l r, p.val (l, some r) = q.val (l, some r)) :
    E.payoff p = E.payoff q := by
  funext j
  simp only [Economy.payoff, stateValue, h]

-- With zero deliveries, the zero matrix is incident to every plane.
example (h : E.delivery = 0) : E.sectionValue p M = 0 ↔ E.projectedDemand p M = 0 := by
  rw [E.fixed_target_equivalence]
  constructor
  · rintro ⟨B, hB⟩
    have hz := congrArg Prod.fst hB
    exact hz
  · intro hz
    refine ⟨0, Prod.ext hz ?_⟩
    funext j
    ext r
    simp [Economy.fixedValue, Economy.payoff, stateValue, h]
