/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.RandomDecisionScheme

/-!
# Tests for random decision schemes

* The ranking of the two alternatives true and false with true above false has top alternative
  true.
* A scheme that ignores the profile is strategy-proof in the stochastic dominance sense.
* The dictatorship of one agent is a random dictatorship.

Each example states its assumptions in its docstring.
-/

namespace MathlibExtTest.GameTheory.SocialChoice.RandomDecisionScheme

open MathlibExt.GameTheory.SocialChoice.RandomDecisionScheme
open MathlibExt.Order (StrictTotalOrder)
open MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds (firstChoice firstChoice_eq)

-- The ranking of `Bool` with `true` above `false`.
private def trueFirst : StrictTotalOrder Bool where
  lt a b := a = true ∧ b = false
  irrefl a h := by cases a <;> simp_all
  trans h1 h2 := ⟨h1.1, h2.2⟩
  total {a b} h := by cases a <;> cases b <;> simp_all

/-- The ranking of the two alternatives true and false with true above false has top alternative
true. -/
example : firstChoice trueFirst = true :=
  firstChoice_eq fun b hb => ⟨rfl, by cases b <;> simp_all⟩

/-- For any agents with decidable equality and a finite set of alternatives, a decision scheme
that gives the same lottery at every profile is strategy-proof in the stochastic dominance sense. -/
example {N A : Type} [DecidableEq N] [Fintype A] (p : PMF A) :
    IsSDStrategyProof (fun _ : N → StrictTotalOrder A => p) :=
  fun _ _ _ _ => le_rfl

/-- For finitely many agents and a finite nonempty set of alternatives, the decision scheme that
chooses the top alternative of one agent $k$ is a random dictatorship, with weight $1$ on $k$. -/
example {N A : Type} [Fintype N] [Fintype A] [Nonempty A] (k : N) :
    IsRandomDictatorship (fun P : N → StrictTotalOrder A => PMF.pure (firstChoice (P k))) :=
  (isRandomDictatorship_iff_map _).2 ⟨PMF.pure k, fun P => by rw [PMF.pure_map]⟩

end MathlibExtTest.GameTheory.SocialChoice.RandomDecisionScheme
