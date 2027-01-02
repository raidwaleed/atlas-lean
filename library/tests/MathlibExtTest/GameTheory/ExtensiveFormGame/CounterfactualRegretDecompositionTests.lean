/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExtensiveFormGame.CounterfactualRegretDecomposition

/-!
# Tests for the decomposition of the full counterfactual regret

The examples hold in a finite extensive-form game $t$ with finite action sets, for a player $i$,
behavior profiles $\sigma^1, \dots, \sigma^T$, a behavior strategy $\tau$ of $i$ and an
information set $I$ of $i$, with $F_i^T(I, \tau)$ the full cumulative counterfactual regret of
$\tau$ at $I$:

* with no rounds, $T = 0$, the full cumulative counterfactual regret $F_i^0(I, \tau)$ is $0$;
  this example assumes nothing beyond the game, the player, the strategy and the information set;
* if $i$ plays $\tau$ in every round, with $\sigma^t_i = \tau$ for every $t$, then
  $F_i^T(I, \tau) = 0$;
* when the cumulative counterfactual regret $C_i^T(J, a)$ of every action $a$ at every
  descendant $J$ of $I$ is $0$, so is $F_i^T(I, \tau)$; this example assumes finite nonempty
  action sets, finitely many information sets of $i$ and perfect recall of $i$.
-/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.CounterfactualRegretDecomposition

open MathlibExt.GameTheory ExtensiveFormGame Finset

variable {ι : Type} {I : ι → Type} {A : ∀ i, I i → Type} [DecidableEq ι] [∀ i, DecidableEq (I i)]
  [∀ i h, Fintype (A i h)]

/-- In a finite extensive-form game $t$ with finite action sets, for a player $i$, a behavior
strategy $\tau$ of $i$ and an information set $I$ of $i$, the full cumulative counterfactual
regret $F_i^0(I, \tau)$ over no rounds is $0$. -/
example (t : ExtensiveFormGame ι I A) (i : ι) (σs : Fin 0 → ∀ j, BehaviorStrategy A j)
    (τ : BehaviorStrategy A i) (h : I i) : t.fullCounterfactualRegret i σs τ h = 0 := by
  simp [fullCounterfactualRegret]

/-- In a finite extensive-form game $t$ with finite action sets, if a player $i$ plays the
behavior strategy $\tau$ in every round of the behavior profiles $\sigma^1, \dots, \sigma^T$,
then the full cumulative counterfactual regret $F_i^T(I, \tau)$ at every information set $I$ of
$i$ is $0$. -/
example (t : ExtensiveFormGame ι I A) (i : ι) {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j)
    (τ : BehaviorStrategy A i) (hτ : ∀ s, σs s i = τ) (h : I i) :
    t.fullCounterfactualRegret i σs τ h = 0 := by
  refine sum_eq_zero fun s _ ↦ ?_
  rw [← hτ s, Function.update_eq_self, sub_self]

/-- In a finite extensive-form game $t$ with finite nonempty action sets in which a player $i$
has finitely many information sets and perfect recall, for behavior profiles
$\sigma^1, \dots, \sigma^T$, a behavior strategy $\tau$ of $i$ and an information set $I$ of
$i$, if the cumulative counterfactual regret $C_i^T(J, a)$ of every action $a$ at every
descendant $J$ of $I$ is $0$, then so is $F_i^T(I, \tau)$. -/
example [∀ i h, Nonempty (A i h)] (t : ExtensiveFormGame ι I A) (i : ι) [Fintype (I i)]
    (hr : t.PerfectRecall i) {T : ℕ} (σs : Fin T → ∀ j, BehaviorStrategy A j)
    (τ : BehaviorStrategy A i) (h : I i)
    (h0 : ∀ J ∈ t.descendants i h, ∀ a, t.cumulativeCounterfactualRegret i σs J a = 0) :
    t.fullCounterfactualRegret i σs τ h = 0 := by
  rw [fullCounterfactualRegret_eq_sum hr]
  exact sum_eq_zero fun J hJ ↦ by simp [h0 J hJ]

end MathlibExtTest.GameTheory.ExtensiveFormGame.CounterfactualRegretDecomposition
