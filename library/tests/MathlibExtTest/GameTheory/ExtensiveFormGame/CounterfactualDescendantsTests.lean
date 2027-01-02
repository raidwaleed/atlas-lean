/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExtensiveFormGame.CounterfactualDescendants

/-!
# Tests for descendant information sets and the counterfactual value along terminal histories

The examples hold in a finite extensive-form game $t$, for a player $i$:

* every information set $I$ of $i$ is its own descendant; this example assumes that $i$ has
  finitely many information sets;
* for every behavior strategy $\tau$ of $i$ and information set $I$ of $i$, the own reach
  $p_\tau(I, I)$ from $I$ to itself is $1$; this example assumes nothing beyond the game, the
  player, the strategy and the information set;
* when no terminal history records a move of $i$, the reach-weighted counterfactual value
  $v_i(\sigma, I)$ of every behavior profile $\sigma$ at every information set $I$ of $i$ is $0$;
  this example assumes finite nonempty action sets and perfect recall of $i$.
-/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.CounterfactualDescendants

open MathlibExt.GameTheory ExtensiveFormGame Finset

variable {ι : Type} {I : ι → Type} {A : ∀ i, I i → Type} [DecidableEq ι]

/-- In a finite extensive-form game $t$, every information set $I$ of a player $i$ is its own
descendant. The example assumes that $i$ has finitely many information sets. -/
example (t : ExtensiveFormGame ι I A) (i : ι) [Fintype (I i)] (h : I i) :
    h ∈ t.descendants i h :=
  mem_descendants.2 (Or.inl rfl)

/-- In a finite extensive-form game $t$, for a player $i$, a behavior strategy $\tau$ of $i$ and
an information set $I$ of $i$, the own reach $p_\tau(I, I)$ from $I$ to itself is $1$. The example
assumes nothing beyond the game, the player, the strategy and the information set. -/
example (t : ExtensiveFormGame ι I A) (i : ι) (τ : BehaviorStrategy A i) (h : I i) :
    t.ownReachBetween i τ h h = 1 :=
  t.ownReachBetween_self i τ h

/-- In a finite extensive-form game $t$ with finite nonempty action sets in which a player $i$
has perfect recall and no terminal history records a move of $i$, the reach-weighted
counterfactual value $v_i(\sigma, I)$ of every behavior profile $\sigma$ at every information set
$I$ of $i$ is $0$. -/
example [∀ i h, Fintype (A i h)] [∀ i h, Nonempty (A i h)] (t : ExtensiveFormGame ι I A) (i : ι)
    (hr : t.PerfectRecall i) (htr : ∀ l, t.trace i l = []) (σ : ∀ j, BehaviorStrategy A j)
    (h : I i) : t.counterfactualValue i σ h = 0 := by
  classical
  rw [counterfactualValue_eq_sum_trace hr]
  refine sum_eq_zero fun l _ ↦ ?_
  rw [ite_eq_right_iff]
  rintro ⟨a, q, hq⟩
  rw [htr l] at hq
  simp at hq

end MathlibExtTest.GameTheory.ExtensiveFormGame.CounterfactualDescendants
