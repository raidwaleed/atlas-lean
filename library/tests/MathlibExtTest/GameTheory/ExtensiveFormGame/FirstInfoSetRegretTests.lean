/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ExtensiveFormGame.FirstInfoSetRegret

/-!
# Tests for the overall regret from the first information sets

The examples hold in a finite extensive-form game $t$, for a player $i$ and behavior profiles
$\sigma^1, \dots, \sigma^T$, with $R_i^T$ the average overall regret of $i$ (the number $0$ for
$T = 0$), $\mathcal I_i^0$ the set of the first information sets of $i$ and $F_i^T(I, \tau)$ the
full cumulative counterfactual regret of a behavior strategy $\tau$ of $i$ at $I$:

* an information set of $i$ without histories is a first information set of $i$; this example
  assumes nothing else;
* some pure strategy $s$ of $i$, played as a behavior strategy, gives
  $T R_i^T = \sum_{I \in \mathcal I_i^0} F_i^T(I, s)$; this example assumes finite nonempty action
  sets, finitely many information sets of $i$ and perfect recall of $i$, and takes $s$ from
  `exists_pure_deviationGain_max`, a pure strategy that maximizes the total payoff of $i$;
* if $i$ has no information sets, then $R_i^T = 0$; this example assumes finite action sets;
* if no terminal history records a move of $i$, then $F_i^T(I, \tau) = 0$ at every information set
  $I$ of $i$ and for every behavior strategy $\tau$ of $i$; this example assumes finite nonempty
  action sets.
-/

namespace MathlibExtTest.GameTheory.ExtensiveFormGame.FirstInfoSetRegret

open MathlibExt.GameTheory ExtensiveFormGame Finset

variable {ι : Type} {I : ι → Type} {A : ∀ i, I i → Type} [DecidableEq ι]

/-- In a finite extensive-form game $t$, an information set of a player $i$ in which no history
lies is a first information set of $i$. -/
example (t : ExtensiveFormGame ι I A) (i : ι) (h : I i) (hno : ∀ o, ¬ t.InCell ⟨i, h⟩ o) :
    t.IsFirstInfoSet i h :=
  fun o ho ↦ absurd ho (hno o)

/-- In a finite extensive-form game $t$ with finite nonempty action sets in which a player $i$
has finitely many information sets and perfect recall, for behavior profiles
$\sigma^1, \dots, \sigma^T$, some pure strategy $s$ of $i$ gives
$T R_i^T = \sum_{I \in \mathcal I_i^0} F_i^T(I, s)$, with $R_i^T$ the average overall regret of
$i$, $\mathcal I_i^0$ the set of the first information sets of $i$ and $F_i^T(I, s)$ the full
cumulative counterfactual regret of $s$ at $I$. -/
example [∀ i h, Fintype (A i h)] [∀ i h, Nonempty (A i h)] [∀ i, DecidableEq (I i)]
    (t : ExtensiveFormGame ι I A) (i : ι) [Fintype (I i)] (hr : t.PerfectRecall i) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) :
    ∃ s : PureStrategy A i, T * t.overallRegret i σs =
      ∑ h ∈ t.firstInfoSets i, t.fullCounterfactualRegret i σs (fun h ↦ PMF.pure (s h)) h := by
  obtain ⟨s, hs, -⟩ := exists_pure_deviationGain_max hr σs
  refine ⟨s, (mul_overallRegret_eq_sum_firstInfoSets hr σs _ fun τ ↦ ?_).1⟩
  have := hs τ
  simp only [deviationGain, sum_sub_distrib] at this
  linarith

/-- In a finite extensive-form game $t$ with finite action sets in which a player $i$ has no
information sets, the average overall regret $R_i^T$ of $i$ over any behavior profiles
$\sigma^1, \dots, \sigma^T$ is $0$. -/
example [∀ i h, Fintype (A i h)] (t : ExtensiveFormGame ι I A) (i : ι) [IsEmpty (I i)] {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) : t.overallRegret i σs = 0 :=
  overallRegret_eq_zero_of_isEmpty σs

/-- In a finite extensive-form game $t$ with finite nonempty action sets in which no terminal
history records a move of a player $i$, the full cumulative counterfactual regret
$F_i^T(I, \tau)$ of every behavior strategy $\tau$ of $i$ over behavior profiles
$\sigma^1, \dots, \sigma^T$ is $0$ at every information set $I$ of $i$. -/
example [∀ i h, Fintype (A i h)] [∀ i h, Nonempty (A i h)] [∀ i, DecidableEq (I i)]
    (t : ExtensiveFormGame ι I A) (i : ι) (htr : ∀ l, t.trace i l = []) {T : ℕ}
    (σs : Fin T → ∀ j, BehaviorStrategy A j) (τ : BehaviorStrategy A i) (h : I i) :
    t.fullCounterfactualRegret i σs τ h = 0 := by
  simp [fullCounterfactualRegret, counterfactualValue_eq_zero_of_trace_eq_nil htr]

end MathlibExtTest.GameTheory.ExtensiveFormGame.FirstInfoSetRegret
