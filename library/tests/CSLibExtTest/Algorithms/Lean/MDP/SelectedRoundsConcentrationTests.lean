/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.SelectedRoundsConcentration
import Mathlib.Tactic

/-!
# Tests for the concentration of outcomes at selected rounds

Every example takes a finite Markov decision process with reward distributions on a finite set of
states and a finite set of actions with measurable singletons, a learning algorithm and a start
state.

* The two tail bounds with $u = 3$ and $a = 3/2$, for measurable selection sets with at most three
  selected rounds on every run and a measurable function with values in $[0, 1]$ almost surely
  under every outcome law: each tail has probability at most $e^{-3/2}$. This example assumes these
  hypotheses.
* With no round selected, the deviation is $0$ and the exponential moment is $1$, for every
  real $\lambda$ and time $n$. This example assumes nothing more.
* At the time $0$ no round has been selected, so the event that the deviation is at least $a > 0$
  is empty. This example assumes $a > 0$.
-/

namespace CSLibExtTest.SelectedRoundsConcentration

open MeasureTheory Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [Fintype A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- With $u = 3$ and $a = 3/2$, for measurable selection sets with at most three selected rounds on
every run and a measurable function $f$ with values in $[0, 1]$ almost surely under every outcome
law, each tail of the deviation at the selected rounds has probability at most $e^{-3/2}$. -/
example (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S)
    {L : ∀ i : ℕ, Set ((Π j : Finset.Iic i, RunPoint S A (j : ℕ)) × A)}
    (hL : ∀ i, MeasurableSet (L i)) {f : ℝ × S → ℝ} (hf : Measurable f)
    (hf01 : ∀ p, ∀ᵐ o ∂M.outcomeKernel p, f o ∈ Set.Icc 0 1) {n : ℕ}
    (hC : ∀ ω, RewardMDP.selectedCount L n ω ≤ 3) :
    M.runMeasure ρ s₀ {ω | 3 / 2 ≤ RewardMDP.selectedDeviation M L f n ω} ≤
        ENNReal.ofReal (Real.exp (-(3 / 2))) ∧
      M.runMeasure ρ s₀ {ω | RewardMDP.selectedDeviation M L f n ω ≤ -(3 / 2)} ≤
        ENNReal.ofReal (Real.exp (-(3 / 2))) := by
  have e : -2 * (3 / 2 : ℝ) ^ 2 / 3 = -(3 / 2) := by norm_num
  have h1 := RewardMDP.runMeasure_le_selectedDeviation_le ρ s₀ hL hf hf01
    (by norm_num : (0 : ℝ) < 3) hC (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have h2 := RewardMDP.runMeasure_selectedDeviation_le_neg_le ρ s₀ hL hf hf01
    (by norm_num : (0 : ℝ) < 3) hC (by norm_num : (0 : ℝ) ≤ 3 / 2)
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- With no round selected, the deviation is $0$ and the exponential moment is $1$, for every real
$\lambda$ and time $n$. -/
example (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S) (f : ℝ × S → ℝ) (l : ℝ)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * RewardMDP.selectedDeviation M (fun _ => ∅) f n ω -
      l ^ 2 / 8 * RewardMDP.selectedCount (fun _ => ∅) n ω)) ∂M.runMeasure ρ s₀ = 1 := by
  simp [RewardMDP.selectedDeviation, RewardMDP.selectedCount]

/-- At the time $0$, for every $a > 0$, no run has a deviation at least $a$ at the selected rounds.
-/
example (M : RewardMDP S A) (ρ : RewardHistoryPolicy S A) (s₀ : S)
    (L : ∀ i : ℕ, Set ((Π j : Finset.Iic i, RunPoint S A (j : ℕ)) × A)) (f : ℝ × S → ℝ)
    {a : ℝ} (ha : 0 < a) :
    M.runMeasure ρ s₀ {ω | a ≤ RewardMDP.selectedDeviation M L f 0 ω} = 0 := by
  have : {ω | a ≤ RewardMDP.selectedDeviation M L f 0 ω} = ∅ := by
    ext ω
    simp [RewardMDP.selectedDeviation, not_le.2 ha]
  rw [this, measure_empty]

end CSLibExtTest.SelectedRoundsConcentration
