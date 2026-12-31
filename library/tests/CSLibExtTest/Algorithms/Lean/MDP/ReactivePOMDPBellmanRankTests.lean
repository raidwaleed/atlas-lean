/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.ReactivePOMDPBellmanRank
import MathlibExt.Probability.FiniteProbability

/-!
# Tests for the Bellman rank of tabular, low-rank and reactive processes

The examples hold for Markov decision processes on finitely many states with transition laws
summing to one and rewards in $[0, 1]$, a law of the first state, a horizon $H$ and a class of
value functions bounded by $C$, each with a policy:

* in the reactive process of a Markov decision process whose state is hidden and shows an
  observation drawn from a law of the state, the law of the context after no step is the law of
  the first context; this example assumes a deterministic policy and observations of any kind;
* the Bellman rank of that reactive process with norm parameter $(2C+1)\sqrt{|\mathcal S|}$ is at
  most the number of hidden states, for observations of any kind, here the real numbers;
* with one state, the Bellman rank of the episodic process with norm parameter $2C+1$ is at most
  $1$; this example assumes transition laws and rewards that may depend on the step;
* with transition laws that depend neither on the state nor on the action, the episodic process
  has Bellman rank at most $1$ with norm parameter $2C+1$; this example takes one coordinate, with
  the feature $1$ and the coordinate of a state its probability.
-/

namespace Cslib.Algorithms.Lean.MarkovDecision.ReactivePOMDPBellmanRankTest

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- In the reactive process of a Markov decision process on finitely many states with transition
probabilities that are nonnegative and sum to one and rewards in $[0, 1]$, whose state is hidden
and shows an observation drawn from a law $Z_s$ of the state, with observations of any kind, the
law of the context after no step of a deterministic policy is the law of the first context, the
state drawn from $b_0$ and the observation from $Z_s$. -/
example {O : Type} (M : MDP S A ℝ) (hM : M.Stochastic)
    (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1) (Z : S → PMF O) (b₀ : PMF S) {H : ℕ}
    (π : Fin (H + 1) × S × O → A) :
    (reactiveProcess M hM hr Z b₀ H).contextLaw π 0 =
      b₀.bind fun s ↦ (Z s).map fun o ↦ (Fin.clamp 0 H, s, o) :=
  contextLaw_reactiveProcess M hM hr Z b₀ π 0

/-- In the reactive process of a Markov decision process on finitely many states with transition
probabilities that are nonnegative and sum to one and rewards in $[0, 1]$, whose state is hidden and
shows a real observation drawn from a law $Z_s$ of the state, the Bellman rank with norm parameter
$(2C+1)\sqrt{|\mathcal S|}$ of a class of value functions bounded by $C$, each with a policy, is at
most the number $|\mathcal S|$ of hidden states, for an uncountable observation space equipped with
probability mass functions. Each emission law has countable support. -/
example (M : MDP S A ℝ) (hM : M.Stochastic) (hr : ∀ s a, M.reward s a ∈ Set.Icc (0 : ℝ) 1)
    (Z : S → PMF ℝ) (b₀ : PMF S) {H : ℕ}
    (pol : ((Fin (H + 1) × S × ℝ) → A → ℝ) → (Fin (H + 1) × S × ℝ) → A)
    (𝓕 : Set ((Fin (H + 1) × S × ℝ) → A → ℝ)) {C : ℝ} (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C) :
    (reactiveProcess M hM hr Z b₀ H).bellmanRank pol 𝓕
        ((2 * C + 1) * Real.sqrt (Fintype.card S)) ≤ Fintype.card S :=
  bellmanRank_reactiveProcess_le_card M hM hr Z b₀ pol 𝓕 hC le_rfl

/-- In the episodic process of a Markov decision process with one state, transition laws and
rewards in $[0, 1]$ that may depend on the step, a law $b_0$ of the first state and a horizon $H$,
the Bellman rank with norm parameter $2C+1$ of a class of value functions bounded by $C$, each with
a policy, is at most $1$. -/
example (P : ℕ → S → A → PMF S) (r : ℕ → S → A → ℝ) (hr : ∀ h s a, r h s a ∈ Set.Icc (0 : ℝ) 1)
    (b₀ : PMF S) {H : ℕ} (pol : ((Fin (H + 1) × S) → A → ℝ) → (Fin (H + 1) × S) → A)
    (𝓕 : Set ((Fin (H + 1) × S) → A → ℝ)) {C : ℝ} (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C)
    (hS : Fintype.card S = 1) :
    (episodicProcess P r hr b₀ H).bellmanRank pol 𝓕 (2 * C + 1) ≤ 1 := by
  have h := bellmanRank_episodicProcess_le_card P r hr b₀ pol 𝓕 hC
    (ζ := 2 * C + 1) (by rw [hS, Nat.cast_one, Real.sqrt_one, mul_one])
  rwa [hS] at h

/-- In the episodic process of a Markov decision process on finitely many states with rewards in
$[0, 1]$ that may depend on the step, a law $b_0$ of the first state, a horizon $H$ and transition
laws $q_h$ that depend neither on the state nor on the action, the Bellman rank with norm
parameter $2C+1$ of a class of value functions bounded by $C$, each with a policy, is at most $1$:
one coordinate, with the feature $1$ and the coordinate of a state its probability, factors the
transition laws. -/
example (q : ℕ → PMF S) (r : ℕ → S → A → ℝ) (hr : ∀ h s a, r h s a ∈ Set.Icc (0 : ℝ) 1)
    (b₀ : PMF S) {H : ℕ} (pol : ((Fin (H + 1) × S) → A → ℝ) → (Fin (H + 1) × S) → A)
    (𝓕 : Set ((Fin (H + 1) × S) → A → ℝ)) {C : ℝ} (hC : ∀ f ∈ 𝓕, ∀ x a, |f x a| ≤ C) :
    (episodicProcess (fun h _ _ ↦ q h) r hr b₀ H).bellmanRank pol 𝓕 (2 * C + 1) ≤ 1 := by
  refine bellmanRank_episodicProcess_le_of_lowRank (fun h _ _ ↦ q h) r hr b₀ one_pos pol 𝓕
    (φ := fun _ _ _ _ ↦ 1) (μ := fun h s' _ ↦ (q h s').toReal) (B := 1) (B' := 1)
    (fun h s a s' ↦ by simp) (fun h s a ↦ by simp) (fun h ↦ le_of_eq ?_) hC le_rfl
    (le_of_eq (by ring))
  simp_rw [Fin.sum_univ_one, Real.sqrt_sq ENNReal.toReal_nonneg]
  exact MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one _

end Cslib.Algorithms.Lean.MarkovDecision.ReactivePOMDPBellmanRankTest
