/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.BayesianPersuasion.SignalsAndPosteriors
import Mathlib.Tactic

/-!
# Tests for signals and distributions of posteriors

* The prior alone, with weight $1$, is the posterior of a signal whose value is $\hat v(\mu_0)$.
* The posteriors of any signal, weighted by their probabilities, have the prior as mean.
* The value of any signal is the mean of $\hat v$ under a Bayes-plausible distribution of
  posteriors, and conversely.
* One belief with weight $1$ is a distribution of posteriors with mass $1$ at that belief.

Each example states its assumptions in its docstring.
-/

namespace DomainsTest.Economics.BayesianPersuasion.SignalsAndPosteriors

open WantedExt.Economics.BayesianPersuasionWithSignalsWanted Domains.Economics.BayesianPersuasion

variable {Ω A : Type*} [Fintype Ω] {μ₀ : Belief Ω} {u v : A → Ω → ℝ}
  (P : BayesianPersuasionWithSignals Ω A μ₀ u v)

/-- In a Bayesian persuasion model with finitely many states and a prior that gives every state
positive probability, some signal has the value $\hat v(\mu_0)$. -/
example (hμ₀ : ∀ ω, 0 < μ₀.weights ω) : ∃ π : Signal Ω, P.value π = P.hatV μ₀ := by
  obtain ⟨π, -, -, -, -, -, -, h⟩ := exists_signal_of_weights P hμ₀ {μ₀} (fun _ => 1)
    (fun _ _ => one_pos) (fun ω => by simp)
  exact ⟨π, by simpa using h⟩

/-- In a Bayesian persuasion model with finitely many states, for every signal, finitely many
beliefs with positive weights have the prior as mean. -/
example (π : Signal Ω) : ∃ S : Finset (Belief Ω), ∃ w : Belief Ω → ℝ, (∀ μ ∈ S, 0 < w μ) ∧
    ∀ ω, ∑ μ ∈ S, w μ * μ.weights ω = μ₀.weights ω := by
  obtain ⟨S, w, hpos, hmean, -⟩ := exists_weights_of_signal P π
  exact ⟨S, w, hpos, hmean⟩

/-- In a Bayesian persuasion model with finitely many states and a prior that gives every state
positive probability, the value of every signal is the mean of $\hat v$ under some Bayes-plausible
distribution of posteriors. -/
example (hμ₀ : ∀ ω, 0 < μ₀.weights ω) (π : Signal Ω) :
    ∃ τ : PosteriorDistribution Ω, P.IsBayesPlausible τ ∧
      ∑ μ ∈ τ.property.toFinset, posteriorMass Ω τ μ * P.hatV μ = P.value π :=
  (exists_value_iff P hμ₀ _).1 ⟨π, rfl⟩

/-- In a Bayesian persuasion model with finitely many states and a prior that gives every state
positive probability, the mean of $\hat v$ under every Bayes-plausible distribution of posteriors is
the value of some signal. -/
example (hμ₀ : ∀ ω, 0 < μ₀.weights ω) (τ : PosteriorDistribution Ω)
    (hτ : P.IsBayesPlausible τ) :
    ∃ π : Signal Ω, P.value π = ∑ μ ∈ τ.property.toFinset, posteriorMass Ω τ μ * P.hatV μ :=
  (exists_value_iff P hμ₀ _).2 ⟨τ, hτ, rfl⟩

/-- For finitely many states, every belief is the support of a distribution of posteriors with mass
$1$ at that belief. -/
example (μ : Belief Ω) :
    ∃ τ : PosteriorDistribution Ω, τ.property.toFinset = {μ} ∧ posteriorMass Ω τ μ = 1 := by
  obtain ⟨τ, h1, h2⟩ := exists_posteriorDistribution {μ} (fun _ => 1) (fun _ _ => one_pos)
    (by simp)
  exact ⟨τ, h1, h2 μ (Finset.mem_singleton_self μ)⟩

end DomainsTest.Economics.BayesianPersuasion.SignalsAndPosteriors
