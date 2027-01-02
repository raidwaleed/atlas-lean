/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.MDP.StationaryMeanRewardLimit

/-!
# Tests for the limit of the mean rewards of a stationary policy

* For a linear map on a finite-dimensional real normed space that does not increase norms: the
  Cesàro means of its powers applied to a vector converge.
* For a stochastic MDP with finitely many states and actions and decidable equality of states, a
  deterministic stationary policy and a start state: the mean rewards over $N$ steps converge to
  their upper limit, which equals their lower limit.
* The Cesàro means of the powers of the coordinate swap on the real plane converge at every vector.

The first example assumes a linear map with $\lVert T v \rVert \le \lVert v \rVert$, the second and
third a stochastic MDP; every other hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.StationaryMeanRewardLimit

open Filter Topology Finset Cslib.Algorithms.Lean.MarkovDecision

/-- For a linear map $T$ on a finite-dimensional real normed space with
$\lVert T v \rVert \le \lVert v \rVert$, the means $\frac1n \sum_{k<n} T^k v$ converge. -/
example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (v : E) :
    ∃ x, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ range n, (T ^ k) v) atTop (𝓝 x) :=
  exists_tendsto_cesaro_of_norm_le T hT v

/-- For a stochastic MDP with finitely many states and actions, decidable equality of states, a
deterministic stationary policy and a start state, the mean rewards over $N$ steps converge to
their upper limit. -/
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] {M : MDP S A ℝ} (hM : M.Stochastic)
    (σ : S → A) (s₀ : S) :
    Tendsto (fun N : ℕ ↦ meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) atTop
      (𝓝 (upperGain M hM (HistoryPolicy.ofStationary σ) s₀)) :=
  tendsto_meanReward_ofStationary hM σ s₀

/-- For a stochastic MDP with finitely many states and actions, decidable equality of states, a
deterministic stationary policy and a start state, the upper limit of the mean rewards over $N$
steps equals their lower limit. -/
example {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] {M : MDP S A ℝ} (hM : M.Stochastic)
    (σ : S → A) (s₀ : S) :
    upperGain M hM (HistoryPolicy.ofStationary σ) s₀ =
      liminf (fun N : ℕ ↦ meanReward M hM (HistoryPolicy.ofStationary σ) s₀ N) atTop :=
  upperGain_ofStationary_eq_liminf hM σ s₀

/-- The Cesàro means of the powers of the coordinate swap on the real plane converge at every
starting vector. -/
example (v : Fin 2 → ℝ) : ∃ x, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ •
    ∑ k ∈ range n, ((LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1)).toLinearMap ^ k) v)
      atTop (𝓝 x) := by
  refine exists_tendsto_cesaro_of_norm_le _ (fun w ↦ ?_) v
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun i ↦ ?_
  simpa [LinearEquiv.funCongrLeft_apply] using norm_le_pi_norm w _

end CSLibExtTest.Algorithms.Lean.MDP.StationaryMeanRewardLimit
