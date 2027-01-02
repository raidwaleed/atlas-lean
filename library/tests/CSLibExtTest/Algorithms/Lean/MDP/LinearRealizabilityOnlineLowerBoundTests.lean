/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.LinearRealizabilityOnlineLowerBound
import Mathlib.Tactic

/-!
# Tests for the exponential online lower bound under linear realizability

* $d = H = 1200$: every online algorithm that plays $16 \le 2^{1200 / 288}$ episodes outputs, on
  some process with the features of the construction, a $\frac1{20}$-optimal policy with
  probability at most $\frac1{10}$.
* One state, two actions and the horizon $1$: the algorithm that chooses the sign of the parameter
  by a fair coin outputs an optimal policy with probability at least $\frac12$ on every realizable
  process.

Every hypothesis is proved, except those of the processes in the second example, which it takes
as given.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.LinearRealizabilityOnlineLowerBoundTests

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.OnlineEpisodic
  Cslib.Algorithms.Lean.MarkovDecision.LeakingCompleteGraph

/-- $16 \le 2^{1200 / 288}$. -/
private theorem sixteen_le :
    ((16 : ℕ) : ℝ) ≤ 2 ^ ((1 / 288 : ℝ) * ((min 1200 1200 : ℕ) : ℝ)) := by
  have h : (2 : ℝ) ^ ((4 : ℕ) : ℝ) ≤ 2 ^ ((1 / 288 : ℝ) * ((min 1200 1200 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [Real.rpow_natCast] at h
  norm_num at h ⊢
  linarith

/-- The number of actions of the construction for $d = 1200$. -/
local notation "K" => ⌊Real.exp ((((1200 : ℕ) : ℝ) - 2) / 144)⌋₊ + 1

/-- For $d = H = 1200$, an online algorithm with $16$ episodes fails on some process. -/
example : ∃ φ : Option (Fin K) → Fin K → EuclideanSpace ℝ (Fin 1200),
    ∀ alg : OnlineAlgorithm (Option (Fin K)) (Fin K) 16 1200,
    ∃ (P : MDP (Option (Fin K)) (Fin K) ℝ) (hP : P.Stochastic) (r : ℕ → Option (Fin K) → Fin K → ℝ),
      (∀ h s a, r h s a ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ s a, ‖φ s a‖ ≤ 1) ∧
      ∑' x, transcriptLaw P hP r 1200 (some 0) alg.act (16 * 1200) x *
        alg.out x {π | OnlineEpisodic.optimalValue P r 1200 0 (some 0) - 1 / 20 ≤
          policyValue P hP r 1200 (some 0) π.toPolicy} ≤ 10⁻¹ := by
  obtain ⟨φ, hφ⟩ := exists_online_lower_bound 1200 1200 le_rfl le_rfl
  refine ⟨φ, fun alg => ?_⟩
  obtain ⟨P, hP, r, hr, hnorm, -, -, hgood⟩ := hφ 16 sixteen_le alg
  exact ⟨P, hP, r, hr, hnorm, hgood⟩

/-- With one state, two actions and the horizon $1$, choosing the sign of the parameter by a fair
coin outputs an optimal policy with probability at least $\frac12$. -/
example (φ : Unit → Bool → EuclideanSpace ℝ (Fin 1)) :
    ∃ alg : OnlineAlgorithm Unit Bool 0 1, ∀ (P : MDP Unit Bool ℝ) (hP : P.Stochastic)
      (r : ℕ → Unit → Bool → ℝ),
      (∃ θ : EuclideanSpace ℝ (Fin 1),
        ∀ s a, OnlineEpisodic.optimalQ P r 1 0 s a = inner ℝ (φ s a) θ) →
      2⁻¹ ≤ ∑' x, transcriptLaw P hP r 1 () alg.act (0 * 1) x *
        alg.out x {π | OnlineEpisodic.optimalValue P r 1 0 () ≤
          policyValue P hP r 1 () π.toPolicy} :=
  exists_algorithm_optimal_half () φ

end CSLibExtTest.Algorithms.Lean.MDP.LinearRealizabilityOnlineLowerBoundTests
