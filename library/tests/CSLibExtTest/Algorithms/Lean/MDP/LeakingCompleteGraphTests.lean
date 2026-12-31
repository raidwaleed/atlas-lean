/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.LeakingCompleteGraph
import Mathlib.Tactic

/-!
# Tests for leaking complete graph processes

* The standard basis vectors of $\mathbb{R}^3$ form a frame for $m = 3$; their edge probabilities
  are $\frac13$, and the process for $a^\ast = 2$ is stochastic.
* In that process, from the state $1$ the action $3$ moves to the state $3$ with probability
  $\frac13$ and costs $\frac19$, and the action $2$ ends the episode with the reward $\frac13$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.LeakingCompleteGraphTests

open Cslib.Algorithms.Lean.MarkovDecision Cslib.Algorithms.Lean.MarkovDecision.LeakingCompleteGraph
open scoped InnerProductSpace

/-- The standard basis of $\mathbb{R}^3$. -/
private noncomputable def basis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i 1

/-- The standard basis of $\mathbb{R}^3$ is a frame. -/
private theorem isFrame_basis3 : IsFrame basis3 := by
  refine ⟨fun i => by simp [basis3], fun i j hij => ?_, fun j hj => ?_⟩
  · simp [basis3, EuclideanSpace.inner_single_left, Ne.symm hij]
  · simp [basis3, EuclideanSpace.inner_single_left, hj]

/-- Its edge probabilities are $\frac13$. -/
example {i j : Fin 3} (hij : i ≠ j) : edgeProb basis3 i j = 1 / 3 := by
  simp [edgeProb, basis3, EuclideanSpace.inner_single_left, Ne.symm hij]

/-- The process for $a^\ast = 2$ is stochastic. -/
example : (mdp basis3 1).Stochastic := mdp_stochastic isFrame_basis3 1

/-- From the state $1$, the action $3$ moves to the state $3$ with probability $\frac13$. -/
example : (mdp basis3 1).prob (some 0) 2 (some 2) = 1 / 3 := by
  simp [mdp, edgeProb, basis3, EuclideanSpace.inner_single_left]

/-- From the state $1$, the action $3$ costs $\frac19$. -/
example : (mdp basis3 1).reward (some 0) 2 = -(1 / 9) := by
  simp [mdp, edgeProb, basis3, EuclideanSpace.inner_single_left]
  norm_num

/-- From the state $1$, the action $2$ ends the episode with the reward $\frac13$. -/
example : (mdp basis3 1).reward (some 0) 1 = 1 / 3 ∧
    (mdp basis3 1).prob (some 0) 1 none = 1 := by
  simp [mdp, edgeProb, basis3, EuclideanSpace.inner_single_left]

end CSLibExtTest.Algorithms.Lean.MDP.LeakingCompleteGraphTests
