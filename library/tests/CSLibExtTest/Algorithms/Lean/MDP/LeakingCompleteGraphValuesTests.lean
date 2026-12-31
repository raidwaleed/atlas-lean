/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.LeakingCompleteGraphValues
import Mathlib.Tactic

/-!
# Tests for the realizability, gap and leakage of leaking complete graph processes

For the frame of the standard basis vectors of $\mathbb{R}^3$, $m = 3$, $a^\ast = 2$ and the
horizon $H = 5$:

* $V^\ast_1(1) = \frac13$, and the action $1$ in the state $1$ has a gap at least
  $\frac13 - \frac18 = \frac5{24}$;
* at the stage $2$, $Q^\ast_2(1, 2) = \langle \phi(1, 2), \theta^\ast \rangle = \frac13$;
* under every history-dependent randomized policy, the state after $3$ transitions is not
  terminal with probability at most $\frac18$.

Every hypothesis is proved.
-/

namespace CSLibExtTest.Algorithms.Lean.MDP.LeakingCompleteGraphValuesTests

open Finset Cslib.Algorithms.Lean.MarkovDecision
  Cslib.Algorithms.Lean.MarkovDecision.LeakingCompleteGraph
open scoped InnerProductSpace

/-- The standard basis of $\mathbb{R}^3$. -/
private noncomputable def basis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i 1

/-- The standard basis of $\mathbb{R}^3$ is a frame. -/
private theorem isFrame_basis3 : IsFrame basis3 := by
  refine ⟨fun i => by simp [basis3], fun i j hij => ?_, fun j hj => ?_⟩
  · simp [basis3, EuclideanSpace.inner_single_left, Ne.symm hij]
  · simp [basis3, EuclideanSpace.inner_single_left, hj]

/-- $V^\ast_1(1) = \frac13$. -/
example : optimalValue basis3 1 5 1 (some 0) = 1 / 3 :=
  optimalValue_initial isFrame_basis3 (by decide) 5 1

/-- The action $1$ in the state $1$ has the gap $\frac5{24}$ at the stage $1$. -/
example : 5 / 24 ≤ optimalValue basis3 1 5 1 (some 0) - optimalQ basis3 1 5 1 (some 0) 0 :=
  le_optimalValue_sub_optimalQ_initial isFrame_basis3 (by decide) 5 1 (by decide)

/-- $Q^\ast_2(1, 2) = \langle \phi(1, 2), \theta^\ast \rangle = \frac13$. -/
example : optimalQ basis3 1 5 2 (some 0) 1 =
    ⟪feature basis3 (some 0) 1, WithLp.toLp 2 (1, basis3 1)⟫_ℝ ∧
    ⟪feature basis3 (some 0) 1, WithLp.toLp 2 (1, basis3 1)⟫_ℝ = 1 / 3 := by
  refine ⟨optimalQ_eq_inner isFrame_basis3 5 2 (some 0) 1, ?_⟩
  rw [WithLp.prod_inner_apply]
  simp [feature, edgeProb, basis3, EuclideanSpace.inner_single_left, inner_smul_left]

/-- Under every history-dependent randomized policy, the state after $3$ transitions is not
terminal with probability at most $\frac18$. -/
example (π : HistoryPolicy (fun _ : Option (Fin 3) => (Set.univ : Set (Fin 3)))) :
    ∑ h ∈ univ.filter (fun h : History (Option (Fin 3)) (Fin 3) 3 => History.last 3 h ≠ none),
      (HistoryPolicy.law (mdp basis3 1) (mdp_stochastic isFrame_basis3 1) π (some 0) 3 h).toReal
        ≤ 1 / 8 := by
  have h := sum_law_ne_terminal_le isFrame_basis3 1 π 3
  norm_num at h ⊢
  exact h

end CSLibExtTest.Algorithms.Lean.MDP.LeakingCompleteGraphValuesTests
