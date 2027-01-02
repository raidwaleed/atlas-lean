/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PartialMonitoring.LinearRegret
import CSLibExt.MachineLearning.PartialMonitoring.UnbiasedEstimates

/-!
# Tests for minimax regret at least εn without global observability

The examples hold for every game with $k \ge 1$ actions, $d \ge 1$ outcomes and a finite signal
alphabet with decidable equality:

* the common part of the cells of two neighbours contains an outcome law with positive entries;
* a game without global observability has minimax regret at least $\varepsilon n$ at every
  horizon $n$, for some $\varepsilon > 0$;
* with two outcomes and a single signal, neighbours whose losses differ by different amounts at
  the two outcomes give minimax regret at least $\varepsilon n$.
-/

namespace Cslib.MachineLearning.PartialMonitoring.LinearRegretTest

open Cslib.MachineLearning.PartialMonitoring

variable {k d : ℕ} {Sig : Type} [DecidableEq Sig]

/-- In a game, the common part of the cells of two neighbours $a, b$ contains an outcome law with
positive entries. -/
example (G : Game k d Sig) (a b : Fin k) (hab : G.AreNeighbours a b) :
    ∃ u ∈ G.cell a ∩ G.cell b, ∀ i, 0 < u i :=
  G.exists_mem_inter_forall_pos hab

/-- A game with $k \ge 1$ actions, $d \ge 1$ outcomes and a finite signal alphabet with decidable
equality, without global observability, has minimax regret at least $\varepsilon n$ at every horizon
$n$, for some $\varepsilon > 0$. -/
example [NeZero k] [NeZero d] [Fintype Sig] (G : Game k d Sig) (h : ¬ G.IsGloballyObservable) :
    ∃ ε > 0, ∀ n : ℕ, ε * n ≤ G.minimaxRegret n :=
  G.exists_pos_mul_le_minimaxRegret h

/-- In a game with $k \ge 1$ actions, two outcomes and a single signal, neighbours $a, b$ with
$L_{a 0} - L_{b 0} \ne L_{a 1} - L_{b 1}$ give minimax regret at least $\varepsilon n$ at every
horizon $n$, for some $\varepsilon > 0$: every sum $\sum_c f(c, \Phi_{c i})$ is the same at both
outcomes, so the pair is not globally observable. -/
example [NeZero k] (G : Game k 2 Unit) (a b : Fin k) (hab : G.AreNeighbours a b)
    (hL : G.loss a 0 - G.loss b 0 ≠ G.loss a 1 - G.loss b 1) :
    ∃ ε > 0, ∀ n : ℕ, ε * n ≤ G.minimaxRegret n := by
  refine G.exists_pos_mul_le_minimaxRegret_of_pair hab fun h ↦ hL ?_
  obtain ⟨f, hf⟩ := (G.exists_sum_eq_iff_isGloballyObservablePair a b).2 h
  rw [← hf 0, ← hf 1]

end Cslib.MachineLearning.PartialMonitoring.LinearRegretTest
