/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PartialMonitoring.Observability

/-!
# Tests for signal matrices and observability in partial monitoring

The examples hold for every game with $k$ actions, $d$ outcomes and a signal alphabet with
decidable equality:

* a locally observable game is globally observable;
* the vector of ones lies in the signal span of every set of actions that contains an action,
  for an alphabet that may be infinite;
* with $k \ge 1$ actions and full information, the signal of every action being the outcome
  itself, every pair of actions is globally observable.
-/

namespace Cslib.MachineLearning.PartialMonitoring.ObservabilityTest

open Cslib.MachineLearning.PartialMonitoring

variable {k d : ℕ} {Sig : Type} [DecidableEq Sig]

/-- A locally observable game is globally observable. -/
example (G : Game k d Sig) (h : G.IsLocallyObservable) : G.IsGloballyObservable :=
  h.isGloballyObservable

/-- In a game, the vector of ones lies in the signal span of every set of actions that contains an
action $c$, for any signal alphabet with decidable equality. -/
example (G : Game k d Sig) (D : Set (Fin k)) (c : Fin k) (hc : c ∈ D) :
    (fun _ ↦ (1 : ℝ)) ∈ G.signalSpan D :=
  G.one_mem_signalSpan hc

/-- In a game with $k \ge 1$ actions, any loss table and full information, where every action
receives the outcome itself as its signal, every pair of actions is globally observable. -/
example [NeZero k] (L : Fin k → Fin d → ℝ) (a b : Fin k) :
    (⟨L, fun _ i ↦ i⟩ : Game k d (Fin d)).IsGloballyObservablePair a b := by
  set G : Game k d (Fin d) := ⟨L, fun _ i ↦ i⟩
  have hrow (j : Fin d) : Pi.single j 1 ∈ G.signalSpan Set.univ := by
    refine Submodule.subset_span ⟨⟨0, Nat.pos_of_neZero k⟩, Set.mem_univ _, j, ?_⟩
    funext i
    by_cases h : i = j
    · subst h
      simp [Game.signalMatrix, G]
    · simp [Game.signalMatrix, G, h]
  have hv : G.loss a - G.loss b = ∑ j, (G.loss a - G.loss b) j • Pi.single j 1 := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  unfold Game.IsGloballyObservablePair
  rw [hv]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hrow j)

end Cslib.MachineLearning.PartialMonitoring.ObservabilityTest
