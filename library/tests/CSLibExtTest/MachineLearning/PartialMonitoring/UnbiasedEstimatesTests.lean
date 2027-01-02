/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PartialMonitoring.UnbiasedEstimates

/-!
# Tests for unbiased estimates of loss differences from signals

The examples hold for every game with $k$ actions, $d$ outcomes and a signal alphabet with
decidable equality:

* under every law of the action that charges every action, the importance-weighted estimate is
  unbiased for $L_{a i} - L_{b i}$ at every outcome exactly when the sums $\sum_c f(c, \Phi_{c i})$
  equal it;
* with a finite alphabet, a pair is locally observable exactly when such an $f$ vanishing off the
  incident actions exists;
* with $k \ge 1$ actions and full information, the function that reads the outcome at one action
  gives the loss difference, so every pair is globally observable.
-/

namespace Cslib.MachineLearning.PartialMonitoring.UnbiasedEstimatesTest

open Cslib.MachineLearning.PartialMonitoring

variable {k d : ℕ} {Sig : Type} [DecidableEq Sig]

/-- In a game, for every law $p$ of the action with $p_c > 0$ for every action and every function
$f$ of an action and a signal, the estimate $f(A, \Phi_{A i}) / p_A$ has expectation
$L_{a i} - L_{b i}$ at every outcome exactly when $\sum_c f(c, \Phi_{c i}) = L_{a i} - L_{b i}$ at
every outcome. -/
example (G : Game k d Sig) (a b : Fin k) (p : PMF (Fin k)) (hp : ∀ c, p c ≠ 0)
    (f : Fin k → Sig → ℝ) :
    (∀ i, p.expect (fun c ↦ f c (G.feedback c i) / (p c).toReal) = G.loss a i - G.loss b i) ↔
      ∀ i, ∑ c, f c (G.feedback c i) = G.loss a i - G.loss b i :=
  G.expect_div_eq_iff_sum_eq a b p hp f

/-- In a game with a finite signal alphabet, a pair of actions is locally observable exactly when
some function $f$ of an action and a signal vanishes off the incident actions and has
$\sum_c f(c, \Phi_{c i}) = L_{a i} - L_{b i}$ at every outcome. -/
example [Fintype Sig] (G : Game k d Sig) (a b : Fin k) :
    (∃ f : Fin k → Sig → ℝ, (∀ c ∉ G.incident a b, ∀ σ, f c σ = 0) ∧
        ∀ i, ∑ c, f c (G.feedback c i) = G.loss a i - G.loss b i) ↔
      G.IsLocallyObservablePair a b :=
  G.exists_sum_eq_iff_isLocallyObservablePair a b

/-- In a game with $k \ge 1$ actions, any loss table and full information, where every action
receives the outcome itself as its signal, the function that gives $L_{a \sigma} - L_{b \sigma}$
at the first action and $0$ elsewhere sums to the loss difference, so every pair of actions is
globally observable. -/
example [NeZero k] (L : Fin k → Fin d → ℝ) (a b : Fin k) :
    (⟨L, fun _ i ↦ i⟩ : Game k d (Fin d)).IsGloballyObservablePair a b := by
  refine (Game.exists_sum_eq_iff_isGloballyObservablePair _ a b).1
    ⟨fun c σ ↦ if c = (0 : Fin k) then L a σ - L b σ else 0, fun i ↦ ?_⟩
  rw [Finset.sum_eq_single (0 : Fin k)]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

end Cslib.MachineLearning.PartialMonitoring.UnbiasedEstimatesTest
