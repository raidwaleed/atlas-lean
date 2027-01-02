/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PartialMonitoring.InvisibleDirection
import CSLibExt.MachineLearning.PartialMonitoring.UnbiasedEstimates

/-!
# Tests for a loss-separating direction invisible to incident actions

The examples hold for every game with $k$ actions, $d$ outcomes and a signal alphabet with
decidable equality, which may be infinite:

* a pair not locally observable has a direction $q$ with $\sum_i q_i = 0$, $S_c q = 0$
  for the incident actions and $\langle \ell_a - \ell_b, q \rangle = 1$;
* in a game with two outcomes and a single signal, two actions whose losses differ by different
  amounts at the two outcomes form a pair not locally observable, so the direction exists.
-/

namespace Cslib.MachineLearning.PartialMonitoring.InvisibleDirectionTest

open Cslib.MachineLearning.PartialMonitoring Matrix

variable {k d : ℕ} {Sig : Type} [DecidableEq Sig]

/-- In a game, a pair of actions not locally observable has a direction $q$ with
$\sum_i q_i = 0$, $S_c q = 0$ for every incident action $c$ and
$\langle \ell_a - \ell_b, q \rangle = 1$. -/
example (G : Game k d Sig) (a b : Fin k) (h : ¬ G.IsLocallyObservablePair a b) :
    ∃ q : Fin d → ℝ, ∑ i, q i = 0 ∧ (∀ c ∈ G.incident a b, G.signalMatrix c *ᵥ q = 0) ∧
      (G.loss a - G.loss b) ⬝ᵥ q = 1 :=
  G.exists_invisible_direction h

/-- In a game with two outcomes and a single signal, two actions $a, b$ with
$L_{a 0} - L_{b 0} \ne L_{a 1} - L_{b 1}$ form a pair not locally observable: every sum
$\sum_c f(c, \Phi_{c i})$ is the same at both outcomes. So there is a direction $q$ with
$q_0 + q_1 = 0$, invisible to the incident actions, with
$\langle \ell_a - \ell_b, q \rangle = 1$. -/
example (G : Game k 2 Unit) (a b : Fin k)
    (hab : G.loss a 0 - G.loss b 0 ≠ G.loss a 1 - G.loss b 1) :
    ∃ q : Fin 2 → ℝ, ∑ i, q i = 0 ∧ (∀ c ∈ G.incident a b, G.signalMatrix c *ᵥ q = 0) ∧
      (G.loss a - G.loss b) ⬝ᵥ q = 1 := by
  refine G.exists_invisible_direction fun h ↦ hab ?_
  obtain ⟨f, -, hf⟩ := (G.mem_signalSpan_iff _ _).1 h
  have h0 := hf 0
  have h1 := hf 1
  simp only [Pi.sub_apply] at h0 h1
  rw [← h0, ← h1]

end Cslib.MachineLearning.PartialMonitoring.InvisibleDirectionTest
