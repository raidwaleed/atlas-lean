/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Concentration.FirstTrialsSupermartingale
import Mathlib.Tactic

/-!
# Initial statistics and exponential weight of the first trials: tests

For any trial rules and outcomes on points of $X_0, X_1, \dots$, any $K$ and any history up to
time $0$:

* the statistics are $(0, 0)$;
* the weight is $1$, for all reals $\theta$, $\lambda$, $v$.

The examples assume the trial rules, the outcomes, $K$ and the history.
-/

open Finset ProbabilityTheory.FirstTrials

example {X : ℕ → Type*} (c : (t : ℕ) → (Π i : Iic t, X i) → X (t + 1) → Bool)
    (g : (t : ℕ) → (Π i : Iic t, X i) → X (t + 1) → ℝ) (K : ℕ) (h : Π i : Iic 0, X i) :
    trialStats c g K 0 h = (0, 0) :=
  trialStats_zero c g K h

example {X : ℕ → Type*} (c : (t : ℕ) → (Π i : Iic t, X i) → X (t + 1) → Bool)
    (g : (t : ℕ) → (Π i : Iic t, X i) → X (t + 1) → ℝ) (K : ℕ) (h : Π i : Iic 0, X i)
    (θ l v : ℝ) : weight (c := c) (g := g) K θ l v 0 h = 1 := by
  simp [weight, trialStats_zero]
