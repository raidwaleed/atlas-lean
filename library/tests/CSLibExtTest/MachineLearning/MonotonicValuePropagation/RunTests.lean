/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.MonotonicValuePropagation.Run

/-!
# Tests for the run of modified Monotonic Value Propagation

The examples hold for every environment:

* the law of an episode under a policy and the law of the run are probability measures;
* the decision after a history of $t$ rounds is the policy of the algorithm before episode $t$.
-/

namespace Cslib.MachineLearning.MonotonicValuePropagation.RunTest

open Cslib.MachineLearning.MonotonicValuePropagation MeasureTheory

variable {S A H : ℕ} [NeZero S] [NeZero A]

/-- The law of an episode under a deterministic Markov policy is a probability measure. -/
example (env : Environment S A H) (π : Fin H → Fin S → Fin A) :
    IsProbabilityMeasure (episodeLaw env π) :=
  inferInstance

/-- The law of the run of $K$ episodes is a probability measure. -/
example (env : Environment S A H) (K : ℕ) (δ : ℝ) : IsProbabilityMeasure (runLaw env K δ) := by
  unfold runLaw
  infer_instance

/-- The decision after a history of $t$ rounds plays, at step $h$ and state $s$, the action of the
policy of the algorithm before episode $t$, computed from the episodes of the history. -/
example (K : ℕ) (δ : ℝ) (t : ℕ)
    (hist : DecisionMaking.History (Fin H → Fin S → Fin A) (Episode S A H) t) (h : Fin H)
    (s : Fin S) : decision K δ t hist h s = policy K δ (dataOf hist) t h s :=
  rfl

end Cslib.MachineLearning.MonotonicValuePropagation.RunTest
