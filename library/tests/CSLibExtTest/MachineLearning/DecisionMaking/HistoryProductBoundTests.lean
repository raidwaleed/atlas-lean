/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.DecisionMaking.HistoryProductBound

/-!
# Tests for a product over the rounds of a run

The examples hold in decision making with structured observations:

* with the factor $1$ at every round, the mean of the product is at most $1$; this example
  assumes nothing;
* over no round the mean of the product is $1$; this example assumes nothing.
-/

namespace Cslib.MachineLearning.DecisionMaking.HistoryProductBoundTest

open Finset MeasureTheory Cslib.MachineLearning.DecisionMaking
open scoped ENNReal

variable {D O : Type} [MeasurableSpace D] [MeasurableSpace O]

/-- With the factor $1$ at every round, the mean of the product is at most $1$. -/
example (M : Model D O) (p : Learner D O) (T : ℕ) :
    ∫⁻ h : History D O T, ∏ t : Fin T,
        (fun (_ : History D O t) (_ : D) (_ : ℝ × O) ↦ (1 : ℝ≥0∞))
          (fun i ↦ h (Fin.castLE t.isLt.le i)) (h t).1 (h t).2 ∂(historyLaw M p T) ≤ 1 :=
  lintegral_prod_le_one M p (fun _ _ _ _ ↦ (1 : ℝ≥0∞)) (fun t ↦ measurable_const)
    (fun t h ↦ by simp) T

/-- Over no round the mean of the product is $1$. -/
example (M : Model D O) (p : Learner D O) (g : (t : ℕ) → History D O t → D → (ℝ × O) → ℝ≥0∞) :
    ∫⁻ h : History D O 0, ∏ t : Fin 0,
      g t (fun i ↦ h (Fin.castLE t.isLt.le i)) (h t).1 (h t).2 ∂(historyLaw M p 0) = 1 := by
  simp [historyLaw]

end Cslib.MachineLearning.DecisionMaking.HistoryProductBoundTest
