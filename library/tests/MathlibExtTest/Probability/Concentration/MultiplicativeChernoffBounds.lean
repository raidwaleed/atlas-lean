/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.MultiplicativeChernoffBounds
import Mathlib.Tactic

/-!
# Tests for the multiplicative Chernoff bounds in one statement

* If the sum of independent variables in $[0, 1]$ has mean at most $10$, it reaches $20$ with
  probability at most $(e/4)^{10}$, and $(e/4)^{10} \le e^{-10/3}$.
* If the mean is $E$, the sum deviates from it by at least $E/2$ with probability at most
  $2e^{-E/12}$.

Both examples assume $m$ independent measurable variables with values in $[0, 1]$ almost surely
on a probability space.
-/

namespace MathlibExtTest.Probability.Concentration.MultiplicativeChernoffBounds

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Concentration.MultiplicativeChernoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {m : ℕ} {Y : Fin m → Ω → ℝ}

/-- If the sum has mean at most $10$, it reaches $20$ with probability at most $(e/4)^{10}$, and
$(e/4)^{10} \le e^{-10/3}$ (second part at $\mu = 10$, $\delta = 1$). -/
example (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) (hμ : ∫ ω, ∑ i, Y i ω ∂P ≤ 10) :
    P.real {ω | 20 ≤ ∑ i, Y i ω} ≤ (Real.exp 1 / 4) ^ 10 ∧
      (Real.exp 1 / 4) ^ 10 ≤ Real.exp (-(10 / 3)) := by
  have h := (multiplicative_chernoff_bounds hY hind h01).2.1 10 1 hμ zero_le_one
  norm_num at h
  exact h

/-- The sum deviates from its mean $E$ by at least $E/2$ with probability at most $2e^{-E/12}$
(last part at $\delta = 1/2$). -/
example (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (h01 : ∀ i, ∀ᵐ ω ∂P, Y i ω ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | (∫ ω, ∑ i, Y i ω ∂P) / 2 ≤ |∑ i, Y i ω - ∫ ω, ∑ i, Y i ω ∂P|} ≤
      2 * Real.exp (-((∫ ω, ∑ i, Y i ω ∂P) / 12)) := by
  have h := (multiplicative_chernoff_bounds hY hind h01).2.2.2.2 (1 / 2) (by norm_num)
    (by norm_num)
  have e1 (x : ℝ) : x / 2 = 1 / 2 * x := by ring
  have e2 (x : ℝ) : -(x / 12) = -((1 / 2) ^ 2 * x / 3) := by ring
  rw [e1, e2]
  exact h

end MathlibExtTest.Probability.Concentration.MultiplicativeChernoffBounds
