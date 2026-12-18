/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StemCellDivision
public import Domains.Biology.Dynamics.StemCellDivisionStemCellDivisionModel
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Symmetric and asymmetric stem-cell division -/

@[expose] public section

namespace WantedExt.Biology.StemCellDivisionWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- For `0 < lam`, `0 ≤ rPlus`, `0 ≤ rMinus` and `0 ≤ t`, the mean of Kendall's one-founder
law with birth rate `rPlus * lam` and death rate `rMinus * lam` at time `t` is
`exp ((rPlus - rMinus) * lam * t)`: the series of `n * prob (rPlus * lam) (rMinus * lam) t n`
over `n` sums to `exp ((rPlus - rMinus) * lam * t)`. -/
theorem hasSum_one_founder_mean (lam rPlus rMinus t : ℝ) (hRate : 0 < lam)
    (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => (n : ℝ) *
      MathlibExt.Probability.LinearBirthDeath.prob (rPlus * lam) (rMinus * lam) t n)
      (Real.exp ((rPlus - rMinus) * lam * t)) := by
  simpa only [sub_mul] using MathlibExt.Probability.LinearBirthDeath.hasSum_mul_prob
    (mul_nonneg hPlus hRate.le) (mul_nonneg hMinus hRate.le) ht

end WantedExt.Biology.StemCellDivisionWanted
