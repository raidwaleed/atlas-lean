/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KFibonacciLagrangeInversionComplete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.KFibonacciLagrangeInversionCompleteTest

-- Positive test for `lagrange_inversion_formula_analytic` with `f(z) = 1`, `g(z) = z`, `z₀ = 1`.
example :
    ∃ ε > 0, ∃ δ > 0, ∀ α : ℂ, ‖α‖ < δ →
      (∃! w, w ∈ Metric.ball (1 : ℂ) ε ∧ w = 1 + α * 1) ∧
      ∀ w ∈ Metric.ball (1 : ℂ) ε, w = 1 + α * 1 →
        HasSum (fun m : ℕ => α ^ (m + 1) / ((m + 1).factorial : ℂ) *
            iteratedDeriv m (fun z : ℂ => (1 : ℂ) ^ (m + 1) * deriv id z) 1)
          (w - 1) :=
  lagrange_inversion_formula_analytic 1 (fun _ => 1) id analyticAt_const analyticAt_id

-- Positive test for `kFibonacci_root_pow_eq_binomial_series` at `k = 2`, `n = 2`, `α = φ`.
example :
    ∃ S : ℝ, HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) *
        ((Ring.choose ((2 * (ℓ + 1) + ℓ : ℕ) - (2 : ℤ)) ℓ : ℤ) : ℝ) / 2 ^ (3 * ℓ)) S ∧
      Real.goldenRatio ^ 2 = 2 ^ 2 - 2 * (2 : ℝ) ^ ((2 : ℤ) - 2 - 1) * S := by
  have hroot : Real.goldenRatio ^ 2 = ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
    simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm]
  exact kFibonacci_root_pow_eq_binomial_series 2 2 le_rfl (by decide)
    Real.goldenRatio Real.goldenRatio_pos hroot

-- Positive test for `hasSum_binomial_series_kFibonacci_asymptotic` at `k = 2`, `n = 2`, `α = φ`.
example :
    HasSum (fun ℓ : ℕ => (2 : ℝ) ^ ((2 : ℤ) - 2) *
        ((Ring.choose ((3 * ℓ : ℕ) - (2 : ℤ)) ℓ -
          (if ℓ = 0 then 0 else Ring.choose ((3 * ℓ : ℕ) - (2 : ℤ)) (ℓ - 1)) : ℤ) : ℝ) /
        2 ^ (3 * ℓ))
      ((Real.goldenRatio - 1) / (3 * Real.goldenRatio - 4) * Real.goldenRatio ^ ((2 : ℤ) - 1)) := by
  have hroot : Real.goldenRatio ^ 2 = ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
    simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm]
  have h := hasSum_binomial_series_kFibonacci_asymptotic 2 2 le_rfl (by decide)
    Real.goldenRatio Real.goldenRatio_pos hroot
  convert h using 1
  norm_num

-- Negative boundary test for `kFibonacci_root_pow_eq_binomial_series`:
-- dropping `0 < α` at `k = 2`, `n = 1`, `α = Real.goldenConj = (1 - √5) / 2` (which still
-- satisfies `2 ≤ k`, `1 ≤ n`, and `α ^ 2 = ∑ i ∈ Finset.range 2, α ^ i`) makes the conclusion
-- fail, because the series `S` depends only on `k` and `n` and yields `Real.goldenRatio ≠ α`.
example :
    ¬ (∃ S : ℝ, HasSum (fun ℓ : ℕ => 1 / ((ℓ : ℝ) + 1) *
        ((Ring.choose ((2 * (ℓ + 1) + ℓ : ℕ) - (1 : ℤ)) ℓ : ℤ) : ℝ) / 2 ^ (3 * ℓ)) S ∧
      Real.goldenConj ^ 1 = 2 ^ 1 - (1 : ℕ) * (2 : ℝ) ^ ((1 : ℤ) - 2 - 1) * S) := by
  have hroot : Real.goldenRatio ^ 2 = ∑ i ∈ Finset.range 2, Real.goldenRatio ^ i := by
    simp [Finset.sum_range_succ, Real.goldenRatio_sq, add_comm]
  obtain ⟨S₀, hS₀, heq₀⟩ := kFibonacci_root_pow_eq_binomial_series 2 1 le_rfl le_rfl
    Real.goldenRatio Real.goldenRatio_pos hroot
  rintro ⟨S, hS, heq⟩
  have hSeq : S = S₀ := hS.unique hS₀
  rw [hSeq] at heq
  have hne : Real.goldenConj ≠ Real.goldenRatio := by
    have hlt : Real.goldenConj < 0 := Real.goldenConj_neg
    have hgt : 0 < Real.goldenRatio := Real.goldenRatio_pos
    linarith
  apply hne
  simpa only [pow_one] using heq.trans heq₀.symm

end MetaMathlibExt.KFibonacciLagrangeInversionCompleteTest
