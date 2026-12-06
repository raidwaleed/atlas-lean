/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Combinatorics.Enumerative.ArndtCompositionsGeneratingFunctionsComplete

namespace MetaMathlibExt.ArndtCompositionsGeneratingFunctionsCompleteTest

open PowerSeries

-- Positive test for `arndtGF_eq_bivariateCountGF` (nonzero coefficient at `n = 6`, `m = 3`).
example :
    (PowerSeries.coeff 6 (arndtGF (fun _ => True))).coeff 3 =
      (PowerSeries.coeff 6 (bivariateCountGF (arndtCompositionCount (fun _ => True)))).coeff 3 := by
  rw [arndtGF_eq_bivariateCountGF]

-- Positive tests for the sample anti-palindromic counts.
example : antiPalindromicCompositionCount 6 3 = 8 :=
  antiPalindromicCompositionCount_six_three

example : reducedAntiPalindromicCompositionCount 6 3 = 4 :=
  reducedAntiPalindromicCompositionCount_six_three

example : antiPalindromicCompositionCount 6 4 = 4 ∧
    reducedAntiPalindromicCompositionCount 6 4 = 1 :=
  antiPalindromicCompositionCount_six_four

-- Positive nonzero test for `arndtCompositionCount_eq_alternating_sum_and_recurrence` (part 1):
-- at `n = 6, m = 3`, `a(6, 3) = 4` matches the alternating binomial sum.
example :
    (∑ ℓ ∈ Finset.range (6 - 3 - 3 / 2 + 1),
      Ring.choose ((3 : ℤ) + ℓ - 1) ℓ * Ring.choose ((6 : ℤ) - 3 - ℓ - 1) (6 - 3 - 3 / 2 - ℓ) *
        (-1) ^ (6 - 3 - 3 / 2 - ℓ)) = 4 := by
  have h := arndtCompositionCount_eq_alternating_sum_and_recurrence.1 6 3
  simp only [show 3 + 3 / 2 ≤ 6 by decide, ↓reduceIte, arndtCompositionCount_six_three] at h
  exact h.symm

-- Positive nonzero test for `arndtCompositionCount_eq_alternating_sum_and_recurrence` (part 2):
-- at `n = 6, m = 3`, `a(6, 3) = 4` satisfies the bivariate recurrence.
example :
    (arndtCompositionCount (fun _ => True) 5 3 : ℤ) +
        arndtCompositionCount (fun _ => True) 4 3 -
          arndtCompositionCount (fun _ => True) 3 3 +
            arndtCompositionCount (fun _ => True) 3 1 = 4 := by
  have h := arndtCompositionCount_eq_alternating_sum_and_recurrence.2 6 3 (by decide) (by decide)
  rw [arndtCompositionCount_six_three] at h
  exact h.symm

-- Genuine negative boundary test for `arndtCompositionCount_eq_alternating_sum_and_recurrence`:
-- when `2 ≤ m` holds (`m = 2`) but `3 ≤ n` fails (`n = 2`), the recurrence formula fails (`0 ≠ 1`).
example :
    (arndtCompositionCount (fun _ => True) 2 2 : ℤ) ≠
      arndtCompositionCount (fun _ => True) (2 - 1) 2 +
        arndtCompositionCount (fun _ => True) (2 - 2) 2 -
          arndtCompositionCount (fun _ => True) (2 - 3) 2 +
            arndtCompositionCount (fun _ => True) (2 - 3) (2 - 2) := by
  decide

-- Genuine negative boundary test for `arndtCompositionCount_eq_alternating_sum_and_recurrence`:
-- when `3 ≤ n` holds (`n = 3`) but `2 ≤ m` fails (`m = 1`), the recurrence formula fails (`1 ≠ 3`).
example :
    (arndtCompositionCount (fun _ => True) 3 1 : ℤ) ≠
      arndtCompositionCount (fun _ => True) (3 - 1) 1 +
        arndtCompositionCount (fun _ => True) (3 - 2) 1 -
          arndtCompositionCount (fun _ => True) (3 - 3) 1 +
            arndtCompositionCount (fun _ => True) (3 - 3) (1 - 2) := by
  decide

-- Positive nonzero test for `arndtCompositionCount_holonomic_recurrence`:
-- at `n = 4, m = 3`, `a(6, 3) = 4, a(5, 3) = 2, a(4, 3) = 1` are all nonzero and satisfy
-- `-2 * 4 + 2 * 2 + 4 * 1 = 0`.
example :
    ((3 : ℤ) - 4 - 2 + (3 / 2 : ℕ)) * arndtCompositionCount (fun _ => True) 6 3 +
        ((3 : ℤ) - (3 / 2 : ℕ)) * arndtCompositionCount (fun _ => True) 5 3 +
          (4 : ℤ) * arndtCompositionCount (fun _ => True) 4 3 = 0 :=
  arndtCompositionCount_holonomic_recurrence 4 3

-- Positive test for `arndtComposition_expected_parts_isEquivalent`:
-- the normalized expected number of parts tends to `1` as `n → ∞`.
example :
    Filter.Tendsto
      (fun n : ℕ =>
        ((∑ m ∈ Finset.range (n + 1), (m * arndtCompositionCount (fun _ => True) n m : ℝ)) /
          (Nat.fib n : ℝ)) / ((3 / Real.sqrt 5 - 1) * n))
      Filter.atTop (nhds 1) := by
  have h := arndtComposition_expected_parts_isEquivalent
  have hnz : ∀ᶠ n : ℕ in Filter.atTop, (3 / Real.sqrt 5 - 1) * (n : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsq5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hs : 0 < Real.sqrt 5 := by positivity
    have hc : 0 < 3 / Real.sqrt 5 - 1 := by
      rw [sub_pos, one_lt_div hs]
      exact hsq5
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact (Asymptotics.isEquivalent_iff_tendsto_one hnz).mp h

-- Positive nonzero test for `bivariateCountGF_kArndt_nonneg`:
-- at `k = 1`, the `x^3` coefficient of the product equals `1 - y ≠ 0`.
example :
    PowerSeries.coeff 3 (bivariateCountGF (kArndtCompositionCount (1 : ℕ)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 -
          PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ (3 + 1))) = 1 - Polynomial.X := by
  rw [bivariateCountGF_kArndt_nonneg 1]
  have h : (1 - PowerSeries.X ^ 2 : PowerSeries (Polynomial ℤ)) *
      (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) =
      1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 1 -
          PowerSeries.C Polynomial.X * PowerSeries.X ^ 3 := by
    ring
  rw [h]
  simp [coeff_one, coeff_X, coeff_X_pow]

-- Positive nonzero test for `bivariateCountGF_kArndt_neg`:
-- at `k' = 1` (`k = -1`), the `x^3` coefficient of the product equals `1 - y ≠ 0`.
example :
    PowerSeries.coeff 3 (bivariateCountGF (kArndtCompositionCount (-((1 : ℕ) : ℤ))) *
        (1 - PowerSeries.X - PowerSeries.C (1 + Polynomial.X ^ 2) * PowerSeries.X ^ 2 +
          PowerSeries.C (1 - Polynomial.X ^ 2) * PowerSeries.X ^ 3 +
            PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ (2 + 1))) = 1 - Polynomial.X := by
  rw [bivariateCountGF_kArndt_neg 1 (by decide)]
  have h : (1 - PowerSeries.X ^ 2 : PowerSeries (Polynomial ℤ)) *
      (1 - PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) =
      1 - PowerSeries.X ^ 1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        PowerSeries.C Polynomial.X * PowerSeries.X ^ 1 -
          PowerSeries.C Polynomial.X * PowerSeries.X ^ 3 := by
    ring
  rw [h]
  simp [coeff_one, coeff_X, coeff_X_pow]

end MetaMathlibExt.ArndtCompositionsGeneratingFunctionsCompleteTest
