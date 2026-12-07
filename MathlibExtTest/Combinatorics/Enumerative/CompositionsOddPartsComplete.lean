/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsComplete

/-! # Tests for `MathlibExt.Combinatorics.Enumerative.CompositionsOddPartsComplete` -/

namespace MathlibExtTest.CompositionsOddPartsComplete

open MetaMathlibExt

-- Positive test for `cyclicCompositionCountMod_eq_sum_logSeriesMod` (nonzero count `d(ℕ; 4) = 5`).
example :
    (∑ k ∈ (4 : ℕ).divisors,
        ∑ s ∈ (Finset.range 1).filter (fun s => k * s % 1 = 0),
          ((Nat.totient k : ℚ) / k) *
            PowerSeries.coeff (4 / k)
              ((logSeriesMod 1 s).subst (partSeries (setMultiplicity Set.univ)))) = 5 := by
  have h := cyclicCompositionCountMod_eq_sum_logSeriesMod Set.univ (m := 1) (q := 0) (by decide) 4
  rw [cyclicCompositionCountMod_univ_one_zero_four] at h
  exact_mod_cast h.symm

-- Positive test for `cyclicCompositionCountMod_two_eq_sum` (`d(ℕ, 2, 0; 4) = 3` and
-- `d(ℕ, 2, 1; 4) = 2`, both nonzero).
example :
    ((1 / 2 : ℚ) * ∑ k ∈ (4 : ℕ).divisors, ((Nat.totient k : ℚ) / k) *
        (2 * PowerSeries.coeff (4 / k)
          ((logSeriesMod 2 0).subst (partSeries (setMultiplicity Set.univ))))
      + (1 / 2 : ℚ) * ∑ k ∈ (4 : ℕ).divisors.filter Even, ((Nat.totient k : ℚ) / k) *
        (2 * PowerSeries.coeff (4 / k)
          ((logSeriesMod 2 1).subst (partSeries (setMultiplicity Set.univ)))) = 3) ∧
    ((1 / 2 : ℚ) * ∑ k ∈ (4 : ℕ).divisors.filter Odd, ((Nat.totient k : ℚ) / k) *
        (2 * PowerSeries.coeff (4 / k)
          ((logSeriesMod 2 1).subst (partSeries (setMultiplicity Set.univ)))) = 2) := by
  obtain ⟨h0, h1⟩ := cyclicCompositionCountMod_two_eq_sum Set.univ 4
  have hc0 : cyclicCompositionCountMod (setMultiplicity Set.univ) 2 0 4 = 3 := by decide
  have hc1 : cyclicCompositionCountMod (setMultiplicity Set.univ) 2 1 4 = 2 := by decide
  rw [hc0] at h0
  rw [hc1] at h1
  exact ⟨by exact_mod_cast h0.symm, by exact_mod_cast h1.symm⟩

-- Positive test for `compositionCountMod_odd_eq` (`b(O, 2, 0; 4) = 3` and `c(O, 2, 0; 4) = 5`,
-- both nonzero, exercising both the polynomial roots-of-unity and `finsum` binomial formulas).
example :
    ((1 / (2 : ℕ) : ℂ) * ∑ k ∈ Finset.range 2,
        Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) ^ ((k : ℤ) * (1 - (0 : ℤ))) *
          Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) ^ k)
            (generalizedFibonacciPolynomial 0 1 Polynomial.X 1 4) = 3) ∧
    (∑ᶠ k ∈ compositionHalfIndexSet 2 4 0, (4 - k - 1).choose k = 3) ∧
    (-(1 + (-1) ^ 4) * (0 : ℂ) ^ 0 + (1 / (2 : ℕ) : ℂ) * ∑ k ∈ Finset.range 2,
        Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) ^ (-((k : ℤ) * (0 : ℕ))) *
          Polynomial.aeval (Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) ^ k)
            (generalizedFibonacciPolynomial 2 Polynomial.X Polynomial.X 1 4) = 5) ∧
    (∑ᶠ k ∈ compositionHalfIndexSet 2 4 0, ((4 : ℚ) / (4 - k : ℕ)) * ((4 - k).choose k : ℚ) =
      5) := by
  obtain ⟨⟨hlinC, hlinN⟩, ⟨hcircC, hcircQ⟩⟩ :=
    compositionCountMod_odd_eq (m := 2) (q := 0) (n := 4) (by decide) (by decide)
  have hb : compositionCountMod (setMultiplicity {a | Odd a}) 2 0 4 = 3 := by decide
  have hc : circularCompositionCountMod (setMultiplicity {a | Odd a}) 2 0 4 = 5 :=
    circularCompositionCountMod_odd_two_zero_four
  rw [hb] at hlinC hlinN
  rw [hc] at hcircC hcircQ
  refine ⟨by exact_mod_cast hlinC.symm, hlinN.symm, by exact_mod_cast hcircC.symm,
    by exact_mod_cast hcircQ.symm⟩

-- Positive test for `compositionCountMod_id_eq` (`b(ℕ_[ν], 2, 1; 2) = 2` and
-- `c(ℕ_[ν], 2, 1; 2) = 4`, both nonzero).
example :
    (compositionCountMod (setMultiplicity {a | Odd a}) (2 * 2) (2 * 1) (2 * 2) = 2) ∧
    (∑ᶠ k ∈ compositionIndexSet 2 2 1, (2 * 2 - k - 1).choose k = 2) ∧
    (circularCompositionCountMod (setMultiplicity {a | Odd a}) (2 * 2) (2 * 1) (2 * 2) = 4) ∧
    (∑ᶠ k ∈ compositionIndexSet 2 2 1,
        ((2 * 2 : ℚ) / (2 * 2 - k : ℕ)) * ((2 * 2 - k).choose k : ℚ) = 4) := by
  obtain ⟨⟨hlinO, hlinS⟩, ⟨hcircO, hcircS⟩⟩ :=
    compositionCountMod_id_eq (m := 2) (q := 1) (n := 2) (by decide) (by decide)
  have hb : compositionCountMod id 2 1 2 = 2 := by decide
  have hc : circularCompositionCountMod id 2 1 2 = 4 := by decide
  rw [hb] at hlinO hlinS
  rw [hc] at hcircO hcircS
  refine ⟨hlinO.symm, hlinS.symm, hcircO.symm, by exact_mod_cast hcircS.symm⟩

-- Positive test for `cyclicCompositionCount_dual_defect_eq` at `n = 3` (odd) and `n = 2` (even):
-- for `n = 3`, `n_O = 3`, `2 d(O; 6) - d(ℕ_[ν]; 3) = d(O; 3) = 2 = (1/3)(φ(1) L_3 + φ(3) L_1)`.
example :
    (2 * cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 6
        - cyclicCompositionCountMod id 1 0 3 : ℤ) = 2 ∧
    (1 / (3 / 2 ^ (3 : ℕ).factorization 2 : ℕ) : ℚ) *
        ∑ k ∈ (3 / 2 ^ (3 : ℕ).factorization 2).divisors,
          (Nat.totient k : ℚ) * lucasNumber ((3 / 2 ^ (3 : ℕ).factorization 2) / k) = 2 := by
  obtain ⟨h1, h2⟩ := cyclicCompositionCount_dual_defect_eq (n := 3) (by decide)
  have hfac : (3 : ℕ).factorization 2 = 0 := by
    rw [Nat.factorization_eq_zero_of_not_dvd (by decide)]
  have hd3 : cyclicCompositionCountMod (setMultiplicity {a | Odd a}) 1 0 3 = 2 := by decide
  rw [hfac, pow_zero, Nat.div_one, hd3] at h1 h2
  exact ⟨h1, by rw [hfac, pow_zero, Nat.div_one]; exact_mod_cast h2.symm⟩

-- Negative boundary test 1: in `cyclicCompositionCountMod_eq_sum_logSeriesMod`, the hypothesis
-- `hq : q < m` is necessary. At `m = 2, q = 2, n = 2`, the LHS is `1` (`1 + 1` has `2` parts)
-- while the RHS filter `k * s % 2 = 2` is empty, giving `0 ≠ 1`.
example :
    (cyclicCompositionCountMod (setMultiplicity Set.univ) 2 2 2 : ℚ) ≠
      ∑ k ∈ (2 : ℕ).divisors, ∑ s ∈ (Finset.range 2).filter (fun s => k * s % 2 = 2),
        ((Nat.totient k : ℚ) / k) *
          PowerSeries.coeff (2 / k)
            ((logSeriesMod 2 s).subst (partSeries (setMultiplicity Set.univ))) := by
  have hlhs : cyclicCompositionCountMod (setMultiplicity Set.univ) 2 2 2 = 1 := by decide
  have hempty (k : ℕ) : (Finset.range 2).filter (fun s => k * s % 2 = 2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s _
    omega
  simp [hlhs, hempty]

-- Negative boundary test 2: in `compositionCountMod_odd_eq` and `compositionCountMod_id_eq`,
-- the hypothesis `hn : 0 < n` is necessary. At `n = 0, m = 2, q = 0` (`q < m` holds), the empty
-- composition gives `b(O, 2, 0; 0) = 1` and `b(ℕ_[ν], 2, 0; 0) = 1`, whereas both index sets
-- `S(2, 0, 0)` and `T(2, 0, 0)` are empty, so both binomial sums are `0 ≠ 1`.
example :
    compositionCountMod (setMultiplicity {a | Odd a}) 2 0 0 ≠
      ∑ᶠ k ∈ compositionHalfIndexSet 2 0 0, (0 - k - 1).choose k ∧
    compositionCountMod id 2 0 0 ≠
      ∑ᶠ k ∈ compositionIndexSet 2 0 0, (2 * 0 - k - 1).choose k := by
  have h1 : compositionCountMod (setMultiplicity {a | Odd a}) 2 0 0 = 1 := by decide
  have h2 : compositionCountMod id 2 0 0 = 1 := by decide
  rw [h1, h2, compositionHalfIndexSet_zero, compositionIndexSet_zero]
  simp

end MathlibExtTest.CompositionsOddPartsComplete
