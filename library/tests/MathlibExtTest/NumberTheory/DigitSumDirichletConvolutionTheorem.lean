/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DigitSumDirichletConvolutionTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for `MetaMathlibExt.digitSum_reciprocal_sums_eq`

Positive nonzero evaluations at `(q = 2, x = 3)` and `(q = 3, x = 2)`, plus a negative boundary
test showing the formula fails when `2 ≤ q` is dropped (`q = 1, x = 2`).
-/

namespace MetaMathlibExt.Test

open Real

/-- Positive nonzero test for `digitSum_reciprocal_sums_eq` at `q = 2, x = 3`. -/
example :
    ((2 : ℝ) - 1) * log 3 ^ 2 / (4 * log 2) + ((2 : ℝ) - 1) * log 3 / (2 * log 2) +
        trollopeDelangeFluctuation 2 (log 3 / log 2) + digitSumFluctuationIntegral 2 3 +
        digitSumRemainder 2 3 / 3 + digitSumRemainderIntegral 2 3 = 13 / 6 ∧
      ((2 : ℝ) - 1) * log 3 ^ 3 / (6 * log 2) + ((2 : ℝ) - 1) * log 3 ^ 2 / (4 * log 2) +
        log 3 * trollopeDelangeFluctuation 2 (log 3 / log 2) +
        (log 3 - 1) * digitSumFluctuationIntegral 2 3 -
        digitSumFluctuationDoubleIntegral 2 3 + digitSumRemainder 2 3 * log 3 / 3 +
        (log 3 - 1) * digitSumRemainderIntegral 2 3 - digitSumRemainderDoubleIntegral 2 3 =
        log 2 / 2 + 2 * log 3 / 3 := by
  have h := MetaMathlibExt.digitSum_reciprocal_sums_eq 2 (by norm_num) 3 (by norm_num)
  have hfl : ⌊(3 : ℝ)⌋₊ = 3 := by norm_num
  rw [hfl] at h
  have h1 : ∑ n ∈ Finset.Icc 1 3, ((Nat.digits 2 n).sum : ℝ) / n = 13 / 6 := by
    norm_num [Finset.sum_Icc_succ_top]
  have h2 : ∑ n ∈ Finset.Icc 1 3, ((Nat.digits 2 n).sum : ℝ) * log n / n =
      log 2 / 2 + 2 * log 3 / 3 := by
    norm_num [Finset.sum_Icc_succ_top]
  exact ⟨h.1.symm.trans h1, h.2.symm.trans h2⟩

/-- Positive nonzero test for `digitSum_reciprocal_sums_eq` at `q = 3, x = 2`. -/
example :
    ((3 : ℝ) - 1) * log 2 ^ 2 / (4 * log 3) + ((3 : ℝ) - 1) * log 2 / (2 * log 3) +
        trollopeDelangeFluctuation 3 (log 2 / log 3) + digitSumFluctuationIntegral 3 2 +
        digitSumRemainder 3 2 / 2 + digitSumRemainderIntegral 3 2 = 2 ∧
      ((3 : ℝ) - 1) * log 2 ^ 3 / (6 * log 3) + ((3 : ℝ) - 1) * log 2 ^ 2 / (4 * log 3) +
        log 2 * trollopeDelangeFluctuation 3 (log 2 / log 3) +
        (log 2 - 1) * digitSumFluctuationIntegral 3 2 -
        digitSumFluctuationDoubleIntegral 3 2 + digitSumRemainder 3 2 * log 2 / 2 +
        (log 2 - 1) * digitSumRemainderIntegral 3 2 - digitSumRemainderDoubleIntegral 3 2 =
        log 2 := by
  have h := MetaMathlibExt.digitSum_reciprocal_sums_eq 3 (by norm_num) 2 (by norm_num)
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hfl] at h
  have h1 : ∑ n ∈ Finset.Icc 1 2, ((Nat.digits 3 n).sum : ℝ) / n = 2 := by
    norm_num [Finset.sum_Icc_succ_top]
  have h2 : ∑ n ∈ Finset.Icc 1 2, ((Nat.digits 3 n).sum : ℝ) * log n / n = log 2 := by
    norm_num [Finset.sum_Icc_succ_top]
  exact ⟨h.1.symm.trans h1, h.2.symm.trans h2⟩

/-- Negative boundary test: dropping `2 ≤ q` (`q = 1, x = 2`, while `1 ≤ 2` holds) breaks the
first exact formula because `LHS = 2` whereas `RHS = 2 - log 2`. -/
example :
    ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊, ((Nat.digits 1 n).sum : ℝ) / n ≠
      ((1 : ℝ) - 1) * log 2 ^ 2 / (4 * log 1) + ((1 : ℝ) - 1) * log 2 / (2 * log 1) +
        trollopeDelangeFluctuation 1 (log 2 / log 1) + digitSumFluctuationIntegral 1 2 +
        digitSumRemainder 1 2 / 2 + digitSumRemainderIntegral 1 2 := by
  have hg : ∀ t : ℝ, trollopeDelangeIntegral 1 t = 0 := by
    intro t
    simp [trollopeDelangeIntegral]
  have hh : ∀ t : ℝ, trollopeDelangeSeries 1 t = 0 := by
    intro t
    simp [trollopeDelangeSeries, hg]
  have hF : ∀ t : ℝ, trollopeDelangeFluctuation 1 t = 0 := by
    intro t
    simp [trollopeDelangeFluctuation, hh]
  have hG : digitSumFluctuationIntegral 1 2 = 0 := by
    simp [digitSumFluctuationIntegral, hF]
  have hJ2 : digitSumRemainder 1 2 = 2 := by
    simp [digitSumRemainder, hh]
  have hK : digitSumRemainderIntegral 1 2 = 1 - log 2 := by
    unfold digitSumRemainderIntegral
    have hcongr : ∫ u in (1 : ℝ)..2, digitSumRemainder 1 u / u ^ 2 =
        ∫ u in (1 : ℝ)..2, (2 * (u ^ 2)⁻¹ - u⁻¹) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun u hu => ?_
      have hfl : ⌊u⌋₊ = 1 :=
        (Nat.floor_eq_iff (by linarith [hu.1])).2 ⟨by simpa using hu.1.le, by norm_num; exact hu.2⟩
      have hu0 : u ≠ 0 := by linarith [hu.1]
      simp [digitSumRemainder, hh, hfl]
      field_simp
      ring
    rw [hcongr]
    have hinv_cont : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc 1 2) :=
      continuousOn_inv₀.mono fun u hu => by
        rw [Set.uIcc_of_le (by norm_num)] at hu; exact ne_of_gt (by linarith [hu.1])
    have hint1 : IntervalIntegrable (fun u : ℝ => 2 * (u ^ 2)⁻¹) MeasureTheory.volume 1 2 := by
      have hsq : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.uIcc 1 2) :=
        (hinv_cont.pow 2).congr fun u _ => by simp [inv_pow]
      exact (continuousOn_const.mul hsq).intervalIntegrable
    have hint2 : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume 1 2 :=
      hinv_cont.intervalIntegrable
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by norm_num) (by norm_num)]
    have hpow : ∫ u in (1 : ℝ)..2, (u ^ 2)⁻¹ = 1 / 2 := by
      have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) 2,
          HasDerivAt (fun t : ℝ => -t⁻¹) ((u ^ 2)⁻¹) u := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num)] at hu
        simpa [Pi.neg_def] using (hasDerivAt_inv (show u ≠ 0 by linarith [hu.1])).neg
      have hsq : ContinuousOn (fun u : ℝ => (u ^ 2)⁻¹) (Set.uIcc 1 2) :=
        (hinv_cont.pow 2).congr fun u _ => by simp [inv_pow]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsq.intervalIntegrable]
      norm_num
    rw [hpow]
    norm_num
  have hlhs : ∑ n ∈ Finset.Icc 1 ⌊(2 : ℝ)⌋₊, ((Nat.digits 1 n).sum : ℝ) / n = 2 := by
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl]
    norm_num [Finset.sum_Icc_succ_top]
  rw [hlhs, hF, hG, hJ2, hK]
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  intro heq
  simp only [sub_self, zero_mul, zero_div, zero_add] at heq
  linarith

end MetaMathlibExt.Test
