/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FixedPointsKPermutationsComplete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathlibExtTest.Combinatorics.Enumerative.FixedPointsKPermutationsComplete

open Filter MetaMathlibExt Polynomial Topology

-- Positive nonzero test for `sum_kPermFixedPointCount`: `c(4, 2) = 11`.
example : ∑ j ∈ Finset.range 3, kPermFixedPointCount 4 2 j = 11 := by
  rw [sum_kPermFixedPointCount]
  decide

-- Positive nonzero test for `sum_mul_kPermFixedPointCount`: `4 * c(3, 1) = 8`.
example : ∑ j ∈ Finset.range 3, j * kPermFixedPointCount 4 2 j = 8 := by
  rw [sum_mul_kPermFixedPointCount (by decide)]
  decide

-- Positive nonzero test for `kPermFixedPointCount_unimodal`: for `n = 4, k = 2`, the counts
-- satisfy unimodality and have nonzero total `11`.
example : ∃ m ≤ 2, MonotoneOn (kPermFixedPointCount 4 2 ·) (Set.Icc 0 m) ∧
    AntitoneOn (kPermFixedPointCount 4 2 ·) (Set.Icc m 2) ∧
    (∀ i ≤ 2, kPermFixedPointCount 4 2 i = kPermFixedPointCount 4 2 m →
      i = m ∨ i = m + 1) ∧
    0 < kPermFixedPointCount 4 2 m := by
  obtain ⟨m, hm, hmono, hanti, huniq⟩ :=
    kPermFixedPointCount_unimodal (n := 4) (k := 2) (by decide)
  refine ⟨m, hm, hmono, hanti, huniq, ?_⟩
  by_contra h0
  have hzero : kPermFixedPointCount 4 2 m = 0 := Nat.eq_zero_of_not_pos h0
  have hall : ∀ j ∈ Finset.range 3, kPermFixedPointCount 4 2 j = 0 := by
    intro j hj
    have hj2 : j ≤ 2 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rcases le_total j m with hjm | hmj
    · exact Nat.eq_zero_of_le_zero
        (hzero ▸ hmono ⟨Nat.zero_le _, hjm⟩ ⟨Nat.zero_le _, le_rfl⟩ hjm)
    · exact Nat.eq_zero_of_le_zero (hzero ▸ hanti ⟨le_rfl, hm⟩ ⟨hmj, hj2⟩ hmj)
  have hsum := sum_kPermFixedPointCount 4 2
  rw [Finset.sum_eq_zero hall] at hsum
  exact absurd hsum (by decide)

-- Positive nonzero test for `coeff_tendsto_gaussian_cdf_of_neg_real_roots`:
-- Apply to `Q n = (X + 1) ^ (n + 1)` (roots all `-1 ≤ 0`, `μ n = (n + 1) / 2`,
-- `σ2 n = (n + 1) / 4 → ∞`), recovering the De Moivre–Laplace CLT for binomial coefficients.
example (x : ℝ) :
    let Q : ℕ → ℝ[X] := fun n => (X + C 1) ^ (n + 1)
    let μ : ℕ → ℝ := fun n => (Q n).derivative.eval 1 / (Q n).eval 1
    let σ2 : ℕ → ℝ := fun n =>
      (Q n).derivative.eval 1 / (Q n).eval 1 +
        (Q n).derivative.derivative.eval 1 / (Q n).eval 1 - μ n ^ 2
    Tendsto (fun n => (∑ j ∈ Finset.range ((Q n).natDegree + 1) with
        (((j : ℕ) : ℝ) - μ n) / Real.sqrt (σ2 n) ≤ x, (Q n).coeff j) / (Q n).eval 1)
      atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)) := by
  intro Q μ σ2
  have hsplit : ∀ n, (Q n).Splits := fun n => (Splits.X_add_C 1).pow (n + 1)
  have hnonpos : ∀ n, ∀ r ∈ (Q n).roots, r ≤ 0 := by
    intro n r hr
    rw [roots_pow, Multiset.mem_nsmul] at hr
    have hr' := hr.2
    rw [roots_X_add_C, Multiset.mem_singleton] at hr'
    linarith
  have hσ2_eq : ∀ n, σ2 n = ((n : ℝ) + 1) / 4 := by
    intro n
    have hQ1 : (Q n).eval 1 = (2 : ℝ) ^ (n + 1) := by
      simp only [Q, eval_pow, eval_add, eval_X, eval_C]
      norm_num
    have hd1 : (Q n).derivative = C ((n + 1 : ℕ) : ℝ) * (X + C 1) ^ n := by
      simp [Q, derivative_pow, derivative_X]
    have hd1_eval : (Q n).derivative.eval 1 = ((n : ℝ) + 1) * (2 : ℝ) ^ n := by
      rw [hd1]
      simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, Nat.cast_add, Nat.cast_one]
      norm_num
    have hd2 : (Q n).derivative.derivative =
        C ((n + 1 : ℕ) : ℝ) * (C (n : ℝ) * (X + C 1) ^ (n - 1)) := by
      rw [hd1, derivative_C_mul, derivative_pow]
      simp [derivative_X]
    have hμ_val : μ n = ((n : ℝ) + 1) / 2 := by
      simp only [μ, hd1_eval, hQ1, pow_succ]
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2n]
    have hd2_div : (Q n).derivative.derivative.eval 1 / (Q n).eval 1 =
        ((n : ℝ) + 1) * (n : ℝ) / 4 := by
      rcases n with _ | n
      · simp [hd2]
      · rw [hd2, hQ1]
        simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, Nat.add_sub_cancel,
          Nat.cast_add, Nat.cast_one]
        have h11 : (1 + 1 : ℝ) = 2 := by norm_num
        rw [h11, pow_succ, pow_succ]
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2n]
        norm_num
    change μ n + (Q n).derivative.derivative.eval 1 / (Q n).eval 1 - μ n ^ 2 = _
    rw [hμ_val, hd2_div]
    ring
  have hσ2_top : Tendsto σ2 atTop atTop := by
    have hfun : σ2 = fun n : ℕ => ((n : ℝ) + 1) / 4 := funext hσ2_eq
    rw [hfun]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
      (by norm_num : (0 : ℝ) < 4)
  exact coeff_tendsto_gaussian_cdf_of_neg_real_roots Q hsplit hnonpos hσ2_top x

-- Negative boundary test for `sum_mul_kPermFixedPointCount`: when `k = 0` (violating `1 ≤ k`)
-- and `n = 1`, the left-hand side is `0` while `n * c(n - 1, k - 1) = 1 * c(0, 0) = 1`.
example : ∑ j ∈ Finset.range (0 + 1), j * kPermFixedPointCount 1 0 j ≠
    1 * Nat.stirlingFirst (1 - 1) (0 - 1) := by
  simp

-- Negative boundary test for `kPermFixedPointCount_unimodal`: when `n = 0, k = 2` (violating
-- `k ≤ n`), all counts `a(0, 2, i)` vanish, so no `m ≤ 2` has at most two consecutive modes.
example : ¬ ∃ m ≤ 2, MonotoneOn (kPermFixedPointCount 0 2 ·) (Set.Icc 0 m) ∧
    AntitoneOn (kPermFixedPointCount 0 2 ·) (Set.Icc m 2) ∧
    ∀ i ≤ 2, kPermFixedPointCount 0 2 i = kPermFixedPointCount 0 2 m →
      i = m ∨ i = m + 1 := by
  rintro ⟨m, hm, -, -, huniq⟩
  have hzero : ∀ j ≤ 2, kPermFixedPointCount 0 2 j = 0 := by
    intro j hj
    have hsum := sum_kPermFixedPointCount 0 2
    have hstirl : Nat.stirlingFirst 0 2 = 0 := by decide
    rw [hstirl, Finset.sum_eq_zero_iff] at hsum
    exact hsum j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  by_cases hm0 : m = 0
  · subst hm0
    have h := huniq 2 (by decide) (by rw [hzero 2 (by decide), hzero 0 (by decide)])
    omega
  · have h := huniq 0 (by decide) (by rw [hzero 0 (by decide), hzero m hm])
    omega

end MathlibExtTest.Combinatorics.Enumerative.FixedPointsKPermutationsComplete
