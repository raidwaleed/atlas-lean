/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionComplete

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.IndexFactorizationMultisectionComplete

/-- Nonzero positive test for `tprod_qPochhammer_threeAdic_parametric` at `q = 1 / 2`, `p = 2`. -/
theorem tprod_qPochhammer_threeAdic_parametric_half_two :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ 3 ^ j * ((1 / 2 : ℝ) ^ 3 ^ (j + 1)) ^ k))
        * (∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ (2 * 3 ^ j) * ((1 / 2 : ℝ) ^ 3 ^ (j + 1)) ^ k))
        / (∏' k : ℕ, (1 - (1 / 2 : ℝ) ^ 3 ^ (j + 1) * ((1 / 2 : ℝ) ^ 3 ^ (j + 1)) ^ k))
            ^ ((2 : ℝ) - 1)) ^ ((2 : ℝ) ^ j)
      = ∏' k : ℕ, (1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
  tprod_qPochhammer_threeAdic_parametric (1 / 2) 2 (by norm_num) (by norm_num)

/-- Nonzero positive test for `eta_mul_LSeries_iff_lambert` with `a = δ₁` and `b_n = (-1)^(n+1)`. -/
theorem eta_mul_LSeries_iff_lambert_indicator_one :
    ∀ x : ℝ, 0 < x → x < 1 →
      ∑' n : ℕ, (if n + 1 = 1 then (1 : ℂ) else 0) * (x : ℂ) ^ (n + 1) / (1 + (x : ℂ) ^ (n + 1)) =
        ∑' n : ℕ, (-1 : ℂ) ^ (n + 1 + 1) * (x : ℂ) ^ (n + 1) := by
  refine (eta_mul_LSeries_iff_lambert (fun n => if n = 1 then (1 : ℂ) else 0)
    (fun n => (-1 : ℂ) ^ (n + 1)) 1 0 ?_ ?_).mp ?_
  · intro n _
    split_ifs <;> simp
  · intro n _
    simp
  · intro s _
    have hL1 : LSeries (fun n => if n = 1 then (1 : ℂ) else 0) s = 1 := by
      rw [LSeries, tsum_eq_single 1]
      · simp [LSeries.term]
      · intro n hn
        simp [LSeries.term, hn]
    rw [hL1, mul_one]

/-- Nonzero positive test for `gammaQuadraticRatio_eq_tprod_twoAdic` at `(a, b, z) = (1, 3, 1)`. -/
theorem gammaQuadraticRatio_eq_tprod_twoAdic_one_three_one :
    gammaQuadraticRatio 1 3 1
      = ∏' j : ℕ, gammaQuadraticRatio (1 / 2 ^ (j + 1) - 1 / 2)
          (1 / 4 - 1 / 2 ^ (j + 1) + 3 / 2 ^ (2 * j + 2)) (1 / 2 ^ (2 * j + 2)) := by
  refine gammaQuadraticRatio_eq_tprod_twoAdic 1 3 1 ?_ ?_
  · intro m _
    have hR : ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 3) ≠ 0 := by nlinarith
    exact_mod_cast hR
  · intro m _
    have hR : ((m : ℝ) ^ 2 + 2 * (m : ℝ) + 3 - 1) ≠ 0 := by nlinarith
    exact_mod_cast hR

/-- Negative boundary test for `gammaQuadraticRatio_eq_tprod_twoAdic`: dropping `hb` at
`(a, b, z) = (0, 0, -1)` satisfies `hz` for every `m : ℤ`, yet the LHS vanishes while the RHS
equals `Γ(1)^2 / (Γ(1 - I) * Γ(1 + I)) ≠ 0`. -/
theorem gammaQuadraticRatio_eq_tprod_twoAdic_boundary_b_zero :
    (∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) →
      (m : ℂ) ^ 2 + 2 * (0 : ℂ) * m + 0 - (-1 : ℂ) ≠ 0) ∧
    gammaQuadraticRatio 0 0 (-1)
      ≠ ∏' j : ℕ, gammaQuadraticRatio ((0 : ℂ) / 2 ^ (j + 1) - 1 / 2)
          (1 / 4 - (0 : ℂ) / 2 ^ (j + 1) + 0 / 2 ^ (2 * j + 2)) ((-1 : ℂ) / 2 ^ (2 * j + 2)) := by
  constructor
  · intro m _
    have hR : ((m : ℝ) ^ 2 + 1) ≠ 0 := by nlinarith
    have hC : ((m : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast hR
    simpa [sub_neg_eq_add] using hC
  · have hLHS : gammaQuadraticRatio 0 0 (-1) = 0 := by
      simp [gammaQuadraticRatio]
    have hRHS_eq :
        (∏' j : ℕ, gammaQuadraticRatio ((0 : ℂ) / 2 ^ (j + 1) - 1 / 2)
            (1 / 4 - (0 : ℂ) / 2 ^ (j + 1) + 0 / 2 ^ (2 * j + 2))
            ((-1 : ℂ) / 2 ^ (2 * j + 2))) =
          Complex.Gamma (0 + 1) ^ 2 /
            (Complex.Gamma (0 + 1 - Complex.I * 1) * Complex.Gamma (0 + 1 + Complex.I * 1)) := by
      rw [gamma_ratio_eq_tprod_twoAdic 0 1 (fun n h => by
        have hR : (0 : ℝ) = -((n : ℝ) + 1) := by exact_mod_cast h
        linarith)]
      refine tprod_congr fun j => ?_
      simp only [zero_div, zero_sub, sub_zero, add_zero, zero_add]
      set r : ℂ := Complex.I / 2 ^ (j + 1)
      have hr2 : r ^ 2 = -1 / 2 ^ (2 * j + 2) := by
        simp only [r, div_pow, Complex.I_sq]
        congr 1
        rw [show (2 : ℂ) ^ (2 * j + 2) = ((2 : ℂ) ^ (j + 1)) ^ 2 by
          rw [← pow_mul]; congr 1; omega]
      have hsq : ((-1 / 2 : ℂ) ^ 2 - 1 / 4 + -1 / 2 ^ (2 * j + 2)) ^ (1 / 2 : ℂ) = r ∨
          ((-1 / 2 : ℂ) ^ 2 - 1 / 4 + -1 / 2 ^ (2 * j + 2)) ^ (1 / 2 : ℂ) = -r := by
        apply sq_eq_sq_iff_eq_or_eq_neg.mp
        have hw : ((-1 / 2 : ℂ) ^ 2 - 1 / 4 + -1 / 2 ^ (2 * j + 2)) ≠ 0 := by
          rw [show (-1 / 2 : ℂ) ^ 2 - 1 / 4 + -1 / 2 ^ (2 * j + 2) = -1 / 2 ^ (2 * j + 2) by ring]
          exact div_ne_zero (by norm_num) (pow_ne_zero _ two_ne_zero)
        rw [Complex.cpow_def_of_ne_zero hw, sq, ← Complex.exp_add,
          show Complex.log _ * (1 / 2) + Complex.log _ * (1 / 2) = Complex.log _ by ring,
          Complex.exp_log hw, hr2]
        ring
      have hprod_den : (-1 / 2 - r) * (-1 / 2 + r) = 1 / 4 - -1 / 2 ^ (2 * j + 2) := by
        linear_combination -hr2
      have hre_r : r.re = 0 := by
        have hcast : r = Complex.I * ((((2 : ℝ) ^ (j + 1))⁻¹ : ℝ) : ℂ) := by
          dsimp only [r]; rw [div_eq_mul_inv]; push_cast; rfl
        rw [hcast, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
        ring
      have hne_l : (-1 / 2 : ℂ) - r ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp [hre_r] at hre
      have hne_r : (-1 / 2 : ℂ) + r ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp [hre_r] at hre
      have hGnum : Complex.Gamma (1 / 2 : ℂ) ^ 2 =
          (1 / 4 : ℂ) * (Complex.Gamma (-1 / 2) * Complex.Gamma (-1 / 2)) := by
        have h1 : Complex.Gamma (1 / 2 : ℂ) = (-1 / 2 : ℂ) * Complex.Gamma (-1 / 2) := by
          rw [show (1 / 2 : ℂ) = (-1 / 2 : ℂ) + 1 by ring,
            Complex.Gamma_add_one _ (by norm_num)]
        rw [h1]; ring
      have hGden : Complex.Gamma (1 / 2 - r) * Complex.Gamma (1 / 2 + r) =
          (1 / 4 - -1 / 2 ^ (2 * j + 2)) *
            (Complex.Gamma (-1 / 2 - r) * Complex.Gamma (-1 / 2 + r)) := by
        rw [show (1 / 2 : ℂ) - r = (-1 / 2 - r) + 1 by ring,
          show (1 / 2 : ℂ) + r = (-1 / 2 + r) + 1 by ring,
          Complex.Gamma_add_one _ hne_l, Complex.Gamma_add_one _ hne_r]
        linear_combination (Complex.Gamma (-1 / 2 - r) * Complex.Gamma (-1 / 2 + r)) * hprod_den
      have hsym : Complex.Gamma (-1 / 2 - ((-1 / 2 : ℂ) ^ 2 - 1 / 4 + -1 / 2 ^ (2 * j + 2)) ^
            (1 / 2 : ℂ)) *
          Complex.Gamma (-1 / 2 + ((-1 / 2 : ℂ) ^ 2 - 1 / 4 + -1 / 2 ^ (2 * j + 2)) ^
            (1 / 2 : ℂ)) =
          Complex.Gamma (-1 / 2 - r) * Complex.Gamma (-1 / 2 + r) := by
        rcases hsq with h | h
        · rw [h]
        · rw [h, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
      have h0sq : ((-1 / 2 : ℂ) ^ 2 - 1 / 4) ^ (1 / 2 : ℂ) = 0 := by norm_num
      simp only [gammaQuadraticRatio]
      rw [show -(1 / 2 : ℂ) = -1 / 2 by ring, h0sq, sub_zero, add_zero, hsym,
        show Complex.I * (1 / 2 ^ (j + 1)) = r by dsimp only [r]; ring,
        hGnum, hGden, div_mul_eq_mul_div, div_div]
    rw [hLHS, hRHS_eq]
    have hne_of_re_pos : ∀ {w : ℂ}, 0 < w.re → Complex.Gamma w ≠ 0 := by
      intro w hw
      refine Complex.Gamma_ne_zero fun m hm => ?_
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hnum : Complex.Gamma (0 + 1 : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (hne_of_re_pos (by norm_num))
    have hden : Complex.Gamma (0 + 1 - Complex.I * 1) * Complex.Gamma (0 + 1 + Complex.I * 1) ≠ 0 :=
      mul_ne_zero (hne_of_re_pos (by simp)) (hne_of_re_pos (by simp))
    exact (div_ne_zero hnum hden).symm

end MathlibExtTest.Combinatorics.Enumerative.IndexFactorizationMultisectionComplete
