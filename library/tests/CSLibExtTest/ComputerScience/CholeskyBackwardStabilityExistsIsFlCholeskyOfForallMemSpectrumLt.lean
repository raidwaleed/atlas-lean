/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.CholeskyBackwardStabilityExistsIsFlCholeskyOfForallMemSpectrumLt
import Mathlib.Data.Int.Log
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests for Demmel's condition for floating-point Cholesky factorization

A family of `2 × 2` matrices in `10`-bit arithmetic and one badly scaled member, a badly scaled
`3 × 3` matrix in `53`-bit arithmetic, the empty matrix, and a positive definite matrix on which
the factorization breaks down, so that the eigenvalue condition cannot be dropped.
-/

namespace CSLibExtTest.ComputerScience.CholeskyBackwardStabilityExistsIsFlCholeskyOfForallMemSpectrumLt

open Matrix Cslib.Algorithms.Lean.FloatingPoint
  Cslib.Algorithms.Lean.FloatingPoint.DotProductError
  Cslib.Algorithms.Lean.FloatingPoint.LUBackwardError
  Cslib.Algorithms.Lean.FloatingPoint.CholeskyBackwardError

/-- A real eigenvalue is a root of the characteristic determinant. -/
private theorem det_eq_zero_of_mem_spectrum {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ}
    (h : μ ∈ spectrum ℝ M) : (diagonal (fun _ => μ) - M).det = 0 := by
  rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    algebraMap_eq_diagonal] at h
  exact h

/-- An entry of a matrix scaled to unit diagonal. -/
private theorem scaled_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (diagonal (fun i => (√(A i i))⁻¹) * A * diagonal (fun i => (√(A i i))⁻¹)) i j =
      (√(A i i))⁻¹ * A i j * (√(A j j))⁻¹ := by
  rw [mul_diagonal, diagonal_mul]

/-- In `10`-bit arithmetic, for `a, b > 0` and `|r| < 506/509`, Cholesky factorization of
`!![a², r a b; r a b, b²]` succeeds: the matrix scaled to unit diagonal is `!![1, r; r, 1]`, with
eigenvalues `1 ± r`, and the threshold `2 γ₃ / (1 - γ₃)` is `3/509`. -/
theorem exists_isFlCholesky_two {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : |r| < 506 / 509) :
    ∃ R, IsFlCholesky 10 !![a ^ 2, r * a * b; r * a * b, b ^ 2] R := by
  obtain ⟨hr1, hr2⟩ := abs_lt.1 hr
  refine exists_isFlCholesky_of_forall_mem_spectrum_lt ?_ (by norm_num) fun μ hμ => ?_
  · refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hform : star x ⬝ᵥ (!![a ^ 2, r * a * b; r * a * b, b ^ 2] *ᵥ x) =
          (a * x 0 + r * b * x 1) ^ 2 + (1 - r ^ 2) * (b * x 1) ^ 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]
        ring
      have hr3 : 0 < 1 - r ^ 2 := by nlinarith
      rw [hform]
      rcases eq_or_ne (x 1) 0 with h1 | h1
      · have h0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i <;> simp [h0, h1])
        have : 0 < (a * x 0) ^ 2 := by positivity
        simpa [h1] using this
      · have : 0 < (b * x 1) ^ 2 := by positivity
        nlinarith [mul_pos hr3 this, sq_nonneg (a * x 0 + r * b * x 1)]
  · have hM : diagonal (fun i => (√(!![a ^ 2, r * a * b; r * a * b, b ^ 2] i i))⁻¹) *
        !![a ^ 2, r * a * b; r * a * b, b ^ 2] *
        diagonal (fun i => (√(!![a ^ 2, r * a * b; r * a * b, b ^ 2] i i))⁻¹) =
        !![1, r; r, 1] := by
      ext i j
      rw [scaled_apply]
      fin_cases i <;> fin_cases j <;> simp [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le] <;> field_simp
    rw [hM] at hμ
    have h := det_eq_zero_of_mem_spectrum hμ
    have hfac : (μ - 1 - r) * (μ - 1 + r) = 0 := by
      rw [← h, det_fin_two]
      simp
      ring
    have hthr : ((2 : ℕ) : ℝ) * gamma 10 (2 + 1) / (1 - gamma 10 (2 + 1)) = 3 / 509 := by
      norm_num [gamma]
    rw [hthr]
    rcases mul_eq_zero.1 hfac with h | h <;> linarith

/-- The condition is on the scaled matrix: `!![2^40, 2^19; 2^19, 1]` factors in `10`-bit
arithmetic, and its second pivot is positive. -/
example : ∃ R : Matrix (Fin 2) (Fin 2) ℝ, IsFlCholesky 10 !![2 ^ 40, 2 ^ 19; 2 ^ 19, 1] R ∧
    0 < fl 10 (1 - fl 10 (R 0 1 * R 0 1)) := by
  obtain ⟨R, hR⟩ := exists_isFlCholesky_two (a := 2 ^ 20) (b := 1) (r := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num [abs_of_pos])
  norm_num at hR
  refine ⟨R, by norm_num; exact hR, ?_⟩
  simpa [subDotFl, colSeq] using hR.pivot_pos 1

/-- In `53`-bit arithmetic, Cholesky factorization of the badly scaled matrix
`!![1, 5, 50; 5, 100, 500; 50, 500, 10000]` succeeds. Scaled to unit diagonal, the matrix has
every off-diagonal entry `1/2` and every real eigenvalue in `{1/2, 2}`. -/
example : ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
    IsFlCholesky 53 !![1, 5, 50; 5, 100, 500; 50, 500, 10000] R := by
  refine exists_isFlCholesky_of_forall_mem_spectrum_lt ?_ (by norm_num) fun μ hμ => ?_
  · refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have hform : star x ⬝ᵥ (!![1, 5, 50; 5, 100, 500; 50, 500, 10000] *ᵥ x) =
          ((x 0 + 10 * x 1 + 100 * x 2) ^ 2 + x 0 ^ 2 + 100 * x 1 ^ 2 +
            10000 * x 2 ^ 2) / 2 := by
        simp [dotProduct, mulVec, Fin.sum_univ_three]
        ring
      rw [hform]
      by_contra hneg
      have h0 : x 0 = 0 := by
        nlinarith [sq_nonneg (x 0 + 10 * x 1 + 100 * x 2), sq_nonneg (x 0), sq_nonneg (x 1),
          sq_nonneg (x 2)]
      have h1 : x 1 = 0 := by
        nlinarith [sq_nonneg (x 0 + 10 * x 1 + 100 * x 2), sq_nonneg (x 0), sq_nonneg (x 1),
          sq_nonneg (x 2)]
      have h2 : x 2 = 0 := by
        nlinarith [sq_nonneg (x 0 + 10 * x 1 + 100 * x 2), sq_nonneg (x 0), sq_nonneg (x 1),
          sq_nonneg (x 2)]
      exact hx (by ext i; fin_cases i <;> simp [h0, h1, h2])
  · have h100 : √(100 : ℝ) = 10 := by norm_num
    have h10000 : √(10000 : ℝ) = 100 := by norm_num
    have hM : diagonal (fun i => (√(!![1, 5, 50; 5, 100, 500; 50, 500, 10000] i i))⁻¹) *
        !![1, 5, 50; 5, 100, 500; 50, 500, 10000] *
        diagonal (fun i => (√(!![1, 5, 50; 5, 100, 500; 50, 500, 10000] i i))⁻¹) =
        !![1, 1 / 2, 1 / 2; 1 / 2, 1, 1 / 2; 1 / 2, 1 / 2, 1] := by
      ext i j
      rw [scaled_apply]
      fin_cases i <;> fin_cases j <;> norm_num [h100, h10000]
    rw [hM] at hμ
    have h := det_eq_zero_of_mem_spectrum hμ
    have hfac : (μ - 1 / 2) ^ 2 * (μ - 2) = 0 := by
      rw [← h, det_fin_three]
      simp
      ring
    have hthr : ((3 : ℕ) : ℝ) * gamma 53 (3 + 1) / (1 - gamma 53 (3 + 1)) < 1 / 2 := by
      norm_num [gamma]
    rcases mul_eq_zero.1 hfac with h | h
    · have := pow_eq_zero_iff (two_ne_zero) |>.1 h
      linarith
    · linarith

/-- The empty matrix has no eigenvalue to test, and its factor is empty. -/
example (A : Matrix (Fin 0) (Fin 0) ℝ) : ∃ R, IsFlCholesky 2 A R :=
  exists_isFlCholesky_of_forall_mem_spectrum_lt
    (PosDef.of_dotProduct_mulVec_pos (by ext i; exact i.elim0)
      fun x hx => absurd (Subsingleton.elim x 0) hx) (by norm_num)
    fun μ hμ => by simp [spectrum.of_subsingleton] at hμ

/-- `169/64` rounds up to `11/4` in `4`-bit arithmetic. -/
private theorem fl_four_bits : fl 4 (169 / 64 : ℝ) = 11 / 4 := by
  have hlog : Int.log 2 |(169 / 64 : ℝ)| = 1 := by
    rw [abs_of_pos (by norm_num), Int.log_of_one_le_right _ (by norm_num),
      show ⌊(169 / 64 : ℝ)⌋₊ = 2 from (Nat.floor_eq_iff (by norm_num)).2 (by norm_num)]
    exact_mod_cast (Nat.log_pow one_lt_two 1 : Nat.log 2 2 = 1)
  have hfloor : ⌊(169 / 16 : ℝ)⌋ = 10 := Int.floor_eq_iff.2 (by norm_num)
  have hrne : rne (169 / 16 : ℝ) = 11 := by
    norm_num [rne, hfloor]
  rw [fl, ulpExp, hlog]
  norm_num [hrne]

/-- Positive definiteness alone does not suffice, even with `(n + 1) u < 1/2`: the matrix
`!![1, 13/8; 13/8, 43/16]` is positive definite, and in `4`-bit arithmetic
the second pivot is `fl(43/16 - fl(169/64)) = fl(43/16 - 11/4) = -1/16`. -/
example : (!![1, 13 / 8; 13 / 8, 43 / 16] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    (((2 : ℕ) : ℝ) + 1) * 2 ^ (-((4 : ℕ) : ℤ)) < 1 / 2 ∧
    ¬ ∃ R, IsFlCholesky 4 (!![1, 13 / 8; 13 / 8, 43 / 16] : Matrix (Fin 2) (Fin 2) ℝ) R := by
  refine ⟨PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_, by norm_num, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hform : star x ⬝ᵥ (!![1, 13 / 8; 13 / 8, 43 / 16] *ᵥ x) =
        (x 0 + 13 / 8 * x 1) ^ 2 + 3 / 64 * x 1 ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hform]
    rcases eq_or_ne (x 1) 0 with h1 | h1
    · have h0 : x 0 ≠ 0 := fun h0 => hx (by ext i; fin_cases i <;> simp [h0, h1])
      simpa [h1] using (by positivity : 0 < x 0 ^ 2)
    · positivity
  · rintro ⟨R, hR⟩
    have f1 : fl 4 (1 : ℝ) = 1 := fl_eq_self (by norm_num) ⟨1, 0, by norm_num, by norm_num⟩
    have f2 : fl 4 (13 / 8 : ℝ) = 13 / 8 :=
      fl_eq_self (by norm_num) ⟨13, -3, by norm_num, by norm_num⟩
    have f3 : fl 4 (-(1 / 16) : ℝ) = -(1 / 16) :=
      fl_eq_self (by norm_num) ⟨-1, -4, by norm_num, by norm_num⟩
    have h00 : R 0 0 = 1 := by simpa [subDotFl, f1] using hR.diag_eq 0
    have h01 : R 0 1 = 13 / 8 := by
      simpa [subDotFl, h00, f2] using hR.apply_eq_of_lt 0 1 (by decide)
    have hpiv := hR.pivot_pos 1
    norm_num [subDotFl, colSeq, h01, fl_four_bits, f3] at hpiv

end CSLibExtTest.ComputerScience.CholeskyBackwardStabilityExistsIsFlCholeskyOfForallMemSpectrumLt
