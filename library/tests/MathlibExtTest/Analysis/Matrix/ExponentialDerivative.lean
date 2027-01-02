/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Matrix.ExponentialDerivative
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Tests for the derivative of the matrix exponential

* The derivative of the exponential at `Q` in the direction `Q` is `e ^ Q * Q`.
* Without the diagonalization the conclusion of `exp_smul_decay_conditions` can fail: for a nonzero
  matrix `Q` with `Q * Q = 0` no `R` satisfies its first three conditions.
* The sign of the term `U * J * R` in `exp_smul_affine_error_le` cannot be changed: for
  `Q = diagonal (0, -1)`, which is its own Moore–Penrose inverse, and the matrix `J` whose only
  nonzero entry is a `1` in the first row and second column, the expression with `- U * J * R` has
  no bound `C * (1 + t) * e ^ (-κ * t)` with `κ > 0`, in any submultiplicative norm.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Matrix.ExponentialDerivative

open _root_.Matrix
open scoped _root_.Matrix.Norms.L2Operator

example {d : ℕ+} (Q : Matrix (Fin d) (Fin d) ℝ) :
    fderiv ℝ (fun A : Matrix (Fin d) (Fin d) ℝ => NormedSpace.exp ((1 : ℝ) • A)) Q Q =
      NormedSpace.exp Q * Q := by
  have h := (exp_smul_directionalDerivative Q Q 1).2.2.2 (Commute.refl Q)
  simpa only [one_smul] using h

example {d : ℕ+} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ≠ 0) (hQQ : Q * Q = 0) :
    ¬ ∃ R : Matrix (Fin d) (Fin d) ℝ, R * Q * R = R ∧ Commute Q R ∧
      ∀ s : ℝ, NormedSpace.exp (s • Q) * (1 - R * Q) = 1 - R * Q := by
  rintro ⟨R, hR, hc, h⟩
  have h₀ : R * Q = 0 := by
    calc R * Q = R * Q * R * Q := by rw [hR]
      _ = R * (Q * R) * Q := by simp only [mul_assoc]
      _ = R * R * (Q * Q) := by rw [hc.eq]; simp only [mul_assoc]
      _ = 0 := by rw [hQQ, mul_zero]
  simp only [h₀, sub_zero, mul_one] at h
  have h₁ := hasDerivAt_exp_smul_const (𝕂 := ℝ) Q 0
  rw [funext h, zero_smul, NormedSpace.exp_zero, one_mul] at h₁
  exact hQ (h₁.unique (hasDerivAt_const 0 _))

/-- The diagonal matrix with the entries `0` and `-1`. -/
def twoQ : Matrix (Fin (2 : ℕ+)) (Fin (2 : ℕ+)) ℝ := diagonal fun i => if i.val = 0 then 0 else -1

/-- The matrix whose only nonzero entry is a `1` in the first row and second column. -/
def twoJ : Matrix (Fin (2 : ℕ+)) (Fin (2 : ℕ+)) ℝ :=
  of fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0

theorem twoQ_moorePenrose : twoQ.moorePenrose = twoQ := by
  have h : twoQ * twoQ * twoQ = twoQ := by
    simp only [twoQ, diagonal_mul_diagonal]
    congr 1
    ext i
    split_ifs <;> norm_num
  have h' : (twoQ * twoQ)ᵀ = twoQ * twoQ := by
    simp only [twoQ, diagonal_mul_diagonal, diagonal_transpose]
  exact (IsMoorePenroseInverse.eq_moorePenrose ⟨h, h, h', h'⟩).symm

example (N : AlgebraNorm ℝ (Matrix (Fin (2 : ℕ+)) (Fin (2 : ℕ+)) ℝ)) :
    let U := 1 - twoQ * twoQ
    ¬ ∃ C κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 ≤ t →
      N (twoQ * twoJ * U - U * twoJ * twoQ + t • (U * twoJ * twoQ * twoQ) +
        fderiv ℝ (fun A : Matrix (Fin (2 : ℕ+)) (Fin (2 : ℕ+)) ℝ =>
          NormedSpace.exp (t • A)) twoQ twoJ - t • (NormedSpace.exp (t • twoQ) * twoJ)) ≤
        C * (1 + t) * Real.exp (-κ * t) := by
  rintro U ⟨C, κ, hκ, h⟩
  have hsymm : twoQ.IsSymm := diagonal_transpose _
  have hspec : ∀ x ∈ spectrum ℝ twoQ, x ≤ 0 := by
    intro x hx
    rw [twoQ, spectrum_diagonal] at hx
    obtain ⟨i, rfl⟩ := hx
    dsimp only
    split_ifs <;> norm_num
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := (exp_smul_decay_conditions twoQ).2 hsymm hspec
  rw [twoQ_moorePenrose] at h₁ h₂ h₃ h₄
  obtain ⟨C₀, κ', hC₀, hκ', h₆⟩ := h₅ N
  have h₇ := exp_smul_affine_error_le twoQ twoJ twoQ N C₀ κ' hC₀ hκ' h₁ h₂ h₃ h₄ h₆
  set C' := C₀ * (N (U * twoJ * twoQ ^ 2) + N (twoQ ^ 2 * twoJ * U) + N (twoQ * twoJ)) +
    C₀ ^ 2 * N (twoQ * twoJ * twoQ)
  -- both bounds tend to `0`
  have hlim (c k : ℝ) (hk : 0 < k) :
      Filter.Tendsto (fun t : ℝ => c * (1 + t) * Real.exp (-k * t)) Filter.atTop (nhds 0) := by
    have h₈ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 k hk
    have h₉ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hk
    have h := (h₈.add h₉).const_mul c
    rw [add_zero, mul_zero] at h
    refine h.congr fun t => ?_
    rw [Real.rpow_zero, Real.rpow_one]
    ring
  have hle : N ((2 : ℝ) • (U * twoJ * twoQ)) ≤ 0 := by
    have hsum := (hlim C' κ' hκ').add (hlim C κ hκ)
    rw [add_zero] at hsum
    refine ge_of_tendsto hsum ?_
    filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    refine le_trans ?_ (add_le_add (h₇ t ht) (h t ht))
    refine le_trans (le_of_eq (congrArg N ?_)) (map_sub_le_add N _ _)
    rw [two_smul]
    abel
  have hzero := eq_zero_of_map_eq_zero N (le_antisymm hle (apply_nonneg N _))
  have hentry := congrFun (congrFun hzero ⟨0, by norm_num⟩) ⟨1, by norm_num⟩
  revert hentry
  have hU : U = diagonal fun i => 1 - (if i.val = 0 then (0 : ℝ) else -1) *
      (if i.val = 0 then 0 else -1) := by
    rw [← diagonal_sub, diagonal_one, ← diagonal_mul_diagonal]
    rfl
  rw [hU, twoQ, Matrix.smul_apply, mul_diagonal, diagonal_mul]
  norm_num [twoJ]

end MathlibExtTest.Analysis.Matrix.ExponentialDerivative
