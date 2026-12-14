/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import MathlibExt.Probability.Distributions.Laplace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fast covariance inversion for the group-wise eQTL latent model

Proves Theorem 1 and Eqs. (12)–(13) of Cheng, Shi, Zhang, and Wang (*BMC Bioinformatics* 2015):
the covariance matrix $\Sigma = \sigma_2^2 I_n + \sigma_1^2 B B^\top + W W^\top$ admits two
successive Woodbury inversions, first reducing $(\sigma_2^2 I_n + \sigma_1^2 B B^\top)^{-1}$ to an
$m \times m$ inversion, and then reducing $\Sigma^{-1}$ to an $h \times h$ inversion.
-/

@[expose] public section

namespace WantedExt.Biology.GroupwiseEQTLFastInverseWanted

open scoped Matrix

private lemma inv_smul_of_isUnit {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  obtain ⟨_⟩ := hM.nonempty_invertible
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    ← Matrix.invOf_eq_nonsing_inv, mul_invOf_self]

private lemma posDef_smul_one_add_mul_transpose {n k : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 ≤ d) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ) + d • (M * Mᵀ)).PosDef := by
  have h1 : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have hMM : (M * Mᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same M
  exact h1.add_posSemidef (hMM.smul hd)

private lemma inner_woodbury_eq (n m : ℕ) (B : Matrix (Fin n) (Fin m) ℝ)
    (σ₁ σ₂ : ℝ) (hσ₂ : 0 < σ₂) :
    let A₀ : Matrix (Fin n) (Fin n) ℝ := σ₂ ^ 2 • 1 + σ₁ ^ 2 • (B * Bᵀ)
    let T : Matrix (Fin n) (Fin n) ℝ :=
      (σ₂ ^ 2)⁻¹ •
        (1 - σ₁ ^ 2 •
          (B * (σ₂ ^ 2 • 1 + σ₁ ^ 2 • (Bᵀ * B))⁻¹ * Bᵀ))
    A₀⁻¹ = T := by
  intro A₀ T
  have hσ₂_sq : 0 < σ₂ ^ 2 := sq_pos_of_pos hσ₂
  by_cases hσ₁ : σ₁ = 0
  · subst hσ₁
    simp only [A₀, T, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
      add_zero, sub_zero, inv_smul_of_isUnit hσ₂_sq.ne' isUnit_one, inv_one]
  · have hσ₁_sq : 0 < σ₁ ^ 2 := sq_pos_of_ne_zero hσ₁
    have hA_unit : IsUnit (σ₂ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
      (Matrix.PosDef.one.smul hσ₂_sq).isUnit
    have hC_unit : IsUnit (σ₁ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
      (Matrix.PosDef.one.smul hσ₁_sq).isUnit
    have hinner_pd : ((σ₁ ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) +
        (σ₂ ^ 2)⁻¹ • (Bᵀ * B)).PosDef := by
      simpa [Matrix.transpose_transpose] using
        posDef_smul_one_add_mul_transpose Bᵀ (inv_pos.mpr hσ₁_sq)
          (inv_nonneg.mpr hσ₂_sq.le)
    have hscale : (σ₁ ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) +
        Bᵀ * (σ₂ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * B =
        (σ₁ ^ 2 * σ₂ ^ 2)⁻¹ • (σ₂ ^ 2 • 1 + σ₁ ^ 2 • (Bᵀ * B)) := by
      rw [inv_smul_of_isUnit hσ₂_sq.ne' isUnit_one, inv_one, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, smul_add, smul_smul, smul_smul, mul_inv]
      congr 1
      · congr 1; field_simp
      · congr 1; field_simp
    have hAC_unit : IsUnit ((σ₁ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ +
        Bᵀ * (σ₂ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * B) := by
      rw [inv_smul_of_isUnit hσ₁_sq.ne' isUnit_one, inv_one,
        inv_smul_of_isUnit hσ₂_sq.ne' isUnit_one, inv_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
      exact hinner_pd.isUnit
    have hA₀_eq : A₀ = σ₂ ^ 2 • 1 + B * (σ₁ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) * Bᵀ := by
      simp [A₀, Matrix.mul_smul, Matrix.smul_mul]
    rw [hA₀_eq, Matrix.add_mul_mul_inv_eq_sub _ _ _ _ hA_unit hC_unit hAC_unit]
    have hinner_pd' : (σ₂ ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ) + σ₁ ^ 2 • (Bᵀ * B)).PosDef := by
      simpa [Matrix.transpose_transpose] using
        posDef_smul_one_add_mul_transpose Bᵀ hσ₂_sq hσ₁_sq.le
    rw [inv_smul_of_isUnit hσ₁_sq.ne' isUnit_one, inv_one, hscale,
      inv_smul_of_isUnit (inv_ne_zero (mul_ne_zero hσ₁_sq.ne' hσ₂_sq.ne')) hinner_pd'.isUnit,
      inv_inv, inv_smul_of_isUnit hσ₂_sq.ne' isUnit_one, inv_one]
    simp only [T, smul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    congr 1
    congr 1
    field_simp

/-- The covariance of the group-wise eQTL latent model admits two successive Woodbury
inversions. Here `B` maps hidden groups to genes and `W` maps confounders to genes.

The positive residual noise scale `σ₂` is explicit to ensure that the covariance and the
matrices inverted below are nonsingular; no rank assumption on `B` or `W` is needed.
The expression inverts only an `m × m` matrix and an `h × h` matrix, replacing the direct
`n × n` covariance inversion when the numbers of groups and confounders are small.

Source: W. Cheng, Y. Shi, X. Zhang and W. Wang, "Fast and robust group-wise eQTL mapping using
sparse graphical models", BMC Bioinformatics 16 (2015), 2, Theorem 1 and Eqs. (12)–(13),
https://doi.org/10.1186/s12859-014-0421-z. -/
public theorem covariance_inv_eq (n m h : ℕ)
    (B : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin h) ℝ)
    (σ₁ σ₂ : ℝ) (hσ₂ : 0 < σ₂) :
    let covariance : Matrix (Fin n) (Fin n) ℝ :=
      σ₂ ^ 2 • 1 + σ₁ ^ 2 • (B * Bᵀ) + W * Wᵀ
    let T : Matrix (Fin n) (Fin n) ℝ :=
      (σ₂ ^ 2)⁻¹ •
        (1 - σ₁ ^ 2 •
          (B * (σ₂ ^ 2 • 1 + σ₁ ^ 2 • (Bᵀ * B))⁻¹ * Bᵀ))
    let S : Matrix (Fin h) (Fin h) ℝ := 1 + Wᵀ * T * W
    covariance⁻¹ = T - T * W * S⁻¹ * Wᵀ * T := by
  intro covariance T S
  set A₀ : Matrix (Fin n) (Fin n) ℝ := σ₂ ^ 2 • 1 + σ₁ ^ 2 • (B * Bᵀ)
  have hA₀_pd : A₀.PosDef :=
    posDef_smul_one_add_mul_transpose B (sq_pos_of_pos hσ₂) (sq_nonneg σ₁)
  have hT_eq : A₀⁻¹ = T := inner_woodbury_eq n m B σ₁ σ₂ hσ₂
  have hT_pd : T.PosDef := hT_eq ▸ hA₀_pd.inv
  have hS_pd : S.PosDef := by
    have hWTW : (Wᵀ * T * W).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using
        hT_pd.posSemidef.conjTranspose_mul_mul_same W
    exact Matrix.PosDef.one.add_posSemidef hWTW
  have hcov_eq : covariance = A₀ + W * (1 : Matrix (Fin h) (Fin h) ℝ) * Wᵀ := by
    simp [covariance, A₀]
  have hS_eq : (1 : Matrix (Fin h) (Fin h) ℝ)⁻¹ + Wᵀ * A₀⁻¹ * W = S := by
    simp [S, hT_eq]
  rw [hcov_eq,
    Matrix.add_mul_mul_inv_eq_sub _ _ _ _ hA₀_pd.isUnit isUnit_one (hS_eq ▸ hS_pd.isUnit),
    hT_eq, inv_one]

end WantedExt.Biology.GroupwiseEQTLFastInverseWanted
