/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash

@[expose] public section

open UpperHalfPlane

/-- Source consumer with the original binders. -/
private theorem exactSource {M q : ℕ} [NeZero M] (W : ModularForm.AtkinLehnerDatum M q)
    (k₁ k₂ : ℤ) (F G : ℍ → ℂ) :
    ModularForm.alSlash W (k₁ + k₂) (F * G) =
      (q : ℂ) • (ModularForm.alSlash W k₁ F * ModularForm.alSlash W k₂ G) :=
  ModularForm.alSlash_mul W k₁ k₂ F G

/-- A concrete datum at `M = q = 2`, `R = 1`: its determinant is `2`,
so the factor `q` in the product rule is not `1`. -/
example : ((⟨1, rfl, 0, -1, by norm_num⟩ :
    ModularForm.AtkinLehnerDatum 2 2).alGL.det : ℝ) = 2 :=
  ModularForm.AtkinLehnerDatum.val_det_alGL _

/-- Consumer of the square of the Atkin-Lehner matrix with its original binders. -/
private theorem squareConsumer {M q : ℕ} [NeZero M] (W : ModularForm.AtkinLehnerDatum M q) :
    ∃ γ ∈ CongruenceSubgroup.Gamma0 M, (γ 1 1 : ℤ) = (W.R : ℤ) * W.b + q ∧
      W.alGL * W.alGL = Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (q : ℝ) (by exact_mod_cast W.q_pos.ne')) *
        Matrix.SpecialLinearGroup.mapGL ℝ γ :=
  W.exists_alGL_mul_alGL_eq_scalar_mul

/-- For the concrete datum at `M = q = 2`, `R = 1`, `a = 0`, `b = -1`, the matrix of `Γ₀(2)` in
the square has lower-right entry `R * b + q = 1`. -/
example : ∃ γ ∈ CongruenceSubgroup.Gamma0 2, (γ 1 1 : ℤ) = 1 := by
  let W : ModularForm.AtkinLehnerDatum 2 2 := ⟨1, rfl, 0, -1, by norm_num⟩
  obtain ⟨γ, hγ, h11, -⟩ := W.exists_alGL_mul_alGL_eq_scalar_mul
  refine ⟨γ, hγ, ?_⟩
  rw [h11]
  norm_num [W]
