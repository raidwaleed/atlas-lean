/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CKMRVInterpolation.Internal.CuspData
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import MathlibExt.Analysis.CKMRVInterpolation.Internal.LevelForms
import MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal.LevelTwoForms

/-!
# Homogeneous solutions

Let `(k, n₀)` be `(4, 1)` or `(12, 2)`. This file gives explicit solutions of the homogeneous
functional equations of weight `k + 12 N`. For `ε = 1` they are built from modular forms of level
one and `E₂`, for `ε = -1` from modular forms of level one, the functions `formV` and `formW` of
`CohnElkiesMagicFunctionDimTwentyFour.Internal.LevelTwoForms` and the two functions of
`exists_primitives`. By the dimension formula for level one they form a space of dimension
`3 N + 2 n₀`, which is the number of conditions at the cusp in `CuspCorrection`.
-/

open UpperHalfPlane ModularGroup
open EisensteinSeries (E2)
open MathlibExt.Analysis.CohnElkiesMagicFunctionDimTwentyFour.Internal
open scoped Real MatrixGroups

namespace MathlibExt.Analysis.CKMRVInterpolation.Internal

-- The dimensions of the spaces of modular forms of level one and even weight.
private lemma finrank_two (a : ℕ) :
    Module.finrank ℂ (ModularForm 𝒮ℒ ((12 * a + 2 : ℕ) : ℤ)) = a := by
  apply Module.finrank_eq_of_rank_eq
  have h1 : 12 * a + 2 ≡ 2 [MOD 12] := by rw [Nat.ModEq]; omega
  rw [ModularForm.dimension_level_one _ (by rw [Nat.even_iff]; omega), ite_eq_left h1]
  congr 1; omega

private lemma finrank_other (a r : ℕ) (hr : Even r) (hr1 : r < 12) (hr2 : r ≠ 2) :
    Module.finrank ℂ (ModularForm 𝒮ℒ ((12 * a + r : ℕ) : ℤ)) = a + 1 := by
  apply Module.finrank_eq_of_rank_eq
  rw [Nat.even_iff] at hr
  have h1 : ¬ 12 * a + r ≡ 2 [MOD 12] := by rw [Nat.ModEq]; omega
  rw [ModularForm.dimension_level_one _ (by rw [Nat.even_iff]; omega), ite_eq_right h1]
  congr 1; omega

-- An injective linear family of solutions indexed by a space of the right dimension.
private lemma of_finrank {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {d : ℕ}
    (hd : Module.finrank ℂ V = d) {K : ℕ} {ε : ℂ} (Φ : V →ₗ[ℂ] (ℍ → ℂ))
    (hinj : ∀ x, (∀ z, Φ x z = 0) → x = 0)
    (h : ∀ x, Hol (Φ x) ∧ UMod (fun _ : Unit ↦ Φ x) ∧ ∀ z, SolAt K ε (fun _ ↦ 0) (Φ x) z) :
    ∃ L : (Fin d → ℂ) →ₗ[ℂ] (ℍ → ℂ), Function.Injective L ∧
      ∀ x, Hol (L x) ∧ UMod (fun _ : Unit ↦ L x) ∧ ∀ z, SolAt K ε (fun _ ↦ 0) (L x) z := by
  have e : (Fin d → ℂ) ≃ₗ[ℂ] V :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hd])
  refine ⟨Φ ∘ₗ e.toLinearMap, ?_, fun x ↦ h (e x)⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h1 := hinj (e x) fun z ↦ congrFun hx z
  exact (LinearEquiv.map_eq_zero_iff e).mp h1

/-! ### Transformation rules under `z ↦ z + 1` and `z ↦ -1/z` -/

private lemma coe_S_smul_eq_div (z : ℍ) : ((S • z : ℍ) : ℂ) = -1 / z := by
  rw [coe_S_smul, neg_div, one_div]

private lemma modularForm_T {j : ℕ} (f : ModularForm 𝒮ℒ (j : ℤ)) (z : ℍ) : f (T • z) = f z :=
  modularForm_add_one f (coe_T_smul z)

private lemma modularForm_S {j : ℕ} (f : ModularForm 𝒮ℒ (j : ℤ)) (z : ℍ) :
    f (S • z) = (z : ℂ) ^ j * f z :=
  modularForm_neg_inv f (coe_S_smul_eq_div z)

private lemma hol_modularForm {j : ℕ} (f : ModularForm 𝒮ℒ (j : ℤ)) : Hol f :=
  Hol.iff_mdifferentiable.mpr f.holo'

-- The constant in the transformation of `E₂` under the inversion.
private noncomputable def e2c : ℂ := -(6 * Complex.I / π)

private lemma e2c_ne_zero : e2c ≠ 0 := by
  rw [e2c]; simp [Real.pi_ne_zero]

private lemma E2_S (z : ℍ) : E2 (S • z) = (z : ℂ) ^ 2 * E2 z + e2c * z := by
  rw [E2_neg_inv (coe_S_smul_eq_div z), e2c]; ring

private lemma formV_T (z : ℍ) : formV (T • z) = -formV z := formV_add_one (coe_T_smul z)

private lemma formW_T (z : ℍ) : formW (T • z) = formV z + formW z := formW_add_one (coe_T_smul z)

private lemma formV_S (z : ℍ) : formV (S • z) = -((z : ℂ) ^ 2 * formW z) :=
  formV_neg_inv (coe_S_smul_eq_div z)

private lemma formW_S (z : ℍ) : formW (S • z) = -((z : ℂ) ^ 2 * formV z) :=
  formW_neg_inv (coe_S_smul_eq_div z)

/-! ### The sign `ε = 1` -/

-- The solution attached to three modular forms of level one.
private noncomputable def plusSol (A B C : ℍ → ℂ) (z : ℍ) : ℂ :=
  z * (A z + E2 z * B z + E2 z ^ 2 * C z) + e2c / 2 * (B z + 2 * E2 z * C z)

private lemma exists_homogeneous_one (j d : ℕ)
    (hd : Module.finrank ℂ (ModularForm 𝒮ℒ ((j + 4 : ℕ) : ℤ)) +
      (Module.finrank ℂ (ModularForm 𝒮ℒ ((j + 2 : ℕ) : ℤ)) +
        Module.finrank ℂ (ModularForm 𝒮ℒ (j : ℤ))) = d) :
    ∃ L : (Fin d → ℂ) →ₗ[ℂ] (ℍ → ℂ), Function.Injective L ∧
      ∀ x, Hol (L x) ∧ UMod (fun _ : Unit ↦ L x) ∧
        ∀ z, SolAt (j + 2) 1 (fun _ ↦ 0) (L x) z := by
  let V := ModularForm 𝒮ℒ ((j + 4 : ℕ) : ℤ) × ModularForm 𝒮ℒ ((j + 2 : ℕ) : ℤ) ×
    ModularForm 𝒮ℒ (j : ℤ)
  let Φ : V →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun x ↦ plusSol x.1 x.2.1 x.2.2
      map_add' := fun x y ↦ by
        funext z
        have e1 : (x + y).1 z = x.1 z + y.1 z := rfl
        have e2 : (x + y).2.1 z = x.2.1 z + y.2.1 z := rfl
        have e3 : (x + y).2.2 z = x.2.2 z + y.2.2 z := rfl
        simp only [plusSol, e1, e2, e3, Pi.add_apply]
        ring
      map_smul' := fun a x ↦ by
        funext z
        have e1 : (a • x).1 z = a * x.1 z := rfl
        have e2 : (a • x).2.1 z = a * x.2.1 z := rfl
        have e3 : (a • x).2.2 z = a * x.2.2 z := rfl
        simp only [plusSol, e1, e2, e3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine of_finrank (V := V) (by
    rw [Module.finrank_prod, Module.finrank_prod]; exact hd) Φ ?_ ?_
  · -- injectivity
    rintro ⟨A, B, C⟩ hx
    have h1 : ∀ z, A z + E2 z * B z + E2 z ^ 2 * C z = 0 := by
      intro z
      have e1 : plusSol A B C z = 0 := hx z
      have e2 : plusSol A B C (T • z) = 0 := hx (T • z)
      simp only [plusSol, modularForm_T, EisensteinSeries.E2_T_smul, coe_T_smul] at e1 e2
      linear_combination e2 - e1
    have h2 : ∀ z, B z + 2 * E2 z * C z = 0 := by
      intro z
      have e1 : plusSol A B C z = 0 := hx z
      rw [plusSol, h1, mul_zero, zero_add] at e1
      exact (mul_eq_zero.mp e1).resolve_left (div_ne_zero e2c_ne_zero two_ne_zero)
    have h3 : ∀ z, C z = 0 := by
      intro z
      have hz : (z : ℂ) ≠ 0 := ne_zero z
      have e1 := h2 (S • z)
      rw [modularForm_S, modularForm_S, E2_S] at e1
      have e2 : (2 * e2c * (z : ℂ) ^ (j + 1)) * C z = 0 := by
        linear_combination e1 - (z : ℂ) ^ (j + 2) * h2 z
      exact (mul_eq_zero.mp e2).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero e2c_ne_zero) (pow_ne_zero _ hz))
    have h4 : ∀ z, B z = 0 := fun z ↦ by
      have := h2 z; rw [h3, mul_zero, add_zero] at this; exact this
    have h5 : ∀ z, A z = 0 := fun z ↦ by
      have := h1 z; rw [h3, h4, mul_zero, mul_zero, add_zero, add_zero] at this; exact this
    exact Prod.ext (DFunLike.ext _ _ h5) (Prod.ext (DFunLike.ext _ _ h4) (DFunLike.ext _ _ h3))
  · rintro ⟨A, B, C⟩
    have hA := hol_modularForm A
    have hB := hol_modularForm B
    have hC := hol_modularForm C
    have uA := umod_modularForm A
    have uB := umod_modularForm B
    have uC := umod_modularForm C
    have hol_E2 : Hol E2 := Hol.iff_mdifferentiable.mpr E2_mdifferentiable
    refine ⟨?_, ?_, fun z ↦ ⟨?_, ?_⟩⟩
    · exact (Hol.id.mul ((hA.add (hol_E2.mul hB)).add ((hol_E2.pow 2).mul hC))).add
        ((hB.add ((hol_E2.const_mul 2).mul hC)).const_mul _)
    · exact (UMod.id.mul ((uA.add (umod_E2.mul uB)).add ((umod_E2.pow 2).mul uC))).add
        ((uB.add ((umod_E2.const_mul 2).mul uC)).const_mul _)
    · change plusSol A B C (T • T • z) - 2 * plusSol A B C (T • z) + plusSol A B C z = 0
      simp only [plusSol, modularForm_T, EisensteinSeries.E2_T_smul, coe_T_smul]
      ring
    · change plusSol A B C (S • z) = (z : ℂ) ^ (j + 2) * (0 - 1 * plusSol A B C z)
      have hz : (z : ℂ) ≠ 0 := ne_zero z
      simp only [plusSol, modularForm_S, E2_S, coe_S_smul]
      field_simp
      ring

/-! ### The sign `ε = -1` -/

-- The solution attached to three modular forms of level one and to the functions `P` and `Q` of
-- `exists_primitives`.
private noncomputable def minusSol (P Q : ℍ → ℂ) (a p q : ℍ → ℂ) (z : ℍ) : ℂ :=
  a z + p z * ((formV z + 2 * formW z) * Q z + (2 * formV z + formW z) * P z) +
    q z * ((formV z ^ 2 - 2 * formV z * formW z - 2 * formW z ^ 2) * Q z +
      (2 * formV z ^ 2 + 2 * formV z * formW z - formW z ^ 2) * P z)

private lemma exists_homogeneous_neg_one (j d : ℕ)
    (hd : Module.finrank ℂ (ModularForm 𝒮ℒ ((j + 4 : ℕ) : ℤ)) +
      (Module.finrank ℂ (ModularForm 𝒮ℒ ((j + 2 : ℕ) : ℤ)) +
        Module.finrank ℂ (ModularForm 𝒮ℒ (j : ℤ))) = d) :
    ∃ L : (Fin d → ℂ) →ₗ[ℂ] (ℍ → ℂ), Function.Injective L ∧
      ∀ x, Hol (L x) ∧ UMod (fun _ : Unit ↦ L x) ∧
        ∀ z, SolAt (j + 4) (-1) (fun _ ↦ 0) (L x) z := by
  obtain ⟨P, Q, c, hc, hP, hQ, uP, uQ, hPT, hQT, hPS, hQS⟩ := exists_primitives
  let V := ModularForm 𝒮ℒ ((j + 4 : ℕ) : ℤ) × ModularForm 𝒮ℒ ((j + 2 : ℕ) : ℤ) ×
    ModularForm 𝒮ℒ (j : ℤ)
  let Φ : V →ₗ[ℂ] (ℍ → ℂ) :=
    { toFun := fun x ↦ minusSol P Q x.1 x.2.1 x.2.2
      map_add' := fun x y ↦ by
        funext z
        have e1 : (x + y).1 z = x.1 z + y.1 z := rfl
        have e2 : (x + y).2.1 z = x.2.1 z + y.2.1 z := rfl
        have e3 : (x + y).2.2 z = x.2.2 z + y.2.2 z := rfl
        simp only [minusSol, e1, e2, e3, Pi.add_apply]
        ring
      map_smul' := fun a x ↦ by
        funext z
        have e1 : (a • x).1 z = a * x.1 z := rfl
        have e2 : (a • x).2.1 z = a * x.2.1 z := rfl
        have e3 : (a • x).2.2 z = a * x.2.2 z := rfl
        simp only [minusSol, e1, e2, e3, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  refine of_finrank (V := V) (by
    rw [Module.finrank_prod, Module.finrank_prod]; exact hd) Φ ?_ ?_
  · -- injectivity
    rintro ⟨a, p, q⟩ hx
    have h1 : ∀ z, p z * (formV z + 2 * formW z) +
        q z * (formV z ^ 2 - 2 * formV z * formW z - 2 * formW z ^ 2) = 0 := by
      intro z
      have e1 : minusSol P Q a p q z = 0 := hx z
      have e2 : minusSol P Q a p q (T • z) = 0 := hx (T • z)
      simp only [minusSol, modularForm_T, formV_T, formW_T, hPT, hQT] at e1 e2
      apply (mul_eq_zero.mp (?_ : c * _ = 0)).resolve_left hc
      linear_combination e2 - e1
    have h2 : ∀ z, -(p z * (2 * formV z + formW z)) +
        q z * (formW z ^ 2 - 2 * formV z * formW z - 2 * formV z ^ 2) = 0 := by
      intro z
      have hz : (z : ℂ) ≠ 0 := ne_zero z
      have e1 := h1 (S • z)
      rw [modularForm_S, modularForm_S, formV_S, formW_S] at e1
      apply (mul_eq_zero.mp (?_ : (z : ℂ) ^ (j + 4) * _ = 0)).resolve_left (pow_ne_zero _ hz)
      linear_combination e1
    -- the square of this product is a multiple of the discriminant, which has no zeros
    have hprod : ∀ z, formV z * formW z * (formV z + formW z) ≠ 0 := fun z h ↦
      ModularForm.discriminant_ne_zero z (by rw [discriminant_eq, h]; norm_num)
    have h3 : ∀ z, p z = 0 := fun z ↦ by
      refine (mul_eq_zero.mp ?_).resolve_right (hprod z)
      linear_combination (-1 / 9 : ℂ) * (formW z ^ 2 - 2 * formV z * formW z - 2 * formV z ^ 2) *
        h1 z + (1 / 9 : ℂ) * (formV z ^ 2 - 2 * formV z * formW z - 2 * formW z ^ 2) * h2 z
    have h4 : ∀ z, q z = 0 := fun z ↦ by
      refine (mul_eq_zero.mp ?_).resolve_right (hprod z)
      linear_combination (-1 / 9 : ℂ) * (2 * formV z + formW z) * h1 z -
        (1 / 9 : ℂ) * (formV z + 2 * formW z) * h2 z
    have h5 : ∀ z, a z = 0 := fun z ↦ by
      have e1 : minusSol P Q a p q z = 0 := hx z
      rw [minusSol, h3, h4, zero_mul, zero_mul, add_zero, add_zero] at e1
      exact e1
    exact Prod.ext (DFunLike.ext _ _ h5) (Prod.ext (DFunLike.ext _ _ h3) (DFunLike.ext _ _ h4))
  · rintro ⟨a, p, q⟩
    have ha := hol_modularForm a
    have hp := hol_modularForm p
    have hq := hol_modularForm q
    have ua := umod_modularForm a
    have up := umod_modularForm p
    have uq := umod_modularForm q
    have hV : Hol formV := Hol.iff_mdifferentiable.mpr mdifferentiable_formV
    have hW : Hol formW := Hol.iff_mdifferentiable.mpr mdifferentiable_formW
    obtain ⟨uV, uW⟩ := umod_form
    refine ⟨?_, ?_, fun z ↦ ⟨?_, ?_⟩⟩
    · exact (ha.add (hp.mul (((hV.add (hW.const_mul 2)).mul hQ).add
        (((hV.const_mul 2).add hW).mul hP)))).add (hq.mul
        (((((hV.pow 2).sub ((hV.const_mul 2).mul hW)).sub ((hW.pow 2).const_mul 2)).mul hQ).add
        (((((hV.pow 2).const_mul 2).add ((hV.const_mul 2).mul hW)).sub (hW.pow 2)).mul hP)))
    · exact (ua.add (up.mul (((uV.add (uW.const_mul 2)).mul uQ).add
        (((uV.const_mul 2).add uW).mul uP)))).add (uq.mul
        (((((uV.pow 2).sub ((uV.const_mul 2).mul uW)).sub ((uW.pow 2).const_mul 2)).mul uQ).add
        (((((uV.pow 2).const_mul 2).add ((uV.const_mul 2).mul uW)).sub (uW.pow 2)).mul uP)))
    · change minusSol P Q a p q (T • T • z) - 2 * minusSol P Q a p q (T • z) +
        minusSol P Q a p q z = 0
      simp only [minusSol, modularForm_T, formV_T, formW_T, hPT, hQT]
      ring
    · change minusSol P Q a p q (S • z) = (z : ℂ) ^ (j + 4) * (0 - -1 * minusSol P Q a p q z)
      simp only [minusSol, modularForm_S, formV_S, formW_S, hPS, hQS]
      ring

public section

-- Let `(k, n₀)` be `(4, 1)` or `(12, 2)` and `ε ^ 2 = 1`. The homogeneous functional equations of
-- weight `k + 12 N` have a space of dimension `3 N + 2 n₀` of holomorphic solutions of moderate
-- growth.
theorem exists_homogeneous {k n₀ : ℕ} (hk : IsPair k n₀) {ε : ℂ} (hε : ε ^ 2 = 1) (N : ℕ) :
    ∃ L : (Fin (3 * N + 2 * n₀) → ℂ) →ₗ[ℂ] (ℍ → ℂ), Function.Injective L ∧
      ∀ x, Hol (L x) ∧ UMod (fun _ : Unit ↦ L x) ∧
        ∀ z, SolAt (k + 12 * N) ε (fun _ ↦ 0) (L x) z := by
  have hε' : ε = 1 ∨ ε = -1 := by
    have h1 : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
    exact (mul_eq_zero.mp h1).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases hε' with rfl | rfl
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := exists_homogeneous_one (12 * N + 2) (3 * N + 2 * 1) (by
        rw [show 12 * N + 2 + 4 = 12 * N + 6 by ring, show 12 * N + 2 + 2 = 12 * N + 4 by ring,
          finrank_two, finrank_other N 6 (by decide) (by norm_num) (by norm_num),
          finrank_other N 4 (by decide) (by norm_num) (by norm_num)]
        ring)
      rwa [show 4 + 12 * N = 12 * N + 2 + 2 by ring]
    · have := exists_homogeneous_one (12 * N + 10) (3 * N + 2 * 2) (by
        rw [show 12 * N + 10 + 4 = 12 * (N + 1) + 2 by ring,
          show 12 * N + 10 + 2 = 12 * (N + 1) + 0 by ring,
          finrank_two, finrank_other (N + 1) 0 (by decide) (by norm_num) (by norm_num),
          finrank_other N 10 (by decide) (by norm_num) (by norm_num)]
        ring)
      rwa [show 12 + 12 * N = 12 * N + 10 + 2 by ring]
  · rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := exists_homogeneous_neg_one (12 * N + 0) (3 * N + 2 * 1) (by
        rw [show 12 * N + 0 + 4 = 12 * N + 4 by ring, show 12 * N + 0 + 2 = 12 * N + 2 by ring,
          finrank_two, finrank_other N 4 (by decide) (by norm_num) (by norm_num),
          finrank_other N 0 (by decide) (by norm_num) (by norm_num)]
        ring)
      rwa [show 4 + 12 * N = 12 * N + 0 + 4 by ring]
    · have := exists_homogeneous_neg_one (12 * N + 8) (3 * N + 2 * 2) (by
        rw [show 12 * N + 8 + 4 = 12 * (N + 1) + 0 by ring,
          show 12 * N + 8 + 2 = 12 * N + 10 by ring,
          finrank_other (N + 1) 0 (by decide) (by norm_num) (by norm_num),
          finrank_other N 10 (by decide) (by norm_num) (by norm_num),
          finrank_other N 8 (by decide) (by norm_num) (by norm_num)]
        ring)
      rwa [show 12 + 12 * N = 12 * N + 8 + 4 by ring]

end

end MathlibExt.Analysis.CKMRVInterpolation.Internal
