/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.AffineSlaterDualityComplete
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.Analysis.Convex.AffineSlaterDualityComplete` -/

open MathlibExt.Analysis.Convex.LagrangeDuality

namespace MathlibExtTest.Analysis.Convex.AffineSlaterDualityComplete

/-- Positive nonzero test: minimize `x₀² + x₁²` over `ℝ²` subject to `x₀ + x₁ = 2`, affine
inequality `-x₀ ≤ 0`, and nonlinear convex inequality `(x₀ - 1)² - 1 ≤ 0`. At the Slater point
`(1, 1)`, strong duality gives `d = p* = 2` and the mixed dual optimum is attained. -/
example :
    let D : Set (Fin 2 → ℝ) := Set.univ
    let f₀ : (Fin 2 → ℝ) → ℝ := fun x => (x 0) ^ 2 + (x 1) ^ 2
    let f : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun x => -x 0, fun x => (x 0 - 1) ^ 2 - 1]
    let A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
      { toFun := fun x => ![x 0 + x 1]
        map_add' := fun x y => by ext i; fin_cases i; simp; ring
        map_smul' := fun c x => by ext i; fin_cases i; simp; ring }
    let b : Fin 1 → ℝ := ![2]
    let a := fun x => A x - b
    mixedDualValue D f₀ f a = (2 : EReal) ∧
      ∃ (μ : Fin 2 → ℝ) (ν : Fin 1 → ℝ), 0 ≤ μ ∧
        mixedDualFunction D f₀ f a μ ν = (2 : EReal) := by
  intro D f₀ f A b a
  have hf₀ : ConvexOn ℝ D f₀ := by
    refine ⟨convex_univ, fun x _ y _ c₁ c₂ hc₁ hc₂ hsum => ?_⟩
    simp only [f₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : (c₁ * x 0 + c₂ * y 0) ^ 2 ≤ c₁ * (x 0) ^ 2 + c₂ * (y 0) ^ 2 := by
      have hdiff : c₁ * (x 0) ^ 2 + c₂ * (y 0) ^ 2 - (c₁ * x 0 + c₂ * y 0) ^ 2 =
          c₁ * c₂ * (x 0 - y 0) ^ 2 := by
        have : c₁ = 1 - c₂ := by linarith
        rw [this]; ring
      nlinarith [mul_nonneg hc₁ hc₂, sq_nonneg (x 0 - y 0)]
    have h2 : (c₁ * x 1 + c₂ * y 1) ^ 2 ≤ c₁ * (x 1) ^ 2 + c₂ * (y 1) ^ 2 := by
      have hdiff : c₁ * (x 1) ^ 2 + c₂ * (y 1) ^ 2 - (c₁ * x 1 + c₂ * y 1) ^ 2 =
          c₁ * c₂ * (x 1 - y 1) ^ 2 := by
        have : c₁ = 1 - c₂ := by linarith
        rw [this]; ring
      nlinarith [mul_nonneg hc₁ hc₂, sq_nonneg (x 1 - y 1)]
    linarith
  have hf : ∀ i : Fin 2, ConvexOn ℝ D (f i) := by
    intro i
    fin_cases i
    · refine ⟨convex_univ, fun x _ y _ c₁ c₂ _ _ _ => ?_⟩
      change -(c₁ * x 0 + c₂ * y 0) ≤ c₁ * -x 0 + c₂ * -y 0
      linarith
    · refine ⟨convex_univ, fun x _ y _ c₁ c₂ hc₁ hc₂ hsum => ?_⟩
      change (c₁ * x 0 + c₂ * y 0 - 1) ^ 2 - 1 ≤
        c₁ * ((x 0 - 1) ^ 2 - 1) + c₂ * ((y 0 - 1) ^ 2 - 1)
      have hdiff : c₁ * ((x 0 - 1) ^ 2 - 1) + c₂ * ((y 0 - 1) ^ 2 - 1) -
          ((c₁ * x 0 + c₂ * y 0 - 1) ^ 2 - 1) = c₁ * c₂ * (x 0 - y 0) ^ 2 := by
        have : c₁ = 1 - c₂ := by linarith
        rw [this]; ring
      nlinarith [mul_nonneg hc₁ hc₂, sq_nonneg (x 0 - y 0)]
  let affine : Set (Fin 2) := {0}
  have haff : ∀ i ∈ affine, ∃ g : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ, Set.EqOn (f i) g D := by
    intro i hi
    have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
    subst hi0
    refine ⟨(-(LinearMap.proj (R := ℝ) (0 : Fin 2))).toAffineMap, fun x _ => ?_⟩
    simp [f]
  have hslater : ∃ x ∈ intrinsicInterior ℝ D, A x = b ∧
      (∀ i ∈ affine, f i x ≤ 0) ∧ (∀ i ∉ affine, f i x < 0) := by
    refine ⟨![1, 1], ?_, ?_, ?_, ?_⟩
    · simp [D]
    · ext i; fin_cases i; simp [A, b]; norm_num
    · intro i hi
      have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
      subst hi0
      simp [f]
    · intro i hi
      fin_cases i
      · exact absurd rfl hi
      · simp [f]
  obtain ⟨hd_eq, hatt⟩ := mixedDualValue_eq_and_attained_of_slater A b affine hf₀ hf haff hslater
  have hp_eq : primalValue {x ∈ D | a x = 0} f₀ f = (2 : EReal) := by
    apply le_antisymm
    · refine le_trans (iInf₂_le ![1, 1] ?_) ?_
      · refine ⟨⟨trivial, ?_⟩, fun i => ?_⟩
        · ext j; fin_cases j; simp [a, A, b]; norm_num
        · fin_cases i <;> simp [f]
      · have hval : f₀ ![1, 1] = 2 := by norm_num [f₀]
        rw [hval]
        exact le_rfl
    · refine le_iInf₂ fun x hx => ?_
      have hsum : x 0 + x 1 = 2 := by
        have h0 := congrFun hx.1.2 0
        simp only [a, A, b, Pi.sub_apply, Pi.zero_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.cons_val_zero] at h0
        linarith
      have hge : (2 : ℝ) ≤ f₀ x := by
        simp only [f₀]
        nlinarith [sq_nonneg (x 0 - x 1)]
      exact EReal.coe_le_coe_iff.mpr hge
  have hd2 : mixedDualValue D f₀ f a = (2 : EReal) := hd_eq.trans hp_eq
  refine ⟨hd2, ?_⟩
  obtain ⟨μ, ν, hμ, hEq⟩ := hatt (by rw [hd2]; exact EReal.bot_lt_coe 2)
  exact ⟨μ, ν, hμ, hEq.trans hd2⟩

/-- Negative boundary test (Boyd–Vandenberghe §5.2.3): dropping ONLY `hslater` on the convex
problem `min e^{-x₀}` subject to `x₀² / x₁ ≤ 0` over `D = {x ∈ ℝ² | 0 < x₁}` (with `affine = ∅`)
gives a strictly positive duality gap (`d ≤ 0 < 1 = p*`), refuting strong duality. -/
example :
    let D : Set (Fin 2 → ℝ) := {x | 0 < x 1}
    let f₀ : (Fin 2 → ℝ) → ℝ := fun x => Real.exp (-x 0)
    let f : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ x => (x 0) ^ 2 / x 1
    let A : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 0 → ℝ) := 0
    let b : Fin 0 → ℝ := Fin.elim0
    let a := fun x => A x - b
    ConvexOn ℝ D f₀ ∧ (∀ i, ConvexOn ℝ D (f i)) ∧
      mixedDualValue D f₀ f a ≠ primalValue {x ∈ D | a x = 0} f₀ f := by
  intro D f₀ f A b a
  have hD_conv : Convex ℝ D := by
    intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    have hx1 : 0 < x 1 := hx
    have hy1 : 0 < y 1 := hy
    change 0 < c₁ * x 1 + c₂ * y 1
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁'
    · have hc₂1 : c₂ = 1 := by linarith
      subst hc₂1; simpa using hy1
    · nlinarith [hx1, hy1]
  have hf₀ : ConvexOn ℝ D f₀ := by
    refine ⟨hD_conv, fun x _ y _ c₁ c₂ hc₁ hc₂ hsum => ?_⟩
    have hexp := convexOn_exp.2 (Set.mem_univ (-x 0)) (Set.mem_univ (-y 0)) hc₁ hc₂ hsum
    simp only [f₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hexp ⊢
    have harg : -(c₁ * x 0 + c₂ * y 0) = c₁ * -x 0 + c₂ * -y 0 := by ring
    rwa [harg]
  have hf : ∀ i : Fin 1, ConvexOn ℝ D (f i) := by
    intro _
    refine ⟨hD_conv, fun x hx y hy c₁ c₂ hc₁ hc₂ hsum => ?_⟩
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hx1 : 0 < x 1 := hx
    have hy1 : 0 < y 1 := hy
    have hden : 0 < c₁ * x 1 + c₂ * y 1 := hD_conv hx hy hc₁ hc₂ hsum
    rw [div_le_iff₀ hden]
    have hdiff : (c₁ * ((x 0) ^ 2 / x 1) + c₂ * ((y 0) ^ 2 / y 1)) * (c₁ * x 1 + c₂ * y 1) -
        (c₁ * x 0 + c₂ * y 0) ^ 2 =
        c₁ * c₂ * (x 0 * y 1 - y 0 * x 1) ^ 2 / (x 1 * y 1) := by
      field_simp [ne_of_gt hx1, ne_of_gt hy1]
      ring
    have hnonneg : 0 ≤ c₁ * c₂ * (x 0 * y 1 - y 0 * x 1) ^ 2 / (x 1 * y 1) := by positivity
    exact sub_nonneg.mp (hdiff.symm ▸ hnonneg)
  refine ⟨hf₀, hf, ?_⟩
  have hp_ge : (1 : EReal) ≤ primalValue {x ∈ D | a x = 0} f₀ f := by
    refine le_iInf₂ fun x hx => ?_
    have hx1 : 0 < x 1 := hx.1.1
    have hle0 : (x 0) ^ 2 / x 1 ≤ 0 := hx.2 0
    have hsq0 : (x 0) ^ 2 ≤ 0 := (div_le_iff₀ hx1).mp hle0 |>.trans_eq (zero_mul _)
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    simp [f₀, hx0]
  have hd_le : mixedDualValue D f₀ f a ≤ (0 : EReal) := by
    refine iSup_le fun μ => iSup_le fun hμ => iSup_le fun ν => ?_
    have hle_eps : ∀ ε : ℝ, 0 < ε → mixedDualFunction D f₀ f a μ ν ≤ (ε : EReal) := by
      intro ε hε
      let t : ℝ := max (Real.log (2 / ε)) (2 * μ 0 / ε) + 1
      have ht_pos : 0 < t := by
        have : 0 ≤ max (Real.log (2 / ε)) (2 * μ 0 / ε) :=
          le_trans (div_nonneg (mul_nonneg (by norm_num) (hμ 0)) (le_of_lt hε)) (le_max_right _ _)
        linarith
      have hxD : (![t, t ^ 3] : Fin 2 → ℝ) ∈ D := by
        change 0 < t ^ 3
        positivity
      refine le_trans (iInf₂_le ![t, t ^ 3] hxD) ?_
      rw [EReal.coe_le_coe_iff]
      unfold lagrangian
      simp only [Fin.sum_univ_zero, add_zero, Fin.sum_univ_one, f₀, f, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hexp_le : Real.exp (-t) ≤ ε / 2 := by
        have hlog : Real.log (2 / ε) ≤ t := le_trans (le_max_left _ _) (by linarith)
        have h1 : 2 / ε ≤ Real.exp t := by
          rw [← Real.exp_log (by positivity : 0 < 2 / ε)]
          exact Real.exp_le_exp.mpr hlog
        rw [Real.exp_neg]
        have h2 : (Real.exp t)⁻¹ ≤ (2 / ε)⁻¹ := inv_anti₀ (by positivity) h1
        simpa [one_div, inv_div] using h2
      have hfrac_le : μ 0 * (t ^ 2 / t ^ 3) ≤ ε / 2 := by
        have ht_ge : 2 * μ 0 / ε ≤ t := le_trans (le_max_right _ _) (by linarith)
        have hsimp : t ^ 2 / t ^ 3 = 1 / t := by field_simp [ne_of_gt ht_pos]
        rw [hsimp, mul_one_div, div_le_iff₀ ht_pos]
        have := (div_le_iff₀ hε).mp ht_ge
        linarith
      linarith
    cases hg : mixedDualFunction D f₀ f a μ ν with
    | bot => exact bot_le
    | top =>
      have h1 := hle_eps 1 one_pos
      rw [hg] at h1
      exact absurd h1 (not_le.mpr (EReal.coe_lt_top 1))
    | coe r =>
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
      by_contra! hr
      have h1 := hle_eps (r / 2) (by linarith)
      rw [hg, EReal.coe_le_coe_iff] at h1
      linarith
  intro hEq
  rw [hEq] at hd_le
  have h10 : (1 : EReal) ≤ (0 : EReal) := hp_ge.trans hd_le
  exact not_le.mpr (EReal.coe_lt_coe_iff.mpr (by norm_num : (0 : ℝ) < 1)) h10

end MathlibExtTest.Analysis.Convex.AffineSlaterDualityComplete
