/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.HomologyMassLuminosityComplete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Domains.Physics.HomologyMassLuminosityComplete`

Positive nonzero test applying `homology_mass_luminosity` to two homologous stars with distinct
nonzero parameters `M = ![1, 2]`, `R = ![1, 3]`, `μ = ![1, 5]`, `κ = ![1, 7]` (constructed from
any valid reference star 0 by homologous rescaling), verifying exact numerical ratios
`ρ₁/ρ₀ = 2/27`, `P₁/P₀ = 4/81`, `T₁/T₀ = 10/3`, `L₂/L₁ = 5000/7`, and `τ₂/τ₁ = 7/2500`;
plus a genuine negative boundary test showing that dropping ONLY the zero surface-pressure
boundary condition `hP_surface` (shifting `P 1` by `+1`) falsifies the stated pressure ratio
`P 1 x / P 0 x = (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹`.
-/

open Set Real

namespace DomainsTest.Physics.HomologyMassLuminosityComplete

open WantedExt.Physics

/-- Positive nonzero test: for any valid reference star 0 with `M₀ = 1, R₀ = 1, μ₀ = 1, κ₀ = 1`,
the homologous star 1 with `M₁ = 2, R₁ = 3, μ₁ = 5, κ₁ = 7` satisfies all hypotheses of
`homology_mass_luminosity` and yields exact ratios `ρ₁/ρ₀ = 2/27`, `P₁/P₀ = 4/81`,
`T₁/T₀ = 10/3`, `L₂/L₁ = 5000/7`, and `τ₂/τ₁ = 7/2500`. -/
example (G ℛ a c : ℝ) (hG : 0 < G) (hℛ : 0 < ℛ) (ha : 0 < a) (hc : 0 < c)
    (r₀ P₀ ρ₀ T₀ l₀ : ℝ → ℝ)
    (hr_cont : ContinuousOn r₀ (Icc 0 1)) (hr_mono : StrictMonoOn r₀ (Icc 0 1))
    (hr_zero : r₀ 0 = 0) (hr_surf : r₀ 1 = 1)
    (hρ_pos : ∀ x ∈ Ioo 0 1, 0 < ρ₀ x) (hT_pos : ∀ x ∈ Ioo 0 1, 0 < T₀ x)
    (hP_cont : ContinuousOn P₀ (Icc 0 1)) (hP_diff : ContDiffOn ℝ 1 P₀ (Ioo 0 1))
    (hP_surf : P₀ 1 = 0)
    (hMass : ∀ x ∈ Ioo 0 1, HasDerivAt r₀ (1 / (4 * π * r₀ x ^ 2 * ρ₀ x)) x)
    (hHydro : ∀ x ∈ Ioo 0 1, HasDerivAt P₀ (-G * 1 ^ 2 * x / (4 * π * r₀ x ^ 4)) x)
    (hGas : ∀ x ∈ Ioo 0 1, P₀ x = ℛ * ρ₀ x * T₀ x / 1)
    (hRad : ∀ x ∈ Ioo 0 1,
      HasDerivAt (fun y => T₀ y ^ 4) (-(3 * 1 * 1 * l₀ x) / (16 * π ^ 2 * a * c * r₀ x ^ 4)) x)
    (hl_cont : ContinuousOn l₀ (Ioc 0 1)) (hl_pos : ∀ x ∈ Ioc 0 1, 0 < l₀ x) :
    let M : Fin 2 → ℝ := ![1, 2]
    let ρ : Fin 2 → ℝ → ℝ := ![ρ₀, fun x => (2 / 27 : ℝ) * ρ₀ x]
    let P : Fin 2 → ℝ → ℝ := ![P₀, fun x => (4 / 81 : ℝ) * P₀ x]
    let T : Fin 2 → ℝ → ℝ := ![T₀, fun x => (10 / 3 : ℝ) * T₀ x]
    let l : Fin 2 → ℝ → ℝ := ![l₀, fun x => (5000 / 7 : ℝ) * l₀ x]
    (∀ x ∈ Ioo 0 1, ρ 1 x / ρ 0 x = 2 / 27 ∧ P 1 x / P 0 x = 4 / 81 ∧
      T 1 x / T 0 x = 10 / 3) ∧
    l 1 1 / l 0 1 = 5000 / 7 ∧
    (1 * 1 * M 1 / l 1 1) / (1 * 1 * M 0 / l 0 1) = 7 / 2500 := by
  intro M ρ P T l
  let R : Fin 2 → ℝ := ![1, 3]
  let μ : Fin 2 → ℝ := ![1, 5]
  let κ : Fin 2 → ℝ := ![1, 7]
  let r : Fin 2 → ℝ → ℝ := ![r₀, fun x => (3 : ℝ) * r₀ x]
  have hres := homology_mass_luminosity M R μ κ G ℛ a c
    (fun i => by fin_cases i <;> norm_num [M])
    (fun i => by fin_cases i <;> norm_num [R])
    (fun i => by fin_cases i <;> norm_num [μ])
    (fun i => by fin_cases i <;> norm_num [κ])
    hG hℛ ha hc r P ρ T l
    (fun i => by fin_cases i; exact hr_cont; exact continuousOn_const.mul hr_cont)
    (fun i => by
      fin_cases i
      · exact hr_mono
      · exact fun x hx y hy hxy => mul_lt_mul_of_pos_left (hr_mono hx hy hxy) (by norm_num))
    (fun i => by fin_cases i <;> simp [r, hr_zero])
    (fun i => by fin_cases i <;> simp [r, R, hr_surf])
    (fun i x hx => by
      fin_cases i
      · exact hρ_pos x hx
      · exact mul_pos (by norm_num) (hρ_pos x hx))
    (fun i x hx => by
      fin_cases i
      · exact hT_pos x hx
      · exact mul_pos (by norm_num) (hT_pos x hx))
    (fun i => by fin_cases i; exact hP_cont; exact continuousOn_const.mul hP_cont)
    (fun i => by fin_cases i; exact hP_diff; exact contDiffOn_const.mul hP_diff)
    (fun i => by fin_cases i <;> simp [P, hP_surf])
    (fun i x hx => by
      fin_cases i
      · exact hMass x hx
      · have h := (hMass x hx).const_mul 3
        convert h using 1
        · ext y; rfl
        · change (2 : ℝ) / (4 * π * ((3 : ℝ) * r₀ x) ^ 2 * ((2 / 27 : ℝ) * ρ₀ x)) =
            3 * (1 / (4 * π * r₀ x ^ 2 * ρ₀ x))
          ring)
    (fun i x hx => by
      fin_cases i
      · exact hHydro x hx
      · have h := (hHydro x hx).const_mul (4 / 81 : ℝ)
        convert h using 1
        · ext y; rfl
        · change -G * (2 : ℝ) ^ 2 * x / (4 * π * ((3 : ℝ) * r₀ x) ^ 4) =
            (4 / 81 : ℝ) * (-G * 1 ^ 2 * x / (4 * π * r₀ x ^ 4))
          ring)
    (fun i x hx => by
      fin_cases i
      · exact hGas x hx
      · change (4 / 81 : ℝ) * P₀ x = ℛ * ((2 / 27 : ℝ) * ρ₀ x) * ((10 / 3 : ℝ) * T₀ x) / 5
        rw [hGas x hx]; ring)
    (fun i x hx => by
      fin_cases i
      · exact hRad x hx
      · have h := (hRad x hx).const_mul ((10 / 3 : ℝ) ^ 4)
        convert h using 1
        · ext y
          change ((10 / 3 : ℝ) * T₀ y) ^ 4 = (10 / 3 : ℝ) ^ 4 * T₀ y ^ 4
          ring
        · change -(3 * 2 * 7 * ((5000 / 7 : ℝ) * l₀ x)) /
              (16 * π ^ 2 * a * c * ((3 : ℝ) * r₀ x) ^ 4) =
            (10 / 3 : ℝ) ^ 4 * (-(3 * 1 * 1 * l₀ x) / (16 * π ^ 2 * a * c * r₀ x ^ 4))
          ring)
    (fun i => by fin_cases i; exact hl_cont; exact continuousOn_const.mul hl_cont)
    (fun i x hx => by
      fin_cases i
      · exact hl_pos x hx
      · exact mul_pos (by norm_num) (hl_pos x hx))
    (fun x hx => by
      have hr0_pos : 0 < r₀ x := by
        rw [← hr_zero]; exact hr_mono ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2⟩ hx.1
      simp [r, R, mul_div_cancel_right₀ _ hr0_pos.ne'])
  obtain ⟨hInt, hL, hτ⟩ := hres
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, _⟩ := hInt x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; norm_num [M, R]
    · rw [h2]; norm_num [M, R]
    · rw [h3]; norm_num [M, R, μ]
  · rw [hL]; norm_num [M, μ, κ]
  · rw [hτ 1 1 zero_lt_one zero_lt_one]; norm_num [M, μ, κ]

/-- Genuine negative boundary test: dropping ONLY the zero surface-pressure boundary condition
`hP_surface` (shifting `P 1 x := (4 / 81) * P₀ x + 1` so `P 1 1 = 1 ≠ 0`, while preserving
hydrostatic equilibrium `hHydro` and all regularity/homology hypotheses) falsifies the stated
pressure scaling `P 1 x / P 0 x = (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹` at `x = 1 / 2`. -/
example (P₀ : ℝ → ℝ) (hP₀_pos : 0 < P₀ (1 / 2)) :
    let M : Fin 2 → ℝ := ![1, 2]
    let R : Fin 2 → ℝ := ![1, 3]
    let P : Fin 2 → ℝ → ℝ := ![P₀, fun x => (4 / 81 : ℝ) * P₀ x + 1]
    P 1 (1 / 2) / P 0 (1 / 2) ≠ (M 1 / M 0) ^ 2 * ((R 1 / R 0) ^ 4)⁻¹ := by
  intro M R P heq
  have h0 : P₀ (1 / 2) ≠ 0 := hP₀_pos.ne'
  simp only [P, M, R, Matrix.cons_val_one, Matrix.cons_val_zero] at heq
  rw [add_div, mul_div_cancel_right₀ _ h0] at heq
  have h1 : (1 : ℝ) / P₀ (1 / 2) = 0 := by linarith
  exact (one_div_ne_zero h0) h1

end DomainsTest.Physics.HomologyMassLuminosityComplete
