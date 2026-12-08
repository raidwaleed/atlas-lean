/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.SpectralRadiusMGFConvexComplete
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for `MathlibExt.LinearAlgebra.SpectralRadiusMGFConvexComplete` -/

open MeasureTheory ProbabilityTheory
open WantedExt.LinearAlgebra.SpectralRadiusMGFConvexWanted

namespace MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvexComplete

/-- Positive nonzero test: for `n = Fin 2`, deterministic `X = !![1, 0; 0, -1]` on `Unit` with
`μ = Measure.dirac ()`, and nonnegative `c = !![2, 1; 1, 2]`, the common MGF domain contains `0`,
`1`, `2`, and the spectral radius is convex: `ρ(A 1) ≤ (1/2) ρ(A 0) + (1/2) ρ(A 2)`. -/
example :
    let μ : Measure Unit := Measure.dirac ()
    let X : Fin 2 → Fin 2 → Unit → ℝ := fun i j _ => !![1, 0; 0, -1] i j
    let c : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun z i j => c i j * mgf (X i j) μ z
    (spectralRadius ℂ ((A 1).map (algebraMap ℝ ℂ))).toReal ≤
      (1 / 2 : ℝ) * (spectralRadius ℂ ((A 0).map (algebraMap ℝ ℂ))).toReal +
        (1 / 2 : ℝ) * (spectralRadius ℂ ((A 2).map (algebraMap ℝ ℂ))).toReal := by
  intro μ X c A
  have hX : ∀ i j, Measurable (X i j) := fun _ _ => measurable_const
  have hc : ∀ i j, 0 ≤ c i j := fun i j => by fin_cases i <;> fin_cases j <;> norm_num [c]
  have hmain := convexOn_spectralRadius_mgf μ X hX c hc
  have hmem : ∀ z : ℝ, ∀ i j, z ∈ integrableExpSet (X i j) μ := fun z i j => by
    simp [integrableExpSet, μ]
  have hconv := hmain.2.2 (hmem 0) (hmem 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) * (0 : ℝ) + (1 / 2 : ℝ) * (2 : ℝ) = 1 := by norm_num
  simp only [smul_eq_mul, hmid] at hconv
  exact hconv

private lemma det_sub_companion (r : ℝ) (z : ℂ) :
    (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z -
      (!![1, 1; -r, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)).det =
      z ^ 2 - z + (r : ℂ) := by
  rw [Matrix.det_fin_two]
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal]
  ring

private lemma spectralRadius_companion_le {r B : ℝ} (hB : 0 ≤ B)
    (hroots : ∀ z : ℂ, z ^ 2 - z + (r : ℂ) = 0 → ‖z‖ ≤ B) :
    (spectralRadius ℂ ((!![1, 1; -r, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))).toReal
      ≤ B := by
  have hle : spectralRadius ℂ
      ((!![1, 1; -r, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) ≤ ENNReal.ofReal B := by
    rw [spectralRadius]
    refine iSup₂_le fun z hz => ?_
    rw [quasispectrum_eq_spectrum_union_zero] at hz
    rcases hz with hz | rfl
    · rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        det_sub_companion] at hz
      have hnorm : ‖z‖ ≤ B := hroots z hz
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal hnorm
    · simp
  calc (spectralRadius ℂ
        ((!![1, 1; -r, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))).toReal
      ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = B := ENNReal.toReal_ofReal hB

open scoped Matrix.Norms.Operator in
private lemma le_spectralRadius_companion {r z0 : ℝ} (hz0 : 0 ≤ z0)
    (hroot : (z0 : ℂ) ^ 2 - (z0 : ℂ) + (r : ℂ) = 0) :
    z0 ≤ (spectralRadius ℂ
      ((!![1, 1; -r, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ))).toReal := by
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (!![1, 1; -r, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)
  have hmem : (z0 : ℂ) ∈ spectrum ℂ M := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      det_sub_companion]
    exact hroot
  have hle : ENNReal.ofReal z0 ≤ spectralRadius ℂ M := by
    have hqmem : (z0 : ℂ) ∈ quasispectrum ℂ M := by
      rw [quasispectrum_eq_spectrum_union_zero]
      exact Or.inl hmem
    have h1 : (‖(z0 : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ M :=
      le_iSup₂ (f := fun z (_ : z ∈ quasispectrum ℂ M) => (‖z‖₊ : ENNReal)) (z0 : ℂ) hqmem
    rwa [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hz0] at h1
  have hne : spectralRadius ℂ M ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (spectralRadius_le_nnNorm M) ENNReal.coe_lt_top)
  calc z0 = (ENNReal.ofReal z0).toReal := (ENNReal.toReal_ofReal hz0).symm
    _ ≤ (spectralRadius ℂ M).toReal := ENNReal.toReal_mono hne hle

/-- Negative boundary test: dropping ONLY `hc : ∀ i j, 0 ≤ c i j` by taking
`c = !![1, 1; -1, 0]` and deterministic `X = !![0, 0; 1, 0]` on `Unit` with `μ = Measure.dirac ()`
yields `A z = !![1, 1; -exp z, 0]`, whose spectral radius violates convexity at
`x = -log 16`, `y = -log 4`, midpoint `-log 8`:
`ρ(A (-log 8)) ≥ (2 + √2) / 4 > (4 + √3) / 8 ≥ (1/2) ρ(A (-log 16)) + (1/2) ρ(A (-log 4))`. -/
example :
    let μ : Measure Unit := Measure.dirac ()
    let X : Fin 2 → Fin 2 → Unit → ℝ := fun i j _ => !![0, 0; 1, 0] i j
    let c : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, 0]
    let I : Set ℝ := {z | ∀ i j, z ∈ integrableExpSet (X i j) μ}
    let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun z i j => c i j * mgf (X i j) μ z
    (∀ i j, Measurable (X i j)) ∧
    ¬ ConvexOn ℝ I (fun z => (spectralRadius ℂ ((A z).map (algebraMap ℝ ℂ))).toReal) := by
  intro μ X c I A
  refine ⟨fun _ _ => measurable_const, ?_⟩
  intro hconv
  have hmem : ∀ z : ℝ, z ∈ I := fun z i j => by simp [integrableExpSet, μ]
  have hA_eq : ∀ z : ℝ, A z = !![1, 1; -Real.exp z, 0] := by
    intro z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, c, X, mgf, μ]
  let x : ℝ := -Real.log 16
  let y : ℝ := -Real.log 4
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = -Real.log 8 := by
    simp only [x, y, smul_eq_mul]
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hineq := hconv.2 (hmem x) (hmem y) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hineq
  simp only [smul_eq_mul] at hineq
  have hexp_x : Real.exp x = 1 / 16 := by
    simp only [x, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 16), one_div]
  have hexp_y : Real.exp y = 1 / 4 := by
    simp only [y, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
  have hexp_m : Real.exp (-Real.log 8) = 1 / 8 := by
    simp only [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8), one_div]
  have hρx : (spectralRadius ℂ ((A x).map (algebraMap ℝ ℂ))).toReal ≤ (2 + Real.sqrt 3) / 4 := by
    rw [hA_eq x, hexp_x]
    refine spectralRadius_companion_le (by positivity) fun z hz => ?_
    have hfac : (z - (((2 + Real.sqrt 3) / 4 : ℝ) : ℂ)) *
        (z - (((2 - Real.sqrt 3) / 4 : ℝ) : ℂ)) = 0 := by
      have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      push_cast at hz ⊢
      linear_combination hz - (1 / 16 : ℂ) * hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [sub_eq_zero.mp h2, Complex.norm_real, Real.norm_eq_abs]
      have hlt : Real.sqrt 3 < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      rw [abs_of_nonneg (by linarith)]
      linarith [Real.sqrt_nonneg 3]
  have hρy : (spectralRadius ℂ ((A y).map (algebraMap ℝ ℂ))).toReal ≤ 1 / 2 := by
    rw [hA_eq y, hexp_y]
    refine spectralRadius_companion_le (by norm_num) fun z hz => ?_
    have hfac : (z - (1 / 2 : ℂ)) ^ 2 = 0 := by
      push_cast at hz
      linear_combination hz
    have hEq : z = (1 / 2 : ℂ) := sub_eq_zero.mp (sq_eq_zero_iff.mp hfac)
    rw [hEq]
    norm_num
  have hρm : (2 + Real.sqrt 2) / 4 ≤
      (spectralRadius ℂ ((A (-Real.log 8)).map (algebraMap ℝ ℂ))).toReal := by
    rw [hA_eq (-Real.log 8), hexp_m]
    refine le_spectralRadius_companion (by positivity) ?_
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    push_cast
    linear_combination (1 / 16 : ℂ) * hsq
  have hsqrt_gap : Real.sqrt 3 < 2 * Real.sqrt 2 := by
    have hsq : Real.sqrt 3 ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 2]
  linarith

end MathlibExtTest.LinearAlgebra.SpectralRadiusMGFConvexComplete
