/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.UniformlyChargedBallComplete
import Mathlib.Tactic.NormNum

namespace DomainsTest.Physics.UniformlyChargedBallComplete

open MeasureTheory Real WantedExt.Physics

/-- Positive nonzero test (`R = 2, Q = 16 * π, ε₀ = 1`): checks interior field at `x = (1, 0, 0)`
(`E x = (1 / 2) • x`), exterior field at `x = (4, 0, 0)` (`E x = (1 / 16) • x`), interior and
exterior potentials agreeing at the surface `x = (2, 0, 0)` (`φ = 2`), and `E = -∇φ`. -/
theorem test_uniformlyChargedBall_positive :
    let R : ℝ := 2
    let Q : ℝ := 16 * π
    let ε₀ : ℝ := 1
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun y => if ‖y‖ ≤ R then 3 * Q / (4 * π * R ^ 3) else 0
    let E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      (1 / (4 * π * ε₀)) • ∫ y, ρ y • (‖x - y‖ ^ 3)⁻¹ • (x - y)
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => 1 / (4 * π * ε₀) * ∫ y, ρ y / ‖x - y‖
    let xIn : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let xSurf : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
    let xOut : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 0, 0]
    E xIn = ((1 / 2 : ℝ) • xIn) ∧
    E xOut = ((1 / 16 : ℝ) • xOut) ∧
    φ xSurf = 2 ∧
    E xIn = -gradient φ xIn := by
  have h := uniformlyChargedBall_field (R := 2) (Q := 16 * π) (ε₀ := 1)
    (by norm_num) (by norm_num)
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hnIn : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hnSurf : ‖(WithLp.toLp 2 ![2, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  have hnOut : ‖(WithLp.toLp 2 ![4, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 4 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, h.2.2.2.2.2.2 _⟩
  · rw [h.2.1 _ (by rw [hnIn]; norm_num)]
    congr 1
    field_simp [hpi]
    norm_num
  · rw [h.2.2.1 _ (by rw [hnOut]; norm_num)]
    rw [hnOut]
    congr 1
    field_simp [hpi]
    norm_num
  · rw [h.2.2.2.2.1 _ (by rw [hnSurf]), hnSurf]
    field_simp [hpi]
    norm_num

/-- Genuine negative boundary test: dropping `0 < R` by setting `R = -1` (with `Q = 4 * π, ε₀ = 1`)
makes `{y | ‖y‖ ≤ -1} = ∅`, so `ρ = 0` identically and `φ x = 0`, violating the exterior formula
`φ (1, 0, 0) = Q / (4 * π * ε₀ * 1) = 1 ≠ 0` even though `R = -1 ≤ 1 = ‖(1, 0, 0)‖`. -/
theorem test_negative_radius_violates_exterior_potential :
    let R : ℝ := -1
    let Q : ℝ := 4 * π
    let ε₀ : ℝ := 1
    let ρ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      fun y => if ‖y‖ ≤ R then 3 * Q / (4 * π * R ^ 3) else 0
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => 1 / (4 * π * ε₀) * ∫ y, ρ y / ‖x - y‖
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    0 < ε₀ ∧ R ≤ ‖x‖ ∧ φ x ≠ Q / (4 * π * ε₀ * ‖x‖) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hnx : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  refine ⟨by norm_num, by rw [hnx]; norm_num, ?_⟩
  have hρ : ∀ y : EuclideanSpace ℝ (Fin 3),
      (if ‖y‖ ≤ (-1 : ℝ) then 3 * (4 * π) / (4 * π * (-1 : ℝ) ^ 3) else 0) = 0 := fun y =>
    ite_eq_right (by linarith [norm_nonneg y])
  simp only [hρ, zero_div, integral_zero, mul_zero, hnx]
  have h1 : (4 * π) / (4 * π * 1 * 1) = 1 := by field_simp [hpi]
  rw [h1]
  norm_num

end DomainsTest.Physics.UniformlyChargedBallComplete
