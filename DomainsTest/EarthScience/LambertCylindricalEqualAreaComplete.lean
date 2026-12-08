/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.EarthScience.LambertCylindricalEqualAreaComplete
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.EarthScience.LambertCylindricalEqualAreaComplete`

Positive test on a concrete spherical cell (`R = 2`, `φ ∈ [0, π/6]`, `λ ∈ [0, π/2]`,
exact area `π > 0`), plus a genuine negative boundary test showing that dropping
`φ₂ < π/2` (allowing the north pole `φ₂ = π/2`) breaks injectivity of `P` on `D`.
-/

namespace DomainsTest.EarthScience.LambertCylindricalEqualAreaComplete

open MeasureTheory
open WantedExt.EarthScience

/-- Positive test (`R = 2`, `φ ∈ [0, π/6]`, `λ ∈ [0, π/2]`, `c = -π/4`, `lam₀ = 0`):
both `areaS` and `areaQ` equal `π > 0`. -/
example :
    let Q : Set (ℝ × ℝ) :=
      Set.Icc ((2 : ℝ) * (0 - 0)) (2 * (Real.pi / 2 - 0)) ×ˢ
        Set.Icc (2 * Real.sin 0) (2 * Real.sin (Real.pi / 6))
    volume.real Q = Real.pi ∧ 0 < volume.real Q := by
  intro Q
  have h := lambert_cylindrical_equal_area 2 (-Real.pi / 4) 0 0 (Real.pi / 6) 0 (Real.pi / 2)
    (by norm_num) (by linarith [Real.pi_pos]) (by positivity)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by positivity)
    (by linarith [Real.pi_pos])
  have hQ : volume.real Q =
      (2 : ℝ) ^ 2 * (Real.pi / 2 - 0) * (Real.sin (Real.pi / 6) - Real.sin 0) :=
    h.2.2.2.2.2.2.2.1
  rw [hQ, Real.sin_pi_div_six, Real.sin_zero]
  exact ⟨by ring, by linarith [Real.pi_pos]⟩

/-- Genuine negative boundary test: dropping `φ₂ < π / 2` to include the north pole
`φ₂ = π / 2` (`R = 1, φ₁ = 0, lam₁ = 0, lam₂ = 1`) makes `P (π / 2, 0) = P (π / 2, 1)`,
refuting `Set.InjOn P D`. -/
example :
    let D : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (Real.pi / 2) ×ˢ Set.Icc (0 : ℝ) 1
    let P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
      WithLp.toLp 2 ![1 * Real.cos p.1 * Real.cos p.2,
        1 * Real.cos p.1 * Real.sin p.2, 1 * Real.sin p.1]
    ¬ Set.InjOn P D := by
  intro D P hinj
  have hp : (Real.pi / 2, (0 : ℝ)) ∈ D := ⟨⟨by positivity, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
  have hq : (Real.pi / 2, (1 : ℝ)) ∈ D := ⟨⟨by positivity, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩
  have heq : P (Real.pi / 2, 0) = P (Real.pi / 2, 1) := by
    simp [P, Real.cos_pi_div_two]
  have h := congrArg Prod.snd (hinj hp hq heq)
  norm_num at h

end DomainsTest.EarthScience.LambertCylindricalEqualAreaComplete
