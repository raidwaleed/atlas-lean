/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ComptonScattering
import Mathlib.Tactic.NormNum

open Set Real InnerProductGeometry

namespace WantedExt.Physics.Test

/-- Positive test for `compton_scattering_energy` at right-angle scattering (`θ = π / 2`) with
`m = c = h = E = 1`, `E' = 1 / 2`, `e = (1, 0, 0)`, `e' = (0, 1, 0)`, and `pₑ = (1, -1 / 2, 0)`:
verifies `E' = 1 / 2`, Compton wavelength shift `1`, recoil kinetic energy `1 / 2`, and strict
monotonicity on `[0, π]`. -/
example :
    let pₑ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -(1 / 2), 0]
    (1 / 2 : ℝ) = 1 / (1 + (1 / (1 * 1 ^ 2)) * (1 - cos (π / 2))) ∧
    1 * 1 / (1 / 2 : ℝ) - 1 * 1 / 1 = 1 / (1 * 1) * (1 - cos (π / 2)) ∧
    √((1 * 1 ^ 2) ^ 2 + 1 ^ 2 * ‖pₑ‖ ^ 2) - 1 * 1 ^ 2 = 1 - 1 / 2 ∧
    StrictMonoOn (fun φ : ℝ => 1 - 1 / (1 + (1 / (1 * 1 ^ 2)) * (1 - cos φ))) (Icc 0 π) := by
  let e : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let pₑ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -(1 / 2), 0]
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e, Fin.sum_univ_three]
  have he' : ‖e'‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e', Fin.sum_univ_three]
  have hpe_sq : ‖pₑ‖ ^ 2 = 5 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [pₑ, Fin.sum_univ_three]
    norm_num
  have hangle : angle e e' = π / 2 := by
    rw [angle, he, he', mul_one, div_one]
    have hinner : @inner ℝ _ _ e e' = 0 := by
      simp [e, e', EuclideanSpace.inner_eq_star_dotProduct]
    rw [hinner, Real.arccos_zero]
  have hEnergy : (1 : ℝ) + 1 * 1 ^ 2 = 1 / 2 + √((1 * 1 ^ 2) ^ 2 + 1 ^ 2 * ‖pₑ‖ ^ 2) := by
    rw [hpe_sq]
    have hsq : √((1 * 1 ^ 2) ^ 2 + 1 ^ 2 * (5 / 4 : ℝ)) = 3 / 2 := by
      rw [show (1 * 1 ^ 2) ^ 2 + 1 ^ 2 * (5 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  have hMomentum : ((1 : ℝ) / 1) • e = ((1 / 2 : ℝ) / 1) • e' + pₑ := by
    ext i
    fin_cases i <;> simp [e, e', pₑ]
  have hres := compton_scattering_energy (m := 1) (c := 1) (h := 1) (E := 1) (E' := 1 / 2)
    (θ := π / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    e e' pₑ he he' ⟨by positivity, by linarith [Real.pi_pos]⟩ hangle hEnergy hMomentum
  exact ⟨hres.1.1, hres.2.1, hres.2.2.1, hres.2.2.2.2⟩

/-- Negative boundary test: dropping only momentum conservation (`hMomentum`) while keeping
energy conservation (`1 + 1 = 1 + √(1 + 0)` with `E = E' = 1`, `pₑ = 0`, `θ = π / 2`) and all
positivity/unit-vector hypotheses, the Compton energy relation fails (`1 ≠ 1 / 2`). -/
example :
    ¬ ((1 : ℝ) = 1 / (1 + (1 / (1 * 1 ^ 2)) * (1 - cos (π / 2)))) := by
  simp [Real.cos_pi_div_two]

end WantedExt.Physics.Test
