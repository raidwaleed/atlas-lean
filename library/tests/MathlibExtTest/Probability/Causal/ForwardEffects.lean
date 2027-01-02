/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Causal.ForwardEffects
import Mathlib.Tactic.NormNum

open MeasureTheory MathlibExt
open scoped ENNReal

namespace MathlibExtTest.ForwardEffects

/-- With a Boolean mediator, the forward indirect effect keeps treatment at `false`. -/
example (g h : Bool → ℝ) :
    let R := fun r z => g r + h z
    R true true - R false false =
      (R true false - R false false) + (R false true - R false false) := by
  intro R
  have H := (mediation_interaction_discrepancy (Measure.dirac false)).1 false true
    (fun r _ => r) (fun r _ => R r r) (fun r z _ => R r z) g h (fun _ => 0) fun r _ =>
      ⟨Integrable.of_finite, rfl, fun _ _ => Integrable.of_finite, fun _ _ => (add_zero _).symm⟩
  simpa only [integral_dirac] using H

/-- The change from one to three has a nonzero discrepancy with a negative interaction.
The indirect term uses `R 1 3`, not the total effect minus the direct effect. -/
example :
    let R := fun r z : ℝ => -2 * r * (z + 1)
    let total := R 3 3 - R 1 1
    let direct := R 3 1 - R 1 1
    let indirect := R 1 3 - R 1 1
    total - direct - indirect = -8 ∧ total ≠ direct + indirect := by
  intro R total direct indirect
  let μ := Measure.dirac true
  let Z := fun r : ℝ => fun _ : Bool => r
  let Y := fun r => fun _ : Bool => R r r
  let F := fun r z => fun _ : Bool => R r z
  have crit := natural_effect_additivity_iff μ 1 3 Z Y F fun _ _ =>
    ⟨Integrable.of_finite, rfl, fun _ _ => Integrable.of_finite⟩
  have H := (mediation_interaction_discrepancy.{0, 0, 0} μ).2 1 3 (-2) Z Y F
    (fun r => -2 * r) 0 0 fun r _ =>
      ⟨Integrable.of_finite, rfl, Integrable.of_finite, fun _ _ => Integrable.of_finite,
        by simp [F, R, mul_add, add_comm]⟩
  constructor
  · have hd := H.1
    rw [show (-8 : ℝ) = -2 * (3 - 1) * (3 - 1) by norm_num]
    simpa only [μ, integral_dirac] using hd
  · have hn := crit.2.2.1
    simp only [μ, integral_dirac] at hn
    exact hn.not.mpr (by norm_num [F, Y, R, Z])

/-- Two equiprobable units exchange mediator values. The means agree although the two
mediators differ at every unit. -/
example :
    let μ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)
    let Z := fun r : ℝ => fun u : Bool => if u then r else 1 - r
    (∀ u, Z 0 u ≠ Z 1 u) ∧
      (∫ u, 1 * Z 1 u ∂μ) - (∫ u, 0 * Z 0 u ∂μ) -
        ((∫ u, 1 * Z 0 u ∂μ) - (∫ u, 0 * Z 0 u ∂μ)) -
        ((∫ u, 0 * Z 1 u ∂μ) - (∫ u, 0 * Z 0 u ∂μ)) = 0 := by
  intro μ Z
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have H := (mediation_interaction_discrepancy.{0, 0, 0} μ).2 0 1 1 Z (fun r u => r * Z r u)
    (fun r z _ => r * z) 0 0 0 fun _ _ =>
      ⟨Integrable.of_finite, rfl, Integrable.of_finite, fun _ _ => Integrable.of_finite,
        by simp⟩
  refine ⟨by intro u; cases u <;> simp [Z], H.2 ?_⟩
  simp only [μ, integral_smul_measure, integral_add_measure Integrable.of_finite
    Integrable.of_finite, integral_dirac]
  simp [Z]

end MathlibExtTest.ForwardEffects
