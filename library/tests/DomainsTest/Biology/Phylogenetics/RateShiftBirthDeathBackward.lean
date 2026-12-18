/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.RateShiftBirthDeathBackward
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for `Domains.Biology.Phylogenetics.RateShiftBirthDeathBackward`

Positive and negative boundary tests for `backward_equations`.
-/

namespace DomainsTest.Biology.Phylogenetics.RateShiftBirthDeathBackward

open MeasureTheory Set
open scoped unitInterval NNReal ENNReal
open WantedExt.Biology.RateShiftBirthDeathWanted

#print axioms WantedExt.Biology.RateShiftBirthDeathWanted.backward_equations

/-- Positive nonzero test: for `Regime = Unit` with zero rates (`birth = 0`, `death = 0`,
`η = 0`) and sampling fraction `f = 1 / 2`, `E` is `1 / 2` at `t = 0` and `D () 0 [] = 1 / 2`. -/
theorem backward_equations_zero_rates_nonzero_sampling :
    let ν : Measure Unit := Measure.dirac ()
    let birth : Unit → ℝ≥0 := fun _ => 0
    let death : Unit → ℝ≥0 := fun _ => 0
    let η : ℝ≥0 := 0
    let f : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let D : Unit → ℝ → List ℝ → ℝ := fun _ _ h => if h.isEmpty then (1 / 2 : ℝ) else 0
    (∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
        ∃ d g, truncatedSample birth death η f u d 0 i t = some g) →
      IsLikelihood ν birth death η f D →
      HasDerivWithinAt (fun s => D () s []) 0 (Ici 0) 1 ∧
      E ν birth death η f () 0 = 1 / 2 ∧
      D () 0 [] = 1 / 2 ∧
      D () 0 [] ≠ 0 := by
  intro ν birth death η f D hfinite hD
  have hbeq := backward_equations ν birth death η f measurable_const measurable_const
    hfinite D hD
  refine ⟨?_, ?_, ?_, by norm_num [D]⟩
  · have hd := hbeq.1 () [] 0 1 le_rfl (by simp) zero_le_one
    simpa [birth, death, η] using hd
  · have h0 := (hbeq.2.2.1 ()).1
    rw [h0]; norm_num [f]
  · exact (hbeq.2.2.1 ()).2

/-- Positive nonzero test for the Riccati closed-form conjunct: with `η = 0`, `f = 1`,
`birth () = 2`, `death () = 1`, and `t = 1`, `E` matches the nonzero exponential formula. -/
theorem backward_equations_riccati_nonzero :
    let ν : Measure Unit := Measure.dirac ()
    let birth : Unit → ℝ≥0 := fun _ => 2
    let death : Unit → ℝ≥0 := fun _ => 1
    let η : ℝ≥0 := 0
    let f : unitInterval := 1
    (∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
        ∃ d g, truncatedSample birth death η f u d 0 i t = some g) →
      ∀ (D : Unit → ℝ → List ℝ → ℝ), IsLikelihood ν birth death η f D →
      E ν birth death η f () 1 = (1 - Real.exp (-1)) / (2 - Real.exp (-1)) ∧
      E ν birth death η f () 1 ≠ 0 := by
  intro ν birth death η f hfinite D hD
  have hbeq := backward_equations ν birth death η f measurable_const measurable_const
    hfinite D hD
  have hric := hbeq.2.2.2.2 rfl rfl () 1 zero_le_one (by norm_num)
  have hval : E ν birth death η f () 1 = (1 - Real.exp (-1)) / (2 - Real.exp (-1)) := by
    rw [hric]; norm_num [birth, death]
  refine ⟨hval, ?_⟩
  rw [hval]
  have hexp1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hnum : 0 < 1 - Real.exp (-1) := sub_pos.mpr hexp1
  have hden : 0 < 2 - Real.exp (-1) := by linarith
  exact (div_pos hnum hden).ne'

/-- Negative boundary test: when `birth () = death () = 0` (violating `birth ≠ death`) and
`f = 1 / 2` (violating `f = 1`), the Riccati closed-form expression evaluates to `0` at `t = 0`,
which differs from the actual value `E ν birth death 0 f () 0 = 1 / 2`. -/
theorem backward_equations_riccati_fails_at_equal_rates :
    let ν : Measure Unit := Measure.dirac ()
    let birth : Unit → ℝ≥0 := fun _ => 0
    let death : Unit → ℝ≥0 := fun _ => 0
    let η : ℝ≥0 := 0
    let f : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
        ∃ d g, truncatedSample birth death η f u d 0 i t = some g) →
      ∀ (D : Unit → ℝ → List ℝ → ℝ), IsLikelihood ν birth death η f D →
      E ν birth death η f () 0 ≠
        (death () : ℝ) * (1 - Real.exp (-(((birth () : ℝ) - death ()) * 0))) /
          ((birth () : ℝ) - death () * Real.exp (-(((birth () : ℝ) - death ()) * 0))) := by
  intro ν birth death η f hfinite D hD
  have hbeq := backward_equations ν birth death η f measurable_const measurable_const
    hfinite D hD
  have h0 : E ν birth death η f () 0 = 1 / 2 := by
    rw [(hbeq.2.2.1 ()).1]; norm_num [f]
  rw [h0]
  simp [birth, death]

end DomainsTest.Biology.Phylogenetics.RateShiftBirthDeathBackward
