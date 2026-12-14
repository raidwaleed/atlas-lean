/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.DifferentialCharacteristicComplete
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for `CSLibExt.Crypto.SymmetricKey.DifferentialCharacteristicComplete`

Focused nonzero positive test for `differentialTransition_characteristic` on a nonlinear 2-bit
S-box (with $\operatorname{DTP}(S, 1, 1) = 1/2$, count $2$, and 2-box independent product estimate
$1/4 > 0$), plus a genuine negative boundary test dropping only `iIndepSet` (two identical active
events of probability $1/2$ have intersection probability $1/2 \ne 1/4$).
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace CSLibExtTest.Crypto.SymmetricKey.DifferentialCharacteristicComplete

open Cslib.Crypto.SymmetricKey

/-- A nonlinear 2-bit S-box flipping bit 0 on input `3#2`. -/
def toySBox (x : BitVec 2) : BitVec 2 :=
  if x = 3#2 then 2#2 else x

private lemma toySBox_dtp : differentialTransitionProb toySBox 1#2 1#2 = 1 / 2 := by
  unfold differentialTransitionProb
  have hcard : (Finset.univ.filter fun x : BitVec 2 =>
      toySBox x ^^^ toySBox (x ^^^ 1#2) = 1#2).card = 2 := by decide
  rw [hcard]
  norm_num

/-- Positive nonzero test: verifies all four parts of `differentialTransition_characteristic` on
`toySBox` ($n = 2$, count $2$, $\operatorname{DTP} = 1/2$), a compatible 2-round characteristic,
and a 2-box independent uniform `Bool` product space with intersection probability $1/4 > 0$. -/
theorem test_differentialTransition_characteristic_positive :
    let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let μ : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 => ν)
    let E : Fin 2 → Set (Fin 2 → Bool) := fun i => {ω | ω i = true}
    differentialTransitionProb toySBox 1#2 1#2 * (2 : ℚ) ^ 2 = 2 ∧
    IsDifferentialCharacteristic (r := 2) (w := fun _ => 2)
      (fun _ => (1#2, 1#2)) ∧
    μ (⋂ i ∈ Finset.univ.filter (fun _ : Fin 2 => (1#2 : BitVec 2) ≠ 0), E i) =
      ENNReal.ofReal (1 / 4 : ℝ) := by
  intro ν μ E
  have h1 := differentialTransition_characteristic.{0, 0}.1 2 2 (by omega) toySBox 1#2 1#2
  have hcount : differentialTransitionProb toySBox 1#2 1#2 * (2 : ℚ) ^ 2 = 2 := by
    rw [h1.2]
    have hcard : (Finset.univ.filter fun x : BitVec 2 =>
        toySBox x ^^^ toySBox (x ^^^ 1#2) = 1#2).card = 2 := by decide
    simp [hcard]
  have hchar : IsDifferentialCharacteristic (r := 2) (w := fun _ => 2)
      (fun _ => (1#2, 1#2)) :=
    (differentialTransition_characteristic.{0, 0}.2.2.1 1 (fun _ => 2) (fun _ => (1#2, 1#2))).mpr
      (fun _ => rfl)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hμ_prob : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hMeas : ∀ i : Fin 2, MeasurableSet (E i) := fun i =>
    show MeasurableSet ((fun ω : Fin 2 → Bool => ω i) ⁻¹' {true}) from
      (measurable_pi_apply i) (measurableSet_singleton true)
  have hIndep : iIndepSet (fun i : {i : Fin 2 // (1#2 : BitVec 2) ≠ 0} => E i.val) μ := by
    rw [iIndepSet_iff_meas_biInter (fun i : {i : Fin 2 // (1#2 : BitVec 2) ≠ 0} => hMeas i.val)]
    intro S
    have hpi : iIndepFun (fun i (ω : Fin 2 → Bool) => ω i) μ :=
      iIndepFun_pi (fun _ => aemeasurable_id)
    have hmeas_inter := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpi)
      (S.image Subtype.val) (sets := fun _ => {true}) (fun _ _ => measurableSet_singleton true)
    have h1 : (⋂ i ∈ S, E i.val) =
        ⋂ i ∈ S.image Subtype.val, (fun ω : Fin 2 → Bool => ω i) ⁻¹' {true} := by
      ext ω; simp [E]
    rw [h1, hmeas_inter, Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)]
    rfl
  have hν_true : ν {true} = ENNReal.ofReal (1 / 2 : ℝ) := by
    simp only [ν, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_apply,
      Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hProb : ∀ i : Fin 2, (1#2 : BitVec 2) ≠ 0 →
      μ (E i) = ENNReal.ofReal (differentialTransitionProb toySBox 1#2 1#2 : ℝ) := by
    intro i _
    have hlaw : Measure.map (fun ω : Fin 2 → Bool => ω i) μ = ν :=
      (measurePreserving_eval (fun _ : Fin 2 => ν) i).map_eq
    have heq : μ (E i) = ν {true} := by
      rw [← hlaw, Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true)]
      rfl
    rw [heq, hν_true, toySBox_dtp]
    norm_num
  have h4 := differentialTransition_characteristic.2.2.2 (Fin 2) (Fin 2 → Bool)
    (fun _ => 2) (fun _ => 2) (fun _ => toySBox) (fun _ => 1#2) (fun _ => 1#2)
    μ E (fun _ h => absurd h (by decide)) hMeas hIndep hProb
  have hest : (differentialCharacteristicEstimate (ι := Fin 2) (fun _ => 2) (fun _ => 2)
      (fun _ => toySBox) (fun _ => 1#2) (fun _ => 1#2) : ℝ) = 1 / 4 := by
    unfold differentialCharacteristicEstimate
    have hfilt : (Finset.univ.filter fun _ : Fin 2 => (1#2 : BitVec 2) ≠ 0) = Finset.univ := by
      ext i; simp
    rw [hfilt, Finset.prod_const, Finset.card_univ, Fintype.card_fin, toySBox_dtp]
    norm_num
  rw [hest] at h4
  exact ⟨hcount, hchar, h4⟩

/-- Negative boundary test: dropping only `iIndepSet` (two identical active events `E 0 = E 1 =
{true}` on a uniform `Bool` space) violates Heys's product estimate: the intersection probability
is `1 / 2 ≠ 1 / 4`. -/
theorem test_boundary_dependent_events_break_product_estimate :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
      (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let E : Fin 2 → Set Bool := fun _ => {true}
    IsProbabilityMeasure μ ∧
    (∀ i : Fin 2, MeasurableSet (E i)) ∧
    (∀ i : Fin 2, (1#2 : BitVec 2) ≠ 0 →
      μ (E i) = ENNReal.ofReal (differentialTransitionProb toySBox 1#2 1#2 : ℝ)) ∧
    μ (⋂ i ∈ Finset.univ.filter (fun _ : Fin 2 => (1#2 : BitVec 2) ≠ 0), E i) ≠
      ENNReal.ofReal (differentialCharacteristicEstimate (ι := Fin 2)
        (fun _ => 2) (fun _ => 2) (fun _ => toySBox) (fun _ => 1#2) (fun _ => 1#2) : ℝ) := by
  intro μ E
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hμ_true : μ {true} = ENNReal.ofReal (1 / 2 : ℝ) := by
    simp only [μ, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton true), Set.indicator_apply,
      Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, Pi.one_apply, smul_eq_mul,
      mul_one, mul_zero, add_zero]
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hProb : ∀ i : Fin 2, (1#2 : BitVec 2) ≠ 0 →
      μ (E i) = ENNReal.ofReal (differentialTransitionProb toySBox 1#2 1#2 : ℝ) := by
    intro _ _
    simp only [E, hμ_true, toySBox_dtp]
    norm_num
  have hfilt : (Finset.univ.filter fun _ : Fin 2 => (1#2 : BitVec 2) ≠ 0) = Finset.univ := by
    ext i; simp
  have hinter : (⋂ i ∈ Finset.univ.filter (fun _ : Fin 2 => (1#2 : BitVec 2) ≠ 0), E i) =
      {true} := by
    rw [hfilt]
    ext ω
    simp [E]
  have hest : (differentialCharacteristicEstimate (ι := Fin 2) (fun _ => 2) (fun _ => 2)
      (fun _ => toySBox) (fun _ => 1#2) (fun _ => 1#2) : ℝ) = 1 / 4 := by
    unfold differentialCharacteristicEstimate
    rw [hfilt, Finset.prod_const, Finset.card_univ, Fintype.card_fin, toySBox_dtp]
    norm_num
  refine ⟨hμ_prob, fun _ => measurableSet_singleton true, hProb, ?_⟩
  rw [hinter, hμ_true, hest]
  intro heq
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp heq
  norm_num at this

end CSLibExtTest.Crypto.SymmetricKey.DifferentialCharacteristicComplete
