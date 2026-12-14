/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GenerationIntervalContraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Epidemiology.GenerationIntervalContraction`

Positive nonzero test on a 3-point uniform probability space (`τ = ![1, 2, 2]`,
`transmission = {0, 1}`, `S x = if x ≤ 1 then 1 else 1 / 2`) verifying strict contraction
`3 / 2 ≤ 5 / 3` and `0 < 3 / 2`, plus a genuine negative boundary test dropping only
`AntitoneOn S (Set.Ioi 0)`.
-/

namespace DomainsTest.Biology.Epidemiology.GenerationIntervalContraction

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open WantedExt.Biology.GenerationIntervalContractionWanted

private noncomputable def uniformFin3 : Measure (Fin 3) :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac 0 +
  (1 / 3 : ℝ≥0∞) • Measure.dirac 1 +
  (1 / 3 : ℝ≥0∞) • Measure.dirac 2

private lemma uniformFin3_isProb : IsProbabilityMeasure uniformFin3 := by
  constructor
  simp only [uniformFin3, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one, one_div]
  rw [show (3 : ℝ≥0∞)⁻¹ + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ by ring,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma uniformFin3_lintegral (f : Fin 3 → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂uniformFin3 = (1 / 3 : ℝ≥0∞) * f 0 + (1 / 3 : ℝ≥0∞) * f 1 +
      (1 / 3 : ℝ≥0∞) * f 2 := by
  simp only [uniformFin3]
  rw [lintegral_add_measure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    lintegral_dirac]
  simp [smul_eq_mul]

private lemma uniformFin3_integral (f : Fin 3 → ℝ) :
    ∫ ω, f ω ∂uniformFin3 = (f 0 + f 1 + f 2) / 3 := by
  have hfin : ∀ i : Fin 3, IsFiniteMeasure ((1 / 3 : ℝ≥0∞) • Measure.dirac i) := fun i =>
    ⟨by simp⟩
  have hfin01 :
      IsFiniteMeasure ((1 / 3 : ℝ≥0∞) • Measure.dirac 0 + (1 / 3 : ℝ≥0∞) • Measure.dirac 1) :=
    ⟨by simp⟩
  simp only [uniformFin3]
  rw [integral_add_measure, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    integral_dirac]
  · simp [smul_eq_mul]; ring
  all_goals exact Integrable.of_finite

example :
    let τ : Fin 3 → ℝ≥0∞ := ![1, 2, 2]
    let G : Fin 3 → ℝ := fun ω => (τ ω).toReal
    let transmission : Set (Fin 3) := {0, 1}
    let _S : ℝ → ℝ := fun x => if x ≤ 1 then 1 else 1 / 2
    (∫ ω, G ω ∂uniformFin3[|transmission]) ≤
        ∫ ω, (τ ω).toReal ∂uniformFin3[|{ω | τ ω < ∞}] ∧
      0 < ∫ ω, G ω ∂uniformFin3[|transmission] := by
  have : IsProbabilityMeasure uniformFin3 := uniformFin3_isProb
  intro τ G transmission S
  have hτ : Measurable τ := measurable_of_finite _
  have hτpos : ∀ᵐ ω ∂uniformFin3, 0 < τ ω := ae_of_all _ fun ω => by
    fin_cases ω <;> simp [τ]
  have htr : MeasurableSet transmission := .of_discrete
  have hfin : transmission ⊆ {ω | τ ω < ∞} := fun ω _ => by
    fin_cases ω <;> simp [τ]
  have hU : {ω : Fin 3 | τ ω < ∞} = Set.univ := by
    ext ω; fin_cases ω <;> simp [τ]
  have hμF : uniformFin3 {ω | τ ω < ∞} = 1 := by
    rw [hU, measure_univ]
  have hμT : uniformFin3 transmission = 2 / 3 := by
    rw [show transmission = {0} ∪ {1} from rfl,
      measure_union (Set.disjoint_singleton.mpr (by decide)) (MeasurableSet.singleton 1)]
    simp [uniformFin3, ← two_mul, div_eq_mul_inv]
  have hS : Measurable S := measurable_const.ite measurableSet_Iic measurable_const
  have hSrange : ∀ x, 0 ≤ S x ∧ S x ≤ 1 := fun x => by
    dsimp [S]; split_ifs <;> norm_num
  have hSanti : AntitoneOn S (Set.Ioi 0) := fun a _ b _ hab => by
    dsimp [S]; split_ifs <;> linarith
  have hsel : Measure.map (fun ω => (τ ω).toReal) (uniformFin3.restrict transmission) =
      (Measure.map (fun ω => (τ ω).toReal) (uniformFin3.restrict {ω | τ ω < ∞})).withDensity
        (fun x => ENNReal.ofReal (S x)) := by
    classical
    ext s hs
    have hX : Measurable (fun ω => (τ ω).toReal) := ENNReal.measurable_toReal.comp hτ
    rw [Measure.map_apply hX hs, Measure.restrict_apply (hX hs), withDensity_apply _ hs,
      ← lintegral_indicator hs, lintegral_map (hS.ennreal_ofReal.indicator hs) hX, hU,
      Measure.restrict_univ, uniformFin3_lintegral]
    have hL : uniformFin3 (((fun ω => (τ ω).toReal) ⁻¹' s) ∩ transmission) =
        (1 / 3 : ℝ≥0∞) * (if (1 : ℝ) ∈ s then 1 else 0) +
          (1 / 3 : ℝ≥0∞) * (if (2 : ℝ) ∈ s then 1 else 0) := by
      have hset : (((fun ω => (τ ω).toReal) ⁻¹' s) ∩ transmission) =
          (if (1 : ℝ) ∈ s then ({0} : Set (Fin 3)) else ∅) ∪
            (if (2 : ℝ) ∈ s then ({1} : Set (Fin 3)) else ∅) := by
        ext ω; fin_cases ω <;> simp [τ, transmission]
      rw [hset, measure_union]
      · by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (2 : ℝ) ∈ s <;>
          simp [h1, h2, uniformFin3]
      · by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (2 : ℝ) ∈ s <;> simp [h1, h2]
      · by_cases h2 : (2 : ℝ) ∈ s <;> simp [h2]
    rw [hL]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h2 : (2 : ℝ) ∈ s <;>
      simp [τ, S, h1, h2, Set.indicator_of_mem, Set.indicator_of_notMem]
    · rw [add_assoc, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    · rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have hmain := mean_generationInterval_le_mean_contactInterval uniformFin3 τ G transmission S
    hτ hτpos htr hfin (hμF ▸ one_pos) (hμT ▸ by norm_num) (ae_of_all _ fun _ => rfl)
    hS hSrange hSanti hsel Integrable.of_finite Integrable.of_finite
  refine ⟨hmain.1, ?_⟩
  rw [ProbabilityTheory.cond, integral_smul_measure, hμT]
  have hG_int : ∫ ω, G ω ∂(uniformFin3.restrict transmission) = 1 := by
    rw [← integral_indicator htr, uniformFin3_integral]
    have h0 : transmission.indicator G 0 = 1 := by simp [G, τ, transmission]
    have h1 : transmission.indicator G 1 = 2 := by simp [G, τ, transmission]
    have h2 : transmission.indicator G 2 = 0 := by simp [G, τ, transmission]
    rw [h0, h1, h2]; norm_num
  rw [hG_int]
  norm_num

/-- Genuine negative boundary test: dropping only `AntitoneOn S (Set.Ioi 0)`
(`τ = ![1, 1, 2]`, `transmission = {0, 2}`, `S x = if x ≤ 1 then 1 / 2 else 1`) gives
observed mean `3 / 2 > 4 / 3`, so contraction fails. -/
example :
    let τ : Fin 3 → ℝ≥0∞ := ![1, 1, 2]
    let G : Fin 3 → ℝ := fun ω => (τ ω).toReal
    let transmission : Set (Fin 3) := {0, 2}
    ¬ ((∫ ω, G ω ∂uniformFin3[|transmission]) ≤
        ∫ ω, (τ ω).toReal ∂uniformFin3[|{ω | τ ω < ∞}]) := by
  have : IsProbabilityMeasure uniformFin3 := uniformFin3_isProb
  intro τ G transmission hle
  have hU : {ω : Fin 3 | τ ω < ∞} = Set.univ := by
    ext ω; fin_cases ω <;> simp [τ]
  have hμT : uniformFin3 transmission = 2 / 3 := by
    rw [show transmission = {0} ∪ {2} from rfl,
      measure_union (Set.disjoint_singleton.mpr (by decide)) (MeasurableSet.singleton 2)]
    simp [uniformFin3, ← two_mul, div_eq_mul_inv]
  have htr : MeasurableSet transmission := .of_discrete
  have hobs : ∫ ω, G ω ∂uniformFin3[|transmission] = 3 / 2 := by
    rw [ProbabilityTheory.cond, integral_smul_measure, hμT, ← integral_indicator htr,
      uniformFin3_integral]
    have h0 : transmission.indicator G 0 = 1 := by simp [G, τ, transmission]
    have h1 : transmission.indicator G 1 = 0 := by simp [G, τ, transmission]
    have h2 : transmission.indicator G 2 = 2 := by simp [G, τ, transmission]
    rw [h0, h1, h2]; norm_num
  have hint : ∫ ω, (τ ω).toReal ∂uniformFin3[|{ω | τ ω < ∞}] = 4 / 3 := by
    rw [hU, cond_univ, uniformFin3_integral]
    norm_num [τ]
  linarith

end DomainsTest.Biology.Epidemiology.GenerationIntervalContraction
