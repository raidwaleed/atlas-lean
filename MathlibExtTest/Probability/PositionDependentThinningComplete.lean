/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PositionDependentThinningComplete

/-! # Tests for `MathlibExt.Probability.PositionDependentThinningComplete` -/

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat
open MathlibExt.Probability.PoissonPointProcess

namespace MathlibExtTest.Probability.PositionDependentThinningComplete

/-- Positive nonzero test: thinning a Poisson point process on `Unit` with intensity
`μ₀ = 2 • δ_()` by constant retention probability `ρ ≡ 1/2` yields the Poisson point process
with thinned intensity `μ = 1 • δ_()` and `Poisson(1)` total count distribution. -/
theorem test_poissonPointProcess_thinning_positive :
    let μ₀ : Measure Unit := (2 : ℝ≥0) • Measure.dirac ()
    let ρ : Unit → unitInterval := fun _ => ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
    let μ := μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ))
    letI : IsFiniteMeasure μ := isFiniteMeasure_of_le μ₀ (by
      have hle : μ ≤ μ₀.withDensity (1 : Unit → ℝ≥0∞) :=
        withDensity_mono (Filter.Eventually.of_forall fun x =>
          by simpa using ENNReal.ofReal_le_ofReal (ρ x).property.2)
      simpa only [withDensity_one] using hle)
    thinnedPoissonPointProcess μ₀ ρ = poissonPointProcess μ ∧
      μ Set.univ = 1 ∧
      (thinnedPoissonPointProcess μ₀ ρ).map (fun η (_ : Fin 1) => η Set.univ) =
        Measure.pi fun _ : Fin 1 => (poissonMeasure 1).map (Nat.cast : ℕ → ℝ≥0∞) := by
  dsimp only
  let μ₀ : Measure Unit := (2 : ℝ≥0) • Measure.dirac ()
  let ρ : Unit → unitInterval := fun _ => ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let μ := μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le μ₀ (by
    have hle : μ ≤ μ₀.withDensity (1 : Unit → ℝ≥0∞) :=
      withDensity_mono (Filter.Eventually.of_forall fun x =>
        by simpa using ENNReal.ofReal_le_ofReal (ρ x).property.2)
    simpa only [withDensity_one] using hle)
  have hthin := poissonPointProcess_thinning μ₀ ρ measurable_const
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, μ₀, ρ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_smul_measure,
      lintegral_dirac, ENNReal.smul_def, smul_eq_mul]
    rw [show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine ⟨hthin.1, hμ_univ, ?_⟩
  have hpi := hthin.2 (Fin 1) (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  dsimp only [μ] at hμ_univ
  simpa only [hμ_univ, ENNReal.toNNReal_one] using hpi

/-- Genuine negative boundary test: thinning with `ρ ≡ 1/2` strictly changes the law on
`μ₀ = 2 • δ_()` — the thinned process does NOT equal the unthinned `poissonPointProcess μ₀`
(their zero-count probabilities are `exp(-1) ≠ exp(-2)`). -/
theorem test_poissonPointProcess_thinning_negative_unthinned :
    let μ₀ : Measure Unit := (2 : ℝ≥0) • Measure.dirac ()
    let ρ : Unit → unitInterval := fun _ => ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
    thinnedPoissonPointProcess μ₀ ρ ≠ poissonPointProcess μ₀ := by
  dsimp only
  let μ₀ : Measure Unit := (2 : ℝ≥0) • Measure.dirac ()
  let ρ : Unit → unitInterval := fun _ => ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
  let μ := μ₀.withDensity (fun x => ENNReal.ofReal (ρ x : ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le μ₀ (by
    have hle : μ ≤ μ₀.withDensity (1 : Unit → ℝ≥0∞) :=
      withDensity_mono (Filter.Eventually.of_forall fun x =>
        by simpa using ENNReal.ofReal_le_ofReal (ρ x).property.2)
    simpa only [withDensity_one] using hle)
  have hthin := poissonPointProcess_thinning μ₀ ρ measurable_const
  have hμ_univ : μ Set.univ = 1 := by
    simp only [μ, μ₀, ρ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_smul_measure,
      lintegral_dirac, ENNReal.smul_def, smul_eq_mul]
    rw [show ((2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hμ₀_univ : μ₀ Set.univ = 2 := by simp [μ₀]
  intro heq
  have hmap := congrArg (fun M : Measure (Measure Unit) =>
    (M.map (fun η (_ : Fin 1) => η Set.univ)) (Set.univ.pi fun _ => {(0 : ℝ≥0∞)})) heq
  have hL := hthin.2 (Fin 1) (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  have hR := map_apply_pi μ₀ (fun _ : Fin 1 => Set.univ) (fun _ => MeasurableSet.univ)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  dsimp only [μ] at hμ_univ
  rw [hL, hR, Measure.pi_pi, Measure.pi_pi] at hmap
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    hμ_univ, hμ₀_univ, ENNReal.toNNReal_one, ENNReal.toNNReal_ofNat] at hmap
  rw [Measure.map_apply measurable_from_nat (measurableSet_singleton _),
    Measure.map_apply measurable_from_nat (measurableSet_singleton _)] at hmap
  have hpre : ((Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(0 : ℝ≥0∞)}) = {0} := by
    ext n; simp
  rw [hpre, poissonMeasure, poissonMeasure,
    Measure.sum_apply _ (measurableSet_singleton _),
    Measure.sum_apply _ (measurableSet_singleton _)] at hmap
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_singleton, Pi.single_apply, mul_ite, mul_one, mul_zero,
    tsum_ite_eq, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    NNReal.coe_one, NNReal.coe_ofNat, Pi.one_apply] at hmap
  have hreal : Real.exp (-1) = Real.exp (-2) :=
    (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).mp hmap
  have : (-1 : ℝ) = -2 := Real.exp_injective hreal
  norm_num at this

end MathlibExtTest.Probability.PositionDependentThinningComplete
