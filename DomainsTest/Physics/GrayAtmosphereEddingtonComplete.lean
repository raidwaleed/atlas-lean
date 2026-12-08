/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.GrayAtmosphereEddingtonComplete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.GrayAtmosphereEddingtonComplete

open Set Real WantedExt.Physics

/-- Positive nonzero test: an explicit Eddington gray atmosphere with `H₀ = 1`, `σ = 4π`,
`Teff = 1`, `J τ = S τ = 3 (τ + 2/3)`, `K τ = τ + 2/3`, and `T τ = (3/4 (τ + 2/3)) ^ (1/4)`
satisfies all hypotheses and recovers `H₀ = 1`, `T (2/3) = 1`, and `T 0 = 2 ^ (-1/4)`. -/
theorem test_grayAtmosphere_eddington_positive :
    let J : ℝ → ℝ := fun τ => 3 * (τ + 2 / 3)
    let T : ℝ → ℝ := fun τ => (3 / 4 * (τ + 2 / 3)) ^ (1 / 4 : ℝ)
    ∃ H₀ : ℝ, H₀ = 1 ∧ (∀ τ ∈ Ici (0 : ℝ), J τ = 3 * H₀ * (τ + 2 / 3)) ∧
      T (2 / 3) = 1 ∧ T 0 = (2 : ℝ) ^ (-1 / 4 : ℝ) * 1 := by
  intro J T
  let H : ℝ → ℝ := fun _ => 1
  let K : ℝ → ℝ := fun τ => τ + 2 / 3
  let S : ℝ → ℝ := fun τ => 3 * (τ + 2 / 3)
  have hJ : ContDiffOn ℝ 1 J (Ici 0) :=
    (contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffOn
  have hH : ContDiffOn ℝ 1 H (Ici 0) := contDiff_const.contDiffOn
  have hK : ContDiffOn ℝ 1 K (Ici 0) := (contDiff_id.add contDiff_const).contDiffOn
  have hS : ContinuousOn S (Ici 0) := hJ.continuousOn
  have hdH : ∀ τ ∈ Ici (0 : ℝ), derivWithin H (Ici 0) τ = J τ - S τ := by
    intro τ hτ
    have h0 : HasDerivWithinAt H 0 (Ici 0) τ := hasDerivWithinAt_const τ (Ici 0) 1
    rw [h0.derivWithin (uniqueDiffOn_Ici 0 τ hτ)]
    simp [J, S]
  have hdK : ∀ τ ∈ Ici (0 : ℝ), derivWithin K (Ici 0) τ = H τ := by
    intro τ hτ
    have h1 : HasDerivWithinAt K 1 (Ici 0) τ :=
      (hasDerivWithinAt_id τ (Ici 0)).add_const (2 / 3 : ℝ)
    rw [h1.derivWithin (uniqueDiffOn_Ici 0 τ hτ)]
  obtain ⟨H₀, hH₀, hJ₀, hLTE_concl⟩ :=
    grayAtmosphere_eddington J H K S hJ hH hK hS hdH hdK (fun _ _ => rfl)
      (fun τ _ => by simp only [J, K]; ring) (by simp only [J, H]; norm_num)
  have hH0_eq : H₀ = 1 := (hH₀ 0 self_mem_Ici).symm
  have hσ : 0 < 4 * π := by positivity
  have hT_pos : ∀ τ ∈ Ici (0 : ℝ), 0 < T τ := by
    intro τ hτ
    have hbase : 0 < 3 / 4 * (τ + 2 / 3) := by
      have h0 : (0 : ℝ) ≤ τ := hτ
      linarith
    exact rpow_pos_of_pos hbase _
  have hLTE : ∀ τ ∈ Ici (0 : ℝ), S τ = (4 * π) * T τ ^ 4 / π := by
    intro τ hτ
    have hbase : 0 ≤ 3 / 4 * (τ + 2 / 3) := by
      have h0 : (0 : ℝ) ≤ τ := hτ
      linarith
    have hpow : T τ ^ 4 = 3 / 4 * (τ + 2 / 3) := by
      simp only [T]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
      norm_num
    rw [hpow]
    have hpi : π ≠ 0 := pi_pos.ne'
    simp only [S]
    field_simp [hpi]
  have hFlux : 4 * π * H₀ = (4 * π) * (1 : ℝ) ^ 4 := by rw [hH0_eq]; ring
  obtain ⟨_, hT23, hT0⟩ := hLTE_concl (4 * π) T 1 hσ hT_pos hLTE one_pos hFlux
  exact ⟨H₀, hH0_eq, hJ₀, hT23, hT0⟩

/-- Negative boundary test: dropping ONLY the surface boundary condition `hSurface : J 0 = 2 * H 0`
(shifting `J τ = S τ = 3 * τ + 5` and `K τ = τ + 5 / 3` while keeping `H τ = 1`, `dH/dτ = J - S`,
`dK/dτ = H`, `J = S`, and `K = J / 3`) breaks the Eddington relation `J τ = 3 * H₀ * (τ + 2 / 3)`.
-/
theorem test_grayAtmosphere_eddington_negative_surface :
    let J : ℝ → ℝ := fun τ => 3 * τ + 5
    let H : ℝ → ℝ := fun _ => 1
    let K : ℝ → ℝ := fun τ => τ + 5 / 3
    let S : ℝ → ℝ := fun τ => 3 * τ + 5
    (∀ τ ∈ Ici (0 : ℝ), derivWithin H (Ici 0) τ = J τ - S τ) ∧
    (∀ τ ∈ Ici (0 : ℝ), derivWithin K (Ici 0) τ = H τ) ∧
    (∀ τ ∈ Ici (0 : ℝ), J τ = S τ) ∧
    (∀ τ ∈ Ici (0 : ℝ), K τ = J τ / 3) ∧
    ¬ ∃ H₀ : ℝ, (∀ τ ∈ Ici (0 : ℝ), H τ = H₀) ∧
      (∀ τ ∈ Ici (0 : ℝ), J τ = 3 * H₀ * (τ + 2 / 3)) := by
  intro J H K S
  refine ⟨?_, ?_, fun _ _ => rfl, fun τ _ => by simp only [J, K]; ring, ?_⟩
  · intro τ hτ
    have h0 : HasDerivWithinAt H 0 (Ici 0) τ := hasDerivWithinAt_const τ (Ici 0) 1
    rw [h0.derivWithin (uniqueDiffOn_Ici 0 τ hτ)]
    simp [J, S]
  · intro τ hτ
    have h1 : HasDerivWithinAt K 1 (Ici 0) τ :=
      (hasDerivWithinAt_id τ (Ici 0)).add_const (5 / 3 : ℝ)
    rw [h1.derivWithin (uniqueDiffOn_Ici 0 τ hτ)]
  · rintro ⟨H₀, hH₀, hJ₀⟩
    have h1 : (1 : ℝ) = H₀ := hH₀ 0 self_mem_Ici
    have h5 : (5 : ℝ) = 3 * H₀ * (0 + 2 / 3) := by
      simpa [J] using hJ₀ 0 self_mem_Ici
    linarith

end DomainsTest.Physics.GrayAtmosphereEddingtonComplete
