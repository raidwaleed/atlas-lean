/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GompertzSurfaceDynamicsComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set MeasureTheory
open Domains.Biology.CancerGenomics.GompertzSurfaceLoss
open Domains.Biology.CancerGenomics.GompertzSurfaceDynamics
open WantedExt.Biology.CancerGenomics.GompertzSurfaceDynamicsWanted

namespace DomainsTest.Biology.CancerGenomics.GompertzSurfaceDynamicsCompleteTest

/-- Positive nonzero test for `smallVolume_firstZero`. -/
example : ∃ d > 0, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth 1 10 2) a x → x a ∈ Ioo 0 d →
    ∃ b ∈ Ioc a (a + 6 * (x a) ^ (1 / 3 : ℝ) / 2),
      (∀ t ∈ Ico a b, 0 < x t) ∧ ∀ t ∈ Ici b, x t = 0 :=
  smallVolume_firstZero (by norm_num) (by norm_num) (by norm_num)

/-- Positive nonzero test for `eventually_below_capacity`. -/
example : ∃ d ∈ Ioo (0 : ℝ) 10, ∀ (a : ℝ) (x : ℝ → ℝ),
    IsForwardVolume (growth 1 10 2) a x → x a ∈ Ioo 0 10 →
    ∃ b ≥ a, ∀ t ≥ b, x t ≤ 10 - d :=
  eventually_below_capacity (by norm_num) (by norm_num) (by norm_num)

/-- Positive nonzero test for `adjustedGrowth_forwardInvariant`: at `K = b = 1`, `δ = 1 ≥ -2`. -/
example (x : ℝ → ℝ) (hx : IsForwardVolume (fun v ↦ growth 1 1 2 v - 1 * v) 0 x)
    (hstart : x 0 ∈ Icc 0 1) : MapsTo x (Ici 0) (Icc 0 1) :=
  adjustedGrowth_forwardInvariant (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) x hx hstart

/-- Positive nonzero test for `earlyGrowth_absorbedProfile` (`r = 1, κ = 2, v₀ = 8, a = 0`). -/
example :
    let φ := fun t : ℝ ↦ (max 0 (rootProfile 1 2 8 (t - 0))) ^ 3
    φ 0 = 8 ∧ IsForwardVolume (earlyGrowth 1 2) 0 φ ∧
      ∀ x, x 0 = 8 → IsForwardVolume (earlyGrowth 1 2) 0 x → EqOn x φ (Ici 0) :=
  earlyGrowth_absorbedProfile (by norm_num) (by norm_num) (by norm_num) 0

/-- Positive nonzero test for `earlyGrowth_negativeRate_extinction` (`r = -1, κ = 1, a = 0`). -/
example (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth (-1) 1) 0 x) (hstart : 0 < x 0) :
    let b := 0 + 3 / |(-1 : ℝ)| * Real.log (1 + |(-1 : ℝ)| * (x 0) ^ (1 / 3 : ℝ) / 1)
    0 < b ∧ StrictAntiOn x (Icc 0 b) ∧ (∀ t ∈ Ico 0 b, 0 < x t) ∧ ∀ t ≥ b, x t = 0 :=
  earlyGrowth_negativeRate_extinction (by norm_num) (by norm_num) x hx hstart

/-- Positive nonzero test for `earlyGrowth_positiveRate_threshold` (`r = 1, κ = 2, a = 0`). -/
example (x : ℝ → ℝ) (hx : IsForwardVolume (earlyGrowth 1 2) 0 x) (hstart : 0 < x 0) :
    (x 0 < (2 / 1 : ℝ) ^ 3 → ∃ b > 0, StrictAntiOn x (Icc 0 b) ∧
      (∀ t ∈ Ico 0 b, 0 < x t) ∧ ∀ t ≥ b, x t = 0) ∧
    (x 0 = (2 / 1 : ℝ) ^ 3 → ∀ t ≥ 0, x t = (2 / 1 : ℝ) ^ 3) ∧
    ((2 / 1 : ℝ) ^ 3 < x 0 → StrictMonoOn x (Ici 0)) :=
  earlyGrowth_positiveRate_threshold (by norm_num) (by norm_num) x hx hstart

/-- Positive nonzero test for `controlledVolume_terminal`: constant control `u ≡ 1`, `ψ ≡ 2`,
`T = 1, v₀ = 3`. -/
example :
    let u : ℝ → ℝ := fun _ ↦ 1
    let ψ : ℝ → ℝ := fun _ ↦ 2
    let φ := fun t ↦ terminalVolume t 3 ψ u
    IsControlledState 1 3 ψ u φ ∧ ∀ x, IsControlledState 1 3 ψ u x → EqOn x φ (Icc 0 1) := by
  have hu : AdmissibleControl 1 2 2 (fun _ ↦ 1) := by
    refine ⟨continuousOn_const.integrableOn_compact isCompact_Icc,
      Filter.Eventually.of_forall (fun _ ↦ ⟨by norm_num, by norm_num⟩), ?_⟩
    simp
  exact controlledVolume_terminal (by norm_num) 3 hu continuousOn_const

/-- Positive nonzero test for `minimizingControl_threshold`: constant sensitivity `ψ ≡ 1`,
`T = 1, cap = 2, budget = 2, v₀ = 1`, `u ≡ 2` achieves the minimum. -/
example :
    ∃ c ≥ 0, (0 < c → (∫ _ in Icc (0 : ℝ) 1, (2 : ℝ)) = 2) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        (c < sensitivity 1 0 1 t → (2 : ℝ) = 2) ∧ (sensitivity 1 0 1 t < c → (2 : ℝ) = 0) := by
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ sensitivity 1 0 1 t := fun _ _ ↦ by
    simp [sensitivity]
  have hψ_cont : ContinuousOn (sensitivity 1 0 1) (Icc (0 : ℝ) 1) := by
    have : sensitivity 1 0 1 = fun _ ↦ 1 := by ext t; simp [sensitivity]
    rw [this]; exact continuousOn_const
  have hcm := constantCap_minimizes (T := 1) (v₀ := 1) (cap := 2) (budget := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hψ_cont hψ
  have hx := (controlledVolume_terminal (by norm_num) 1 hcm.1 hψ_cont).1
  refine minimizingControl_threshold (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hψ (fun _ ↦ 2)
    (fun t ↦ terminalVolume t 1 (sensitivity 1 0 1) (fun _ ↦ 2)) hcm.1 hx ?_
  intro w y hw hy
  have hy_eq := (controlledVolume_terminal (by norm_num) 1 hw hψ_cont).2 y hy ⟨by norm_num, le_rfl⟩
  rw [hy_eq]
  exact hcm.2 w hw

/-- Negative boundary test for `earlyGrowth_positiveRate_threshold`: dropping `0 < κ` (taking
`κ = 0`, `r = 1`, `v₀ = 1`) makes `v* = 0` and `x(t) = e^t` strictly increasing with no finite
extinction even though `x(0) = 1 > 0` — and for `r = 1, κ = 0`, `earlyGrowth 1 0 1 = 1 > 0`,
refuting `earlyGrowth_negativeRate_extinction` when `r < 0` is dropped. -/
example :
    ¬ (∃ b > (0 : ℝ), ∀ t ≥ b, Real.exp t = 0) ∧
      IsForwardVolume (earlyGrowth 1 0) 0 Real.exp ∧ (0 : ℝ) < Real.exp 0 := by
  refine ⟨fun ⟨b, _, hb⟩ ↦ by linarith [hb b le_rfl, Real.exp_pos b], ?_, Real.exp_pos 0⟩
  intro t _
  refine ⟨(Real.exp_pos t).le, ?_⟩
  have h := ((hasDerivAt_id t).exp).hasDerivWithinAt (s := Ici 0)
  simpa [earlyGrowth] using h

end DomainsTest.Biology.CancerGenomics.GompertzSurfaceDynamicsCompleteTest
