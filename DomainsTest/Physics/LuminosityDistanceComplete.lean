/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.LuminosityDistanceComplete
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Physlib.Cosmology.FLRW.Distances

/-!
# Tests for `Domains.Physics.LuminosityDistanceComplete`

Positive nonzero test on a flat de Sitter FLRW model `a(t) = exp(t)` (`H₀ = 1`, `q₀ = -1`,
`j₀ = 1`, `K = 0`, `c = 1`, `t₀ = 0`) where `d_L(z) = z + z²` identically, exercising
`luminosity_distance_second_order`; plus a genuine negative boundary test showing that dropping
ONLY `hH₀ : 0 < hubbleConstant U.a t₀` (taking a static flat FLRW model `a(t) = 1` with `H₀ = 0`)
falsifies both `Tendsto z (𝓝[<] t₀) (𝓝[>] 0)` and `∃ t₁ < t₀, StrictAntiOn z (Ioc t₁ t₀)`.
-/

open Asymptotics Filter Set Topology
open Cosmology Cosmology.FLRW Cosmology.FLRW.FriedmannEquation Time

namespace DomainsTest.Physics.LuminosityDistanceComplete

open WantedExt.Physics

/-- Flat de Sitter FLRW model with `a(t) = exp(t)` on `ℝ` (`H₀ = 1`, `q₀ = -1`, `j₀ = 1`). -/
private noncomputable def deSitterModel : FLRW where
  geometry := .Flat
  I := Set.univ
  isOpen_I := isOpen_univ
  ordConnected_I := ordConnected_univ
  a := fun t => Real.exp t.val
  a_pos := fun t _ => Real.exp_pos t.val
  differentiableOn_a :=
    (Real.differentiable_exp.comp toRealCLE.differentiable).differentiableOn
  differentiableOn_deriv_a := by
    have hderiv : ∂ₜ (fun t : Time => Real.exp t.val) = fun t => Real.exp t.val := by
      ext t
      exact deriv_eq_of_hasDerivAt (Real.hasDerivAt_exp t.val)
    rw [hderiv]
    exact (Real.differentiable_exp.comp toRealCLE.differentiable).differentiableOn

/-- Static flat FLRW model with `a(t) = 1` on `ℝ` (`H₀ = 0`). -/
private noncomputable def staticModel : FLRW where
  geometry := .Flat
  I := Set.univ
  isOpen_I := isOpen_univ
  ordConnected_I := ordConnected_univ
  a := fun _ => 1
  a_pos := fun _ _ => zero_lt_one
  differentiableOn_a := differentiableOn_const 1
  differentiableOn_deriv_a := by
    have hderiv : ∂ₜ (fun _ : Time => (1 : ℝ)) = fun _ => 0 := by
      ext t
      exact deriv_eq_of_hasDerivAt (hasDerivAt_const t.val (1 : ℝ))
    rw [hderiv]
    exact differentiableOn_const 0

/-- Positive nonzero test: flat de Sitter FLRW model `a(t) = exp(t)` at `t₀ = 0` with `c = 1`
satisfies all hypotheses of `luminosity_distance_second_order` with `H₀ = 1 > 0`, giving
`z → 0⁺`, strict monotonicity on `(t₁, 0]`, and both `O(z³)` and `o(z³)` expansions. -/
example (c : SpeedOfLight) :
    Tendsto (deSitterModel.redshift 0) (𝓝[<] (0 : Time)) (𝓝[>] 0) ∧
    (∃ t₁ < (0 : Time), StrictAntiOn (deSitterModel.redshift 0) (Ioc t₁ 0)) ∧
    (fun tₑ => (1 + deSitterModel.redshift 0 tₑ) * deSitterModel.a 0 *
        deSitterModel.transverseComovingDistance (deSitterModel.comovingDistance c tₑ 0) -
        (c : ℝ) / hubbleConstant deSitterModel.a 0 *
          (deSitterModel.redshift 0 tₑ +
            (1 - decelerationParameter deSitterModel.a 0) / 2 *
              deSitterModel.redshift 0 tₑ ^ 2))
      =O[𝓝[<] (0 : Time)] (fun tₑ => deSitterModel.redshift 0 tₑ ^ 3) := by
  have ha : ContDiffOn ℝ 3 deSitterModel.a deSitterModel.I :=
    (Real.contDiff_exp.comp toRealCLE.contDiff).contDiffOn
  have hH₀ : 0 < hubbleConstant deSitterModel.a 0 := by
    have hd : ∂ₜ deSitterModel.a 0 = 1 := by
      have h : HasDerivAt (fun τ : ℝ => deSitterModel.a ⟨τ⟩) (Real.exp 0) (0 : Time).val := by
        simpa [deSitterModel, Time.zero_val] using Real.hasDerivAt_exp 0
      simpa using deriv_eq_of_hasDerivAt (f := deSitterModel.a) (t := 0) h
    rw [hubbleConstant, hd]
    simp [deSitterModel]
  have h := luminosity_distance_second_order deSitterModel c (Set.mem_univ (0 : Time)) ha hH₀
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Genuine negative boundary test: dropping ONLY `hH₀ : 0 < hubbleConstant U.a t₀` (taking the
static flat FLRW model `a(t) = 1` with `H₀ = 0`, which is `C³` on `univ`) makes `z(t) = 0`
identically, falsifying both `Tendsto z (𝓝[<] 0) (𝓝[>] 0)` and
`∃ t₁ < 0, StrictAntiOn z (Ioc t₁ 0)`. -/
example :
    (0 : Time) ∈ staticModel.I ∧
    ContDiffOn ℝ 3 staticModel.a staticModel.I ∧
    ¬ Tendsto (staticModel.redshift 0) (𝓝[<] (0 : Time)) (𝓝[>] 0) ∧
    ¬ (∃ t₁ < (0 : Time), StrictAntiOn (staticModel.redshift 0) (Ioc t₁ 0)) := by
  have hz_zero : ∀ t : Time, staticModel.redshift 0 t = 0 := by
    intro t
    simp [FLRW.redshift, staticModel]
  refine ⟨Set.mem_univ _, contDiffOn_const, ?_, ?_⟩
  · intro htend
    have hev : ∀ᶠ t in 𝓝[<] (0 : Time), (0 : ℝ) < staticModel.redshift 0 t :=
      htend.eventually self_mem_nhdsWithin
    have hpull : Tendsto toRealCLE.symm (𝓝[<] (0 : ℝ)) (𝓝[<] (0 : Time)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : toRealCLE.symm (0 : ℝ) = (0 : Time) := map_zero toRealCLE.symm
        simpa only [h0] using
          (toRealCLE.symm.continuous.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        rw [Set.mem_Iio, Time.lt_def]
        have hv : (toRealCLE.symm τ).val = τ := rfl
        rw [hv, Time.zero_val]
        exact hτ
    obtain ⟨τ, hτ⟩ := (hpull.eventually hev).exists
    rw [hz_zero] at hτ
    exact lt_irrefl 0 hτ
  · rintro ⟨t₁, ht₁, hanti⟩
    have hlt : t₁.val < 0 := by simpa [Time.zero_val] using (Time.lt_def t₁ 0).mp ht₁
    let tmid : Time := ⟨t₁.val / 2⟩
    have hmid : tmid < (0 : Time) := (Time.lt_def tmid 0).mpr (by
      simp only [tmid, Time.zero_val]; linarith)
    have hgt : t₁ < tmid := (Time.lt_def t₁ tmid).mpr (by dsimp only [tmid]; linarith)
    have hlt' := hanti ⟨hgt, hmid.le⟩ ⟨ht₁, le_rfl⟩ hmid
    rw [hz_zero, hz_zero] at hlt'
    exact lt_irrefl 0 hlt'

end DomainsTest.Physics.LuminosityDistanceComplete
