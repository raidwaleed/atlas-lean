/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.BandCutoff
public import MathlibExt.Analysis.FractalUncertainty.CutoffMass
public import MathlibExt.Analysis.FractalUncertainty.ScaleIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From a single uniform loss to the multiscale inequality

The only loss estimate needed here is at unit physical scale. At each step the support of
the compact spectral representative lies in a fixed tube after dilation. Both the spectral
radius and the line-porosity interval in the loss estimate vary with that dilation.
-/

open MeasureTheory FourierTransform Set Metric Real
open scoped Pointwise

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p D κ ν h r : ℝ} {X Y : Set E}

/-- At every `H > 1`, a compact `L²` spectrum supported on a set of radius at most `D*H`
with `p`-line holes at lengths in `(1,H)` has at least a fraction `κ` of its inverse mass
on `W`. The sets `V,W` are measurable, `V` contains a closed `p/4`-ball centered within
`1/2` of every point, and `W` contains the closed `p/2`-ball about each point of `V`. -/
public abbrev UniformLoss (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (p D κ : ℝ) : Prop :=
  ∀ H : ℝ, 1 < H → ∀ S : Set E, (∀ z ∈ S, ‖z‖ ≤ D * H) →
    (∀ l ∈ Ioo (1 : ℝ) H, ∀ a b : E, dist a b = l →
      ∃ z ∈ segment ℝ a b, closedBall z (p * l) ∩ S = ∅) →
    ∀ V W : Set E, MeasurableSet V → MeasurableSet W →
    (∀ x, ∃ c ∈ closedBall x (1 / 2), closedBall c (p / 4) ⊆ V) →
    (∀ x ∈ V, ∀ z, dist x z ≤ p / 2 → z ∈ W) →
    ∀ F : E → ℂ, Spectrum F → Function.support F ⊆ S →
    κ * mass volume (𝓕⁻ F) ≤ mass volume (W.indicator (𝓕⁻ F))

private lemma rescaled_loss (hl : UniformLoss E p (D + 1) κ) (hp : 0 < p) (hp' : p ≤ 1)
    (hpν : 2 * p ≤ ν) (hh : 0 < h) (hr : h < r) (hr' : r < 1)
    (hX : ∀ y, ∃ x ∈ closedBall y (r / 2), closedBall x (ν * r) ∩ X = ∅)
    (hb : ∀ y ∈ Y, ‖y‖ ≤ D / h)
    (hY : ∀ l ∈ Ioo (1 : ℝ) h⁻¹, ∀ a b : E, dist a b = l →
      ∃ z ∈ segment ℝ a b, closedBall z (ν * l) ∩ Y = ∅)
    {F : E → ℂ} (hf : Spectrum F) (hs : ∀ ξ ∈ Function.support F, r • ξ ∈ tube Y p r) :
    κ * mass volume (𝓕⁻ F) ≤ mass volume ((thickening (p * r) X)ᶜ.indicator (𝓕⁻ F)) := by
  have hr0 := hh.trans hr
  have hs' : Function.support (dilateSpectrum r F) ⊆ tube Y p r := by
    intro ξ hξ
    simpa only [smul_inv_smul₀ hr0.ne'] using hs _ (support_dilate hξ)
  have hl' := hl (r / h) ((one_lt_div hh).mpr hr) (tube Y p r)
    (tube_radius hr0 hr hh hp' hb) (tube_lines hp hpν hr0 hr' hY)
    (exterior X r (3 * p / 2)) (exterior X r p)
    (closed_exterior _ _ _).measurableSet (closed_exterior _ _ _).measurableSet
    (exterior_holes hp hpν hr0 hX) (fun _ hx _ hz ↦ exterior_mono hr0 hx hz)
    _ (hf.dilate hr0) hs'
  have hinv : 𝓕⁻ (dilateSpectrum r F) = fun x ↦ 𝓕⁻ F (r • x) := funext (inverse_dilate hr0 _)
  have hind : (exterior X r p).indicator (𝓕⁻ (dilateSpectrum r F)) =
      fun x ↦ (thickening (p * r) X)ᶜ.indicator (𝓕⁻ F) (r • x) := by
    funext x
    by_cases hx : r • x ∈ (thickening (p * r) X)ᶜ
    · rw [indicator_of_mem (show x ∈ exterior X r p from hx), indicator_of_mem hx, hinv]
    rw [indicator_of_notMem (show x ∉ exterior X r p from hx), indicator_of_notMem hx]
  rw [hind, hinv, mass_comp_smul hr0, mass_comp_smul hr0, mul_left_comm] at hl'
  exact le_of_mul_le_mul_left hl' (by positivity)

/-- Assume `0 < p,κ ≤ 1`, `2p ≤ ν`, and uniform loss `κ` at radius factor `D+1`.
For `h > 0`, let bounded measurable `X` have `ν`-ball holes at scales in `(h,1)` and let
`Y` lie within radius `D/h` with `ν`-line holes at lengths in `(1,1/h)`. For each compact
`L²` spectrum supported in `Y`, its inverse has at most a fraction `(2h)^β` of its mass
on `X`, for a common `β > 0`. -/
public theorem multiscale_mass (hl : UniformLoss E p (D + 1) κ) (hp : 0 < p) (hp' : p ≤ 1)
    (hpν : 2 * p ≤ ν) (hk : 0 < κ) (hk' : κ ≤ 1) :
    ∃ β : ℝ, 0 < β ∧ ∀ h : ℝ, 0 < h → ∀ X Y : Set E,
    MeasurableSet X → Bornology.IsBounded X →
    (∀ y, ∀ r ∈ Ioo h 1, ∃ x ∈ closedBall y (r / 2), closedBall x (ν * r) ∩ X = ∅) →
    (∀ y ∈ Y, ‖y‖ ≤ D / h) →
    (∀ l ∈ Ioo (1 : ℝ) h⁻¹, ∀ a b : E, dist a b = l →
      ∃ z ∈ segment ℝ a b, closedBall z (ν * l) ∩ Y = ∅) →
    ∀ F : E → ℂ, Spectrum F → Function.support F ⊆ Y →
    mass volume (X.indicator (𝓕⁻ F)) ≤ (2 * h) ^ β * mass volume (𝓕⁻ F) := by
  obtain ⟨M, hM, hcut⟩ := exists_band_cutoff (E := E) hp (show 0 < κ / 8 by positivity)
  let T := 1 + 2 * M / p
  have hT : 1 < T := lt_add_of_pos_right _ (by positivity)
  have hT0 := zero_lt_one.trans hT
  have hspace : p / 2 + M ≤ T * (p / 2) := by unfold T; field_simp; linarith
  obtain ⟨β, hβ, hiter⟩ := power_of_step (α := E → ℂ) (q := 1 - κ / 2) (a := 1 - κ / 4)
    (by linarith) (by linarith) hT
  refine ⟨β, hβ, ?_⟩
  intro h hh X Y hm hb hX hD hY F hf hs
  let Q := fun r (u : E → ℂ) ↦ Spectrum u ∧ ∀ ξ ∈ Function.support u, r • ξ ∈ tube Y p r
  refine hiter h hh Q (fun u ↦ mass volume (X.indicator (𝓕⁻ u)))
    (fun u ↦ mass volume (𝓕⁻ u))
    (fun _ _ hu ↦ ⟨mass_indicator_le hu.1.inverse_mem _, mass_nonneg _ _⟩) ?_
    F ⟨hf, fun ξ hξ ↦ mem_tube_of_mem hp (hs hξ)⟩
  intro r hr hr' u hu
  have hr0 := hh.trans hr
  obtain ⟨G, hG, hc, hg, hle, hin, hout⟩ := hcut X hb r hr0
  obtain ⟨w, hw, hw', he⟩ := hu.1.multiply hG hc
  have hL := rescaled_loss hl hp hp' hpν hh hr hr' (fun y ↦ hX y r ⟨hr, hr'⟩)
    hD hY hu.1 hu.2
  have hboth := cutoff_mass hm isOpen_thickening.measurableSet.compl hu.1.inverse_mem hw.inverse_mem
    hk' hL he hle hin hout
  refine ⟨w, ⟨hw, ?_⟩, hboth⟩
  intro ξ hξ
  obtain ⟨z, hz, x, hx, rfl⟩ := mem_add.mp (hw' hξ)
  apply tube_step hr0 hT0 hspace (hu.2 x hx)
  rw [dist_eq_norm, add_sub_cancel_right]
  exact hg z hz

end FractalUncertainty
