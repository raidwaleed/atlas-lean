/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Effective sampling area of a spatial capture–recapture survey

The survey region is a set `S` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, whose `volume`
is Lebesgue (area) measure. For detection parameters `θ` in a type `Θ`, the function
`p : EuclideanSpace ℝ (Fin 2) → Θ → ℝ` gives the probability `p x θ` that an individual with
activity centre `x` is detected at least once over the whole survey. The effective sampling area
is `a(θ) = ∫_S p(x; θ) dx`.

When `S` is measurable with finite positive area and, for this `θ`, `x ↦ p x θ` is measurable on
`S` and takes values in `[0, 1]` there, `0 ≤ a(θ) ≤ area S`, where the area is `volume.real S`.

The interpretation of `D a(θ)` as the expected number of distinct detections at constant density `D`
under independent detection of centres, the resulting comparison with a perfectly detecting survey
of area `a(θ)`, and the remark that `a(θ)` is not the sum of the physical areas of the detectors are
not formalised here.

## Main definitions

* `effectiveSamplingArea`: the effective sampling area `∫_S p(x; θ) dx`.

## Main results

* `effectiveSamplingArea_mem_Icc`: under the hypotheses above, the effective sampling area lies
  between `0` and the area of `S`.

## References

* D. L. Borchers and M. G. Efford, "Spatially Explicit Maximum Likelihood Methods for
  Capture–Recapture Studies", *Biometrics* 64 (2008), 377–385, §§3.1–3.2, equation (2)
  (not read; unverified).
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics

open MeasureTheory

/-- The **effective sampling area** `a(θ) = ∫_S p(x; θ) dx` of a survey region `S` in the
Euclidean plane, for detection parameters `θ`, where `p x θ` is the probability that an individual
with activity centre `x` is detected at least once over the whole survey. The integral is against
`volume`, Lebesgue (area) measure on `EuclideanSpace ℝ (Fin 2)`, restricted to `S`.

The definition takes any set `S` and any real function `p`; for measurable `S` only the values of
`p` on `S` enter. In the intended setting `S` is measurable with finite positive area and
`x ↦ p x θ` is measurable on `S` with values in `[0, 1]`, as in `effectiveSamplingArea_mem_Icc`.
Outside that setting Lean's Bochner integral is still defined: it is `0` whenever `x ↦ p x θ` is
not integrable on `S`. -/
noncomputable def effectiveSamplingArea {Θ : Type*} (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2) → Θ → ℝ) (θ : Θ) : ℝ :=
  ∫ x in S, p x θ

/-- **Bounds for the effective sampling area.** Let `S` be a measurable set in the Euclidean
plane with finite positive area, and fix detection parameters `θ`. Suppose that `x ↦ p x θ`,
restricted to `S`, is measurable and that `0 ≤ p x θ ≤ 1` for every `x ∈ S`. Then
`0 ≤ effectiveSamplingArea S p θ ≤ volume.real S`, the area of `S`.

The positivity of the area, `_hS_pos`, belongs to the setting but is not needed for these bounds:
when `S` has area zero both bounds are `0`. -/
theorem effectiveSamplingArea_mem_Icc {Θ : Type*} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2) → Θ → ℝ} {θ : Θ} (hS : MeasurableSet S)
    (hS_fin : volume S < ⊤) (_hS_pos : 0 < volume S)
    (hp_meas : Measurable fun x : S => p x θ) (hp : ∀ x ∈ S, p x θ ∈ Set.Icc 0 1) :
    effectiveSamplingArea S p θ ∈ Set.Icc 0 (volume.real S) := by
  have hint : IntegrableOn (fun x => p x θ) S := by
    refine IntegrableOn.of_bound hS_fin
      (aemeasurable_restrict_of_measurable_subtype hS hp_meas).aestronglyMeasurable 1 ?_
    refine ae_restrict_of_forall_mem hS fun x hx => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hp x hx).1], (hp x hx).2⟩
  refine ⟨setIntegral_nonneg hS fun x hx => (hp x hx).1, ?_⟩
  calc effectiveSamplingArea S p θ ≤ ∫ _ in S, (1 : ℝ) :=
        setIntegral_mono_on hint (integrableOn_const hS_fin.ne) hS fun x hx => (hp x hx).2
    _ = volume.real S := by simp

end Domains.Biology.PopulationGenetics
