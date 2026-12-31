/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Fourier normalization: hertz versus angular frequency

Two normalizations of the Fourier transform on `ℝ` are in common use, and
they differ by where the factor `2π` sits:

* hertz (cycles per unit time): `F f ξ = ∫ t, e^{-2πitξ} f t`, and
* angular frequency (radians per unit time): `F_ω f ω = ∫ t, e^{-iωt} f t`,

related by `ω = 2πξ`, i.e. `F_ω f ω = F f (ω / (2π))`. Neither convention
as used here carries a `1 / √(2π)` prefactor. Mathlib's `𝓕` is the hertz
form: on `ℝ`,
`𝓕 f w = ∫ v, Complex.exp (↑(-2 * π * v * w) * Complex.I) • f v`
(`Real.fourier_real_eq_integral_exp_smul` in
`Mathlib/Analysis/Fourier/FourierTransform.lean`).

This file defines the angular form `fourierAngular` and records, for any
function `f : ℝ → ℂ`, the standard identities in both conventions:
`fourierAngular f ω = 𝓕 f (ω / (2π))`; conjugate symmetry
`𝓕 f (-ξ) = conj (𝓕 f ξ)` for real-valued `f`; the delay rules
`𝓕 (f (· - a)) ξ = e^{-2πiaξ} 𝓕 f ξ` and
`fourierAngular (f (· - a)) ω = e^{-iaω} fourierAngular f ω`; and the
modulation rule `𝓕 (e^{2πiat} f t) ξ = 𝓕 f (ξ - a)`. Because Mathlib's
totalized Bochner integral returns `0` when an integrand is not integrable,
these identities hold without requiring `Integrable f`. Transforms are taken
of raw functions into `ℂ` against Lebesgue measure on `ℝ`.

Provenance: these are the classical Fourier identities, specialized to
Mathlib's hertz convention `𝓕` as displayed above; this file is the
standard Fourier normalization conventions. The normalizations and signs can
all be checked against the formulas in this docstring and the cited Mathlib
characterization of `𝓕`.
-/

open MeasureTheory
open scoped FourierTransform

@[expose] public section

namespace ControlTheory

/-- The Fourier transform in angular frequency `ω`: `∫ t, e^{-iωt} * f t`.
Mathlib's `𝓕` uses frequency in hertz (`e^{-2πitξ}`), so the angular form at
`ω` is the hertz form at `ω / (2π)`; see `fourierAngular_eq`. -/
noncomputable def fourierAngular (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (↑(-(ω * t)) * Complex.I) * f t

private lemma angularPhase (t ω : ℝ) :
    -2 * Real.pi * t * (ω / (2 * Real.pi)) = -(t * ω) := by
  field_simp

/-- Angular/hertz agreement: for any `f : ℝ → ℂ` (integrability is not
needed for the Bochner-integral identity), the angular-frequency transform at
`ω` is Mathlib's hertz transform `𝓕` at `ω / (2π)`. -/
theorem fourierAngular_eq {f : ℝ → ℂ} (ω : ℝ) :
    fourierAngular f ω = 𝓕 f (ω / (2 * Real.pi)) := by
  simp only [fourierAngular, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul,
    angularPhase, mul_comm ω]

/-- Conjugate symmetry in the hertz convention: for any real-valued `f`
(viewed in `ℂ`; integrability is not needed for the Bochner-integral identity),
`𝓕 f (-ξ) = conj (𝓕 f ξ)`. -/
theorem fourier_neg_eq_conj_of_real {f : ℝ → ℝ} (ξ : ℝ) :
    𝓕 (fun t => ((f t : ℝ) : ℂ)) (-ξ) = starRingEnd ℂ (𝓕 (fun t => ((f t : ℝ) : ℂ)) ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_conj]
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    map_neg, mul_neg, Complex.ofReal_neg, neg_mul]

/-- Time-shift phase rule in the hertz convention: for any `f : ℝ → ℂ`,
delaying by `a` multiplies the transform by `e^{-2πiaξ}` (integrability is not
needed for the Bochner-integral identity). -/
theorem fourier_shift {f : ℝ → ℂ} (a ξ : ℝ) :
    𝓕 (fun t => f (t - a)) ξ =
      Complex.exp (↑(-2 * Real.pi * a * ξ) * Complex.I) * 𝓕 f ξ := by
  simp only [Real.fourier_real_eq, ← Fourier.fourierIntegral_def]
  simpa only [Function.comp_def, sub_eq_add_neg, Circle.smul_def, Real.fourierChar_apply,
    smul_eq_mul, neg_mul, mul_neg, mul_assoc] using
    congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume f (-a)) ξ

/-- Modulation phase rule in the hertz convention: for any `f : ℝ → ℂ`,
multiplying by `e^{2πiat}` shifts the transform argument by `a` (integrability
is not needed for the Bochner-integral identity). -/
theorem fourier_modulation {f : ℝ → ℂ} (a ξ : ℝ) :
    𝓕 (fun t => Complex.exp (↑(2 * Real.pi * a * t) * Complex.I) * f t) ξ =
      𝓕 f (ξ - a) := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
  congr 1 with t
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 4
  ring

/-- Time-shift phase rule in the angular convention: for any `f : ℝ → ℂ`,
delaying by `a` multiplies `fourierAngular` by `e^{-iaω}` (integrability is not
needed for the Bochner-integral identity). -/
theorem fourierAngular_shift {f : ℝ → ℂ} (a ω : ℝ) :
    fourierAngular (fun t => f (t - a)) ω =
      Complex.exp (↑(-(a * ω)) * Complex.I) * fourierAngular f ω := by
  rw [fourierAngular_eq, fourierAngular_eq, fourier_shift, angularPhase]

end ControlTheory
