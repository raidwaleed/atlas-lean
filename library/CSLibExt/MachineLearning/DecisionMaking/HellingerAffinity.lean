/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HellingerDistance
import Mathlib.Tactic

/-!
# The affinity of two densities and the Hellinger distance

Two laws with densities against a common reference law are close in the Hellinger sense exactly
when the integral of the square root of the product of their densities, their affinity, is close
to one.

* `integrable_toReal_of_isProbabilityMeasure_withDensity`: a measurable density of a probability law
  is finite almost everywhere, and its real values are integrable of integral one.
* `integral_sqrt_mul_eq_one_sub_sq`: for two probability laws with densities $f$ and $g$ against
  a reference law, $\int \sqrt{f g} = 1 - d_{\mathrm{Hell}}^2$, which is
  $1 - D_H^2/2$ with the unnormalized squared Hellinger distance $D_H^2 = 2 d_{\mathrm{Hell}}^2$.
* `integral_sqrt_mul_le_exp`: hence the affinity is at most $\exp(-D_H^2/2)$.
* `integrable_sqrt_mul`, `lintegral_sqrt_mul_eq_ofReal`: the integrand is integrable, and the
  affinity is also the Lebesgue integral of $(f g)^{1/2}$ in the extended nonnegative reals.

**Reading.** The affinity turns a squared Hellinger distance into a factor of at most one, which is
what an exponential moment over a run multiplies.

## Conventions

The densities are measurable functions with values in the extended nonnegative reals. The integrals
are Bochner integrals of their real values, except in the last statement, where the integral is a
Lebesgue integral of extended nonnegative reals and the square root is the power $1/2$.

## References

* Dashti and Stuart, *The Bayesian Approach to Inverse Problems*, arXiv:1302.6989v4,
  Section 7.2.4 (the Hellinger distance with a reference measure).
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability.HellingerDistance
open scoped ENNReal

namespace Cslib.MachineLearning.DecisionMaking

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The density of a probability law.** Let $\rho$ be a law and $f$ a measurable density whose law
$\rho_f$ is a probability law. Then $f$ is finite $\rho$-almost everywhere, and its real values are
integrable of integral $1$.

Source: derived here. -/
theorem integrable_toReal_of_isProbabilityMeasure_withDensity {ρ : Measure Ω} {f : Ω → ℝ≥0∞}
    (hf : Measurable f) [IsProbabilityMeasure (ρ.withDensity f)] :
    (∀ᵐ x ∂ρ, f x ≠ ∞) ∧ Integrable (fun x ↦ (f x).toReal) ρ ∧ ∫ x, (f x).toReal ∂ρ = 1 := by
  have h1 : ∫⁻ x, f x ∂ρ = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, measure_univ]
  have htop : ∫⁻ x, f x ∂ρ ≠ ∞ := by rw [h1]; exact ENNReal.one_ne_top
  refine ⟨(ae_lt_top hf htop).mono fun x hx ↦ hx.ne,
    integrable_toReal_of_lintegral_ne_top hf.aemeasurable htop, ?_⟩
  rw [integral_toReal hf.aemeasurable (ae_lt_top hf htop), h1, ENNReal.toReal_one]

/-- **The square root of a product of two densities is integrable.** Let $\rho$ be a law and $f$,
$g$ measurable densities whose laws $\rho_f$ and $\rho_g$ are probability laws. Then
$x \mapsto \sqrt{f(x)} \sqrt{g(x)}$ is $\rho$-integrable, since it is at most the mean of $f$ and
$g$.

Source: derived here. -/
theorem integrable_sqrt_mul {ρ : Measure Ω} {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) [IsProbabilityMeasure (ρ.withDensity f)]
    [IsProbabilityMeasure (ρ.withDensity g)] :
    Integrable (fun x ↦ √((f x).toReal) * √((g x).toReal)) ρ := by
  have hfi := (integrable_toReal_of_isProbabilityMeasure_withDensity (ρ := ρ) hf).2.1
  have hgi := (integrable_toReal_of_isProbabilityMeasure_withDensity (ρ := ρ) hg).2.1
  refine ((hfi.add hgi).const_mul (1 / 2 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact (hf.ennreal_toReal.sqrt.mul hg.ennreal_toReal.sqrt).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (√((f x).toReal) - √((g x).toReal)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := f x)),
      Real.sq_sqrt (ENNReal.toReal_nonneg (a := g x))]

/-- **The affinity of two densities.** Let $\rho$ be a σ-finite law and $f$, $g$ measurable
densities whose laws $\rho_f$ and $\rho_g$ are probability laws. Then

$$
\int \sqrt{f(x)\, g(x)}\, \mathrm d\rho(x) = 1 - d_{\mathrm{Hell}}(\rho_f, \rho_g)^2 ,
$$

the affinity of the two densities; with the unnormalized squared Hellinger distance
$D_H^2 = 2 d_{\mathrm{Hell}}^2$ of the sources on decision making, the right-hand side is
$1 - D_H^2/2$.

Source: derived here, from the Hellinger distance of two laws with densities
(hellingerDist_withDensity). -/
theorem integral_sqrt_mul_eq_one_sub_sq {ρ : Measure Ω} [SigmaFinite ρ] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) [IsProbabilityMeasure (ρ.withDensity f)]
    [IsProbabilityMeasure (ρ.withDensity g)] :
    ∫ x, √((f x).toReal) * √((g x).toReal) ∂ρ =
      1 - hellingerDist (ρ.withDensity f) (ρ.withDensity g) ^ 2 := by
  obtain ⟨hf_top, hfi, hf1⟩ := integrable_toReal_of_isProbabilityMeasure_withDensity (ρ := ρ) hf
  obtain ⟨hg_top, hgi, hg1⟩ := integrable_toReal_of_isProbabilityMeasure_withDensity (ρ := ρ) hg
  have hsq : ∀ x, (√((f x).toReal) - √((g x).toReal)) ^ 2 =
      (f x).toReal + (g x).toReal - 2 * (√((f x).toReal) * √((g x).toReal)) := fun x ↦ by
    have h1 : √((f x).toReal) ^ 2 = (f x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    have h2 : √((g x).toReal) ^ 2 = (g x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    nlinarith [h1, h2]
  have hsum : Integrable (fun x ↦ (f x).toReal + (g x).toReal) ρ := hfi.add hgi
  have hint : ∫ x, (√((f x).toReal) - √((g x).toReal)) ^ 2 ∂ρ =
      2 - 2 * ∫ x, √((f x).toReal) * √((g x).toReal) ∂ρ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hsq), integral_sub hsum
      ((integrable_sqrt_mul hf hg).const_mul 2), integral_add hfi hgi, hf1, hg1,
      integral_const_mul]
    ring
  rw [hellingerDist_withDensity hf hg hf_top hg_top, Real.sq_sqrt (mul_nonneg (by norm_num)
    (integral_nonneg fun x ↦ by positivity)), hint]
  ring

/-- **The affinity is at most an exponential of the squared Hellinger distance.** Let $\rho$ be a
σ-finite law and $f$, $g$ measurable densities whose laws $\rho_f$ and $\rho_g$ are probability
laws. Then

$$
\int \sqrt{f g}\, \mathrm d\rho \le \exp\Big(-\tfrac{1}{2} D_H^2(\rho_f, \rho_g)\Big) ,
$$

with $D_H^2 = 2 d_{\mathrm{Hell}}^2$ the unnormalized squared Hellinger distance.

Source: derived here, from the affinity of two densities (integral_sqrt_mul_eq_one_sub_sq) and
$1 - u \le e^{-u}$. -/
theorem integral_sqrt_mul_le_exp {ρ : Measure Ω} [SigmaFinite ρ] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) [IsProbabilityMeasure (ρ.withDensity f)]
    [IsProbabilityMeasure (ρ.withDensity g)] :
    ∫ x, √((f x).toReal) * √((g x).toReal) ∂ρ ≤
      Real.exp (-(1 / 2) * (2 * hellingerDist (ρ.withDensity f) (ρ.withDensity g) ^ 2)) := by
  rw [integral_sqrt_mul_eq_one_sub_sq hf hg]
  have h := Real.add_one_le_exp (-(hellingerDist (ρ.withDensity f) (ρ.withDensity g) ^ 2))
  have heq : -(1 / 2) * (2 * hellingerDist (ρ.withDensity f) (ρ.withDensity g) ^ 2) =
      -(hellingerDist (ρ.withDensity f) (ρ.withDensity g) ^ 2) := by ring
  rw [heq]
  linarith

/-- **The affinity as an integral of extended nonnegative reals.** Let $\rho$ be a σ-finite law and
$f$, $g$ measurable densities whose laws $\rho_f$ and $\rho_g$ are probability laws. The Lebesgue
integral of $(f g)^{1/2}$ against $\rho$ is $1 - d_{\mathrm{Hell}}(\rho_f, \rho_g)^2$, read as an
extended nonnegative real.

Source: derived here, from the affinity of two densities (integral_sqrt_mul_eq_one_sub_sq). -/
theorem lintegral_sqrt_mul_eq_ofReal {ρ : Measure Ω} [SigmaFinite ρ] {f g : Ω → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) [IsProbabilityMeasure (ρ.withDensity f)]
    [IsProbabilityMeasure (ρ.withDensity g)] :
    ∫⁻ x, (f x * g x) ^ (1 / 2 : ℝ) ∂ρ =
      ENNReal.ofReal (1 - hellingerDist (ρ.withDensity f) (ρ.withDensity g) ^ 2) := by
  rw [← integral_sqrt_mul_eq_one_sub_sq hf hg, ofReal_integral_eq_lintegral_ofReal
    (integrable_sqrt_mul hf hg) (Filter.Eventually.of_forall fun x ↦ by positivity)]
  refine lintegral_congr_ae ?_
  filter_upwards [(integrable_toReal_of_isProbabilityMeasure_withDensity (ρ := ρ) hf).1,
    (integrable_toReal_of_isProbabilityMeasure_withDensity (ρ := ρ) hg).1] with x hfx hgx
  rw [← Real.sqrt_mul ENNReal.toReal_nonneg, ← ENNReal.toReal_mul, Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal (ENNReal.mul_ne_top hfx hgx)]

end Cslib.MachineLearning.DecisionMaking
