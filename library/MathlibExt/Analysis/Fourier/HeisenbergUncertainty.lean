/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Heisenberg's uncertainty principle for Schwartz functions

For a Schwartz function `f : ℝ → ℂ`, position and momentum cannot both be
sharply localized: with `A = ∫ ‖f x‖²`, `X = ∫ x² ‖f x‖²` and
`D = ∫ ‖f' x‖²`,
`(∫ ‖f x‖²)² ≤ 4 * (∫ x² ‖f x‖²) * (∫ ‖f' x‖²)`.
With the Fourier normalization `𝓕 f ξ = ∫ f(x) e ^ (-2 * π * I * x * ξ) dx`
used by Mathlib, the Fourier second moment about zero is `∫ ξ² ‖𝓕 f ξ‖²`,
and the inequality becomes
`(∫ ‖f x‖²)² ≤ 16 * π² * (∫ x² ‖f x‖²) * (∫ ξ² ‖𝓕 f ξ‖²)`.

The L2-normalized corollary
`integral_sq_mul_norm_sq_mul_integral_sq_mul_norm_fourier_sq_ge`
in namespace `MathlibExt.Analysis.Fourier.HeisenbergUncertaintyFourierWanted`
gives `(∫ x² ‖f x‖²) * (∫ ξ² ‖𝓕 f ξ‖²) ≥ 1 / (16 * π²)` when `∫ ‖f x‖² = 1`.
It keeps the name, namespace, and statement of the completed `WantedExt` target,
a port of MA-ProofBench `ma_proofbench_l2_57`.

The proof is the classical one, carried out once for a Schwartz function `f` on `ℝ`
with values in a real inner product space and an arbitrary center `a`. Integration by
parts gives `∫ ‖f x‖² = -2 * ∫ (x - a) * ⟪f x, f' x⟫`, and the Cauchy–Schwarz inequality
in `L²` bounds the square of the integral on the right by
`(∫ (x - a)² * ‖f x‖²) * (∫ ‖f' x‖²)`. The real and complex cases take `a = 0`; the
Fourier form follows from the complex case, Plancherel and the Fourier differentiation
formula. The shifted form measures the position second moment about any
center `a`. For positive L2 mass, the centered form uses the mean position.
Zero L2 mass occurs only for `f = 0`, where the center is `0 / 0 = 0` by Lean's convention.
Only the position factor is centered; the derivative factor is unchanged.

This is a companion to the Fourier-series and Hilbert-space material of
`v1/Atlas/IntroductionToFunctionalAnalysis/code/` (Fejér, Bessel, Parseval);
Heisenberg's principle itself is not one of the 72 v1 targets.
-/

open MeasureTheory
open scoped SchwartzMap RealInnerProductSpace

@[expose] public section

namespace MathlibExt.Analysis.Fourier.HeisenbergUncertainty

/-! ### Values in a real inner product space -/

/-- Integration by parts for a Schwartz function `f` on `ℝ` with values in a real inner product
space and any `a : ℝ`: `∫ ‖f x‖² = -2 * ∫ (x - a) * ⟪f x, f' x⟫`. -/
private theorem integral_norm_sq_eq_neg_two_mul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : 𝓢(ℝ, F)) (a : ℝ) :
    ∫ x, ‖f x‖ ^ 2 = -2 * ∫ x, (x - a) * ⟪f x, deriv f x⟫ := by
  set g := SchwartzMap.smulLeftCLM F (fun x : ℝ => x - a) f
  have hg (x : ℝ) : g x = (x - a) • f x := SchwartzMap.smulLeftCLM_apply_apply (by fun_prop) f x
  have hg' (x : ℝ) : deriv g x = (x - a) • deriv f x + f x := by
    simpa [funext hg] using (((hasDerivAt_id x).sub_const a).fun_smul (f.hasDerivAt x)).deriv
  have h : ∫ x, ⟪f x, deriv g x⟫ = -∫ x, ⟪deriv f x, g x⟫ :=
    SchwartzMap.integral_bilinear_deriv_right_eq_neg_left f g (innerSL ℝ)
  have hI : Integrable fun x => ⟪deriv f x, g x⟫ :=
    (SchwartzMap.pairing (innerSL ℝ) (SchwartzMap.derivCLM ℝ F f) g).integrable
  simp only [hg, hg', inner_add_right, real_inner_smul_right, real_inner_comm (f _),
    real_inner_self_eq_norm_sq] at h hI
  rw [integral_add hI (f.memLp 2 two_ne_zero).norm.integrable_sq] at h
  linarith

/-- Heisenberg's inequality for a Schwartz function `f` on `ℝ` with values in a real inner product
space, with the position second moment measured about any `a : ℝ`:
`(∫ ‖f x‖²)² ≤ 4 * (∫ (x - a)² * ‖f x‖²) * (∫ ‖f' x‖²)`. -/
private theorem heisenberg_uncertainty_general {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f : 𝓢(ℝ, F)) (a : ℝ) :
    (∫ x, ‖f x‖ ^ 2) ^ 2
      ≤ 4 * (∫ x, (x - a) ^ 2 * ‖f x‖ ^ 2) * (∫ x, ‖deriv f x‖ ^ 2) := by
  have ha : (fun x : ℝ => x - a).HasTemperateGrowth := by fun_prop
  have hL (g h : 𝓢(ℝ, F)) : ⟪g.toLp 2, h.toLp 2⟫ = ∫ x, ⟪g x, h x⟫ :=
    integral_congr_ae <| by
      filter_upwards [g.coeFn_toLp two_ne_zero, h.coeFn_toLp two_ne_zero] with x hg hh using by
        rw [hg, hh]
  have h := real_inner_mul_inner_self_le
    ((SchwartzMap.smulLeftCLM F (fun x => x - a) f).toLp 2) ((SchwartzMap.derivCLM ℝ F f).toLp 2)
  simp only [hL, SchwartzMap.smulLeftCLM_apply_apply ha, SchwartzMap.derivCLM_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs] at h
  rw [integral_norm_sq_eq_neg_two_mul f a]
  linarith

/-! ### Integration by parts -/

/-- The integration-by-parts identity underlying Heisenberg's inequality:
for real-valued Schwartz `f`, `∫ (f x)² = -2 * ∫ x * f x * f' x`. -/
theorem schwartz_integral_sq_eq_neg_two_mul (f : 𝓢(ℝ, ℝ)) :
    ∫ x, (f x) ^ 2 = -2 * ∫ x, x * (f x * deriv f x) := by
  simpa [mul_comm (deriv f _)] using integral_norm_sq_eq_neg_two_mul f 0

/-! ### The real case -/

/-- **Heisenberg's uncertainty principle** for real-valued Schwartz functions:
`(∫ (f x)²)² ≤ 4 * (∫ x² * (f x)²) * (∫ (f' x)²)`. -/
theorem heisenberg_uncertainty_real (f : 𝓢(ℝ, ℝ)) :
    (∫ x, (f x) ^ 2) ^ 2
      ≤ 4 * (∫ x, x ^ 2 * (f x) ^ 2) * (∫ x, (deriv f x) ^ 2) := by
  simpa using heisenberg_uncertainty_general f 0

/-! ### The complex case -/

/-- **Heisenberg's uncertainty principle** for complex-valued Schwartz functions:
`(∫ ‖f x‖²)² ≤ 4 * (∫ x² * ‖f x‖²) * (∫ ‖f' x‖²)`. -/
theorem heisenberg_uncertainty_complex (f : 𝓢(ℝ, ℂ)) :
    (∫ x, ‖f x‖ ^ 2) ^ 2
      ≤ 4 * (∫ x, x ^ 2 * ‖f x‖ ^ 2) * (∫ x, ‖deriv f x‖ ^ 2) := by
  simpa using heisenberg_uncertainty_general f 0

/-! ### The Fourier form -/

/-- **Heisenberg's uncertainty principle** in Fourier form: with Mathlib's
Fourier normalization, the Fourier second moment about zero is `∫ ξ² * ‖𝓕 f ξ‖²`, and
`(∫ ‖f x‖²)² ≤ 16 * π² * (∫ x² * ‖f x‖²) * (∫ ξ² * ‖𝓕 f ξ‖²)`. -/
theorem heisenberg_uncertainty_fourier (f : 𝓢(ℝ, ℂ)) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ 16 * Real.pi ^ 2 * (∫ x, x ^ 2 * ‖f x‖ ^ 2)
      * (∫ ξ, ξ ^ 2 * ‖FourierTransform.fourier f ξ‖ ^ 2) := by
  have hF (ξ : ℝ) : ‖FourierTransform.fourier (SchwartzMap.derivCLM ℂ ℂ f) ξ‖ ^ 2
      = (2 * Real.pi) ^ 2 * (ξ ^ 2 * ‖FourierTransform.fourier f ξ‖ ^ 2) := by
    have h : FourierTransform.fourier (SchwartzMap.derivCLM ℂ ℂ f) ξ
        = (2 * Real.pi * Complex.I * ξ) • FourierTransform.fourier f ξ :=
      congrFun (Real.fourier_deriv f.integrable f.differentiable
        (SchwartzMap.derivCLM ℂ ℂ f).integrable) ξ
    simp [h, mul_pow, mul_assoc]
  have hP := SchwartzMap.integral_norm_sq_fourier (SchwartzMap.derivCLM ℂ ℂ f)
  simp only [hF, integral_const_mul, SchwartzMap.derivCLM_apply] at hP
  exact (heisenberg_uncertainty_complex f).trans_eq (by rw [← hP]; ring)

/-! ### Shifting and centering the position factor -/

/-- **Heisenberg's uncertainty principle** about an arbitrary center `a`:
the position second moment is measured about `a`; the derivative factor is unchanged. -/
theorem heisenberg_uncertainty_shifted (f : 𝓢(ℝ, ℂ)) (a : ℝ) :
    (∫ x, ‖f x‖ ^ 2) ^ 2
      ≤ 4 * (∫ x, (x - a) ^ 2 * ‖f x‖ ^ 2) * (∫ x, ‖deriv f x‖ ^ 2) :=
  heisenberg_uncertainty_general f a

/-- **Heisenberg's uncertainty principle** with the position factor centered: for
`μ = (∫ y * ‖f y‖²) / (∫ ‖f x‖²)`, the position second moment about `μ` satisfies
the same bound. For positive L2 mass, `μ` is the mean position. Zero L2 mass occurs
only for `f = 0`, where `μ = 0 / 0 = 0` by Lean's convention.
Only the position factor is centered. -/
theorem heisenberg_uncertainty_centered (f : 𝓢(ℝ, ℂ)) :
    (∫ x, ‖f x‖ ^ 2) ^ 2 ≤ 4
      * (∫ x, (x - (∫ y, y * ‖f y‖ ^ 2) / (∫ z, ‖f z‖ ^ 2)) ^ 2 * ‖f x‖ ^ 2)
      * (∫ x, ‖deriv f x‖ ^ 2) :=
  heisenberg_uncertainty_shifted f _

end MathlibExt.Analysis.Fourier.HeisenbergUncertainty

/-
# The normalized Fourier corollary with constant 1/(16π²)

Copyright (c) 2026 OpenBMB

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Attribution and modification notice: the normalized statement below is taken from
openbmb/ma-proofbench at commit 31bab4c78fd1b0c464e767d62e9202163d1e9029,
`benchmark/level2/ma_proofbench_l2_57.lean` (MA-ProofBench, L. Pu et al.,
*MA-ProofBench: A Two-Tiered Evaluation of LLMs for Theorem Proving in Mathematical Analysis*,
arXiv:2606.13782; byte-identical to the Hugging Face dataset openbmb/MA-ProofBench),
distributed under the MIT License above. The source's helper Fourier transform is replaced
by Mathlib's `𝓕 (⇑ψ)`, with the same `∫ ψ(x) e^{-2πixξ} dx` normalization. The declaration
retains the name, namespace, and statement of the completed target from
`WantedExt/Analysis/Fourier/HeisenbergUncertaintyFourierWanted.lean` and is proved as a
normalized corollary of `HeisenbergUncertainty.heisenberg_uncertainty_fourier`.
Port changes: the source's top-level `ma_proofbench_l2_57` was renamed to
`integral_sq_mul_norm_sq_mul_integral_sq_mul_norm_fourier_sq_ge` and placed in namespace
`MathlibExt.Analysis.Fourier.HeisenbergUncertaintyFourierWanted`. The problem docstring
was moved onto this declaration, its exercise sentence was reworded as a declarative
corollary description, and a proof was supplied.
-/

open scoped FourierTransform

namespace MathlibExt.Analysis.Fourier.HeisenbergUncertaintyFourierWanted

/-- Denote by $\mathcal{S}(\mathbb{R})$ the Schwartz space on $\mathbb{R}$ consisting of all
complex-valued $C^\infty$ functions $f(x)$ on $\mathbb{R}$ such that
\[
\sup_{x\in\mathbb{R}} |x|^k \left|\frac{d^\ell f}{dx^\ell}(x)\right| < \infty
\quad\text{for all } k,\ell\in\mathbb{N}\cup\{0\}.
\]
Suppose $\psi(x)\in\mathcal{S}(\mathbb{R})$ satisfies
\[
\int_{-\infty}^{\infty}|\psi(x)|^2\,dx=1.
\]
Denote by $\hat{\psi}(\xi)$ the Fourier transform of $\psi(x)$ defined by
\[
\hat{\psi}(\xi)=\int_{-\infty}^{\infty}\psi(x)e^{-2\pi i x\xi}\,dx.
\]
The normalized Fourier Heisenberg corollary then gives
\[
\left(\int_{-\infty}^{\infty} x^2|\psi(x)|^2\,dx\right)
\left(\int_{-\infty}^{\infty} \xi^2|\hat{\psi}(\xi)|^2\,d\xi\right)
\ge \frac{1}{16\pi^2}.
\]

Lean variant: the Fourier transform is Mathlib's `𝓕`, which has the source's normalization `∫ ψ(x)
e^{-2πixξ} dx`, instead of the source's helper definition.

Source: MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Functional analysis;
Distributions, generalized functions, distribution spaces),
`benchmark/level2/ma_proofbench_l2_57.lean` at openbmb/ma-proofbench@31bab4c, with the change
above.
-/
public theorem integral_sq_mul_norm_sq_mul_integral_sq_mul_norm_fourier_sq_ge
    (ψ : SchwartzMap ℝ ℂ)
    (hL2 : (∫ x : ℝ, ‖ψ x‖ ^ 2) = 1) :
    ( (∫ x : ℝ, (x ^ 2) * (‖ψ x‖ ^ 2)) *
        (∫ ξ : ℝ, (ξ ^ 2) * (‖𝓕 (⇑ψ) ξ‖ ^ 2)) )
      ≥ 1 / (16 * Real.pi ^ 2) := by
  apply (div_le_iff₀' (by positivity : (0 : ℝ) < 16 * Real.pi ^ 2)).2
  simpa only [hL2, one_pow, mul_assoc, SchwartzMap.fourier_coe] using
    HeisenbergUncertainty.heisenberg_uncertainty_fourier ψ

end MathlibExt.Analysis.Fourier.HeisenbergUncertaintyFourierWanted
