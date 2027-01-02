/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HerglotzNevanlinna
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Real-line representing data for Herglotz–Nevanlinna functions

The measure need not be finite, so the two terms of the compensated kernel are integrated
as a single function. The pointwise criterion uses ordinary integrability of the real weight.
-/

@[expose] public section

open MeasureTheory UpperHalfPlane
open scoped ENNReal

namespace MathlibExt.Analysis.Complex

/-- Real numbers $a,b$ and a positive Borel measure $\mu$ on $\mathbb R$ represent a holomorphic
self-map $F$ of the upper half-plane if $b\ge 0$, $\int (1+t^2)^{-1}\,d\mu(t)<\infty$ and, for
all $z$ in that half-plane, $F(z)=a+bz+\int K_z\,d\mu$ with the integrable kernel
$K_z(t)=1/(t-z)-t/(1+t^2)$.

Source: [Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to
Schrödinger Operators* (2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, p. 121,
real-line representation in Theorem 3.20, (3.94)–(3.95))][teschl2014mathematical]. -/
def HasHerglotzNevanlinnaRepresentation (F : ℂ → ℂ) (a b : ℝ) (μ : @Measure ℝ (borel ℝ)) : Prop :=
  IsHerglotzNevanlinna F ∧ 0 ≤ b ∧
    (∫⁻ t, ENNReal.ofReal (1 / (1 + t ^ 2)) ∂μ) < ∞ ∧
    ∀ z ∈ upperHalfPlaneSet,
      let K : ℝ → ℂ := fun t ↦ 1 / ((t : ℂ) - z) - Complex.ofReal (t / (1 + t ^ 2))
      Integrable K μ ∧ F z = a + b * z + ∫ t, K t ∂μ

/-- **Pointwise criterion for real-line representing data.** Real numbers $a,b$ and a positive
Borel measure $\mu$ on $\mathbb R$ represent $F : \mathbb C \to \mathbb C$ exactly when $b\ge 0$,
$t\mapsto 1/(1+t^2)$ is $\mu$-integrable and, at every $z$ with positive imaginary part, $F$ is
complex differentiable, $F(z)$ has positive imaginary part and $F(z)=a+bz+\int K_z\,d\mu$ with
$K_z(t)=1/(t-z)-t/(1+t^2)$ integrable against $\mu$.

Source: introduced here, as the pointwise form of the real-line representation in
[Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger
Operators* (2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, p. 121, Theorem 3.20,
(3.94)–(3.95))][teschl2014mathematical]. -/
theorem hasHerglotzNevanlinnaRepresentation_iff (F : ℂ → ℂ) (a b : ℝ) (μ : Measure ℝ) :
    HasHerglotzNevanlinnaRepresentation F a b μ ↔
      0 ≤ b ∧ Integrable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) μ ∧
      ∀ z : ℂ, 0 < z.im →
        let K : ℝ → ℂ := fun t ↦ 1 / ((t : ℂ) - z) - Complex.ofReal (t / (1 + t ^ 2))
        DifferentiableAt ℂ F z ∧ 0 < (F z).im ∧ Integrable K μ ∧
          F z = a + b * z + ∫ t, K t ∂μ := by
  have hw : Measurable (fun t : ℝ ↦ 1 / (1 + t ^ 2)) := by fun_prop
  rw [HasHerglotzNevanlinnaRepresentation, isHerglotzNevanlinna_iff, lt_top_iff_ne_top,
    lintegral_ofReal_ne_top_iff_integrable hw.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.zero_apply]; positivity)]
  constructor
  · rintro ⟨hF, hb, hμ, hK⟩
    exact ⟨hb, hμ, fun z hz ↦ ⟨(hF z hz).1, (hF z hz).2, hK z hz⟩⟩
  · rintro ⟨hb, hμ, h⟩
    exact ⟨fun z hz ↦ ⟨(h z hz).1, (h z hz).2.1⟩, hb, hμ, fun z hz ↦ (h z hz).2.2⟩

end MathlibExt.Analysis.Complex
