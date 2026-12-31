/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.TwoDelayNeocortex
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Symmetric equilibria and exponential modes of the two-delay neocortex model

Two identical populations have unit leak, delayed self-inhibition with delay `τ₁` and delayed
mutual excitation with delay `τ₂` (`field` in `Domains.Biology.Neuroscience.TwoDelayNeocortex`).
The firing law `S` is smooth with `S' > 0`, `S(0) = 0` and `S'(0) = 1`, and the strengths `a₁, a₂`
and input scales `b₁, b₂` are positive.

## Main results

* `symmetric_equilibria_and_modes`, in three parts.
  1. The origin is an equilibrium, and every constant equilibrium has equal coordinates.
  2. At an equilibrium `(s, s)` put `k₁ = a₁ b₁ S'(b₁ s)` and `k₂ = a₂ b₂ S'(b₂ s)`. Both are
     positive, and the linearization is the history operator with these gains. Its characteristic
     determinant is the product of `Δ₊` and `Δ₋`, where
     `Δ_±(z) = z + 1 + k₁ e^{-z τ₁} ± k₂ e^{-z τ₂}`. A nonzero amplitude `v` gives a solution
     `e^{z t} v` if and only if `Δ₋(z) = 0` and its coordinates are equal, or `Δ₊(z) = 0` and they
     are opposite. For `z = 0` this happens if and only if `1 + k₁ - k₂ = 0` and the coordinates of
     `v` are equal.
  3. For real `k₁, k₂`, real `ω ≠ 0` and `σ = ±1`, let `Δ_σ` be `Δ₊` for `σ = 1` and `Δ₋` for
     `σ = -1`, and put `D = sin (ω (τ₂ - τ₁))`. The gains for which `Δ_σ(iω) = 0` form one point if
     `D ≠ 0`. If `D = 0`, they form a line when `cos (ω τ₁) ≠ 0` and `ω = -tan (ω τ₁)`, and the set
     is empty otherwise.

Existence, stability and symmetry of periodic solutions near these parameters are not treated.

## Proof

Parts 1 and 2 collect results of `Domains.Biology.Neuroscience.TwoDelayNeocortex`. For part 3, the
real and imaginary parts of the equation are two linear equations for `k₁` and `σ k₂` with
right-hand sides `-1` and `ω` and determinant `sin (ω (τ₂ - τ₁))`. If it vanishes,
`cos (ω (τ₂ - τ₁)) = ±1` relates the sines and cosines at the two delays.

## References

* S. Visser, H. G. E. Meijer, M. J. A. M. van Putten and S. A. van Gils, *Analysis of stability and
  bifurcations of fixed points and periodic solutions of a lumped model of neocortex with two
  delays*, Journal of Mathematical Neuroscience 2 (2012), 8, §2 (not read; unverified).
-/

public section

open MathlibExt.Analysis.ODE.DelayInstability

namespace Domains.Biology.Neuroscience.TwoDelayNeocortex

/-- The factor with the sign `σ` vanishes at `iω` when its real and imaginary parts do. -/
private theorem factor_eq_zero_iff (d : Delays) (k₁ k₂ σ ω : ℝ) :
    diagonal d k₁ (ω * Complex.I) + σ * crossTerm d k₂ (ω * Complex.I) = 0 ↔
      1 + k₁ * Real.cos (ω * d.selfLag) + σ * k₂ * Real.cos (ω * d.crossLag) = 0 ∧
      ω - k₁ * Real.sin (ω * d.selfLag) - σ * k₂ * Real.sin (ω * d.crossLag) = 0 := by
  have he : ∀ τ : ℝ, Complex.exp (-(ω * Complex.I) * τ) =
      (Real.cos (ω * τ) : ℂ) - Real.sin (ω * τ) * Complex.I := by
    intro τ
    rw [show -((ω : ℂ) * Complex.I) * τ = ((-(ω * τ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [diagonal, crossTerm, he, he, Complex.ext_iff]
  refine and_congr ?_ ?_
  · simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.mul_im, Complex.sub_im, Complex.zero_re]
    constructor <;> intro h <;> linear_combination h
  · simp only [Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im, Complex.mul_re, Complex.sub_re, Complex.zero_im]
    constructor <;> intro h <;> linear_combination h

/-- Zeros `iω` of the factor with the sign `σ` when `sin (ω (τ₂ - τ₁)) ≠ 0`. -/
private theorem imaginary_root_iff (d : Delays) (k₁ k₂ : ℝ) {σ ω : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hs : Real.sin (ω * (d.crossLag - d.selfLag)) ≠ 0) :
    diagonal d k₁ (ω * Complex.I) + σ * crossTerm d k₂ (ω * Complex.I) = 0 ↔
      k₁ = -(Real.sin (ω * d.crossLag) + ω * Real.cos (ω * d.crossLag)) /
          Real.sin (ω * (d.crossLag - d.selfLag)) ∧
      k₂ = σ * (Real.sin (ω * d.selfLag) + ω * Real.cos (ω * d.selfLag)) /
          Real.sin (ω * (d.crossLag - d.selfLag)) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [factor_eq_zero_iff, eq_div_iff hs, eq_div_iff hs, mul_sub, Real.sin_sub]
  rw [mul_sub, Real.sin_sub] at hs
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination Real.sin (ω * d.crossLag) * h1 + Real.cos (ω * d.crossLag) * h2
    · linear_combination (-σ * Real.sin (ω * d.selfLag)) * h1 -
        σ * Real.cos (ω * d.selfLag) * h2 -
        k₂ * (Real.sin (ω * d.crossLag) * Real.cos (ω * d.selfLag) -
          Real.cos (ω * d.crossLag) * Real.sin (ω * d.selfLag)) * hσ2
  · rintro ⟨h1, h2⟩
    constructor <;> refine (mul_eq_zero.1 ?_).resolve_right hs
    · linear_combination Real.cos (ω * d.selfLag) * h1 +
        σ * Real.cos (ω * d.crossLag) * h2 + Real.cos (ω * d.crossLag) *
          (Real.sin (ω * d.selfLag) + ω * Real.cos (ω * d.selfLag)) * hσ2
    · linear_combination -Real.sin (ω * d.selfLag) * h1 -
        σ * Real.sin (ω * d.crossLag) * h2 - Real.sin (ω * d.crossLag) *
          (Real.sin (ω * d.selfLag) + ω * Real.cos (ω * d.selfLag)) * hσ2

/-- Zeros `iω` of the factor with the sign `σ` when `sin (ω (τ₂ - τ₁)) = 0`. -/
private theorem imaginary_root_iff_of_sin_eq_zero (d : Delays) (k₁ k₂ σ : ℝ) {ω : ℝ}
    (hω : ω ≠ 0) (hs : Real.sin (ω * (d.crossLag - d.selfLag)) = 0) :
    diagonal d k₁ (ω * Complex.I) + σ * crossTerm d k₂ (ω * Complex.I) = 0 ↔
      ω = -Real.tan (ω * d.selfLag) ∧ ω = -Real.tan (ω * d.crossLag) ∧
      k₁ + σ * Real.cos (ω * (d.crossLag - d.selfLag)) * k₂ = -1 / Real.cos (ω * d.selfLag) := by
  set c := Real.cos (ω * (d.crossLag - d.selfLag)) with hc
  have hc2 : c * c = 1 := by
    have := Real.sin_sq_add_cos_sq (ω * (d.crossLag - d.selfLag))
    rw [hs] at this
    linear_combination this
  have hc0 : c ≠ 0 := fun h => by rw [h] at hc2; norm_num at hc2
  have h2 : ω * d.crossLag = ω * d.selfLag + ω * (d.crossLag - d.selfLag) := by ring
  have hcos : Real.cos (ω * d.crossLag) = Real.cos (ω * d.selfLag) * c := by
    rw [h2, Real.cos_add, hs, ← hc]; ring
  have hsin : Real.sin (ω * d.crossLag) = Real.sin (ω * d.selfLag) * c := by
    rw [h2, Real.sin_add, hs, ← hc]; ring
  have htan : Real.tan (ω * d.crossLag) = Real.tan (ω * d.selfLag) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, hcos, hsin, mul_div_mul_right _ _ hc0]
  rw [factor_eq_zero_iff, htan, hcos, hsin]
  constructor
  · rintro ⟨h3, h4⟩
    have hc1 : Real.cos (ω * d.selfLag) ≠ 0 := fun h => by rw [h] at h3; norm_num at h3
    have h5 : ω = -Real.tan (ω * d.selfLag) := by
      rw [Real.tan_eq_sin_div_cos, ← neg_div, eq_div_iff hc1]
      linear_combination Real.sin (ω * d.selfLag) * h3 + Real.cos (ω * d.selfLag) * h4
    exact ⟨h5, h5, by rw [eq_div_iff hc1]; linear_combination h3⟩
  · rintro ⟨h3, -, h4⟩
    have hc1 : Real.cos (ω * d.selfLag) ≠ 0 := fun h => by
      rw [Real.tan_eq_sin_div_cos, h, div_zero, neg_zero] at h3; exact hω h3
    rw [Real.tan_eq_sin_div_cos, ← neg_div, eq_div_iff hc1] at h3
    rw [eq_div_iff hc1] at h4
    exact ⟨by linear_combination h4, by linear_combination ω * h4 - (k₁ + σ * c * k₂) * h3⟩

/-- **Symmetric equilibria and characteristic factorization of the two-delay neocortex model.** Let
`τ₁, τ₂ > 0` be the delays (`d.selfLag`, `d.crossLag`), let `S : ℝ → ℝ` be smooth with `S' > 0`,
`S(0) = 0` and `S'(0) = 1`, and let `a₁, a₂, b₁, b₂ > 0`. The model is
`x₁'(t) = -x₁(t) - a₁ S(b₁ x₁(t - τ₁)) + a₂ S(b₂ x₂(t - τ₂))` and the same equation with `x₁` and
`x₂` exchanged. For real `k₁, k₂` put `Δ_±(z) = z + 1 + k₁ e^{-z τ₁} ± k₂ e^{-z τ₂}`.

1. The origin is an equilibrium, and every equilibrium `(p, q)` has `p = q`.
2. Let `(s, s)` be an equilibrium, `k₁ = a₁ b₁ S'(b₁ s)` and `k₂ = a₂ b₂ S'(b₂ s)`. Then
   `k₁, k₂ > 0`, and the derivative of the right-hand side at the constant history `(s, s)` is
   `u ↦ -u(0) - k₁ u(-τ₁) + k₂ P u(-τ₂)`, where `P` exchanges the coordinates. The characteristic
   determinant of this linear equation is `Δ₊(z) Δ₋(z)` for every complex `z`. For complex `z` and
   `v ≠ 0` in `ℂ²`, the function `e^{z t} v` solves the linear equation if and only if `Δ₋(z) = 0`
   and `v₁ = v₂`, or `Δ₊(z) = 0` and `v₁ = -v₂`. The constant function `v ≠ 0` solves it if and only
   if `1 + k₁ - k₂ = 0` and `v₁ = v₂`.
3. Let `k₁, k₂` be real, `ω ≠ 0` real and `σ = ±1`, and let `Δ_σ` be `Δ₊` for `σ = 1` and `Δ₋` for
   `σ = -1`. Put `D = sin (ω (τ₂ - τ₁))`. If `D ≠ 0`, then `Δ_σ(iω) = 0` if and only if
   `k₁ = -(sin (ω τ₂) + ω cos (ω τ₂)) / D` and `k₂ = σ (sin (ω τ₁) + ω cos (ω τ₁)) / D`. If `D = 0`,
   then `Δ_σ(iω) = 0` if and only if `ω = -tan (ω τ₁) = -tan (ω τ₂)` and
   `k₁ + σ cos (ω (τ₂ - τ₁)) k₂ = -1 / cos (ω τ₁)`, where `cos (ω (τ₂ - τ₁)) = ±1`.

A solution of the linear equation satisfies it at every `t ≥ 0`. The tangent of an odd multiple of
`π/2` is `0` in Lean, so the condition for `D = 0` includes `cos (ω τ₁) ≠ 0`. The proof does not
use `S'(0) = 1` (`_hS1`).

Source: S. Visser, H. G. E. Meijer, M. J. A. M. van Putten and S. A. van Gils, *Analysis of
stability and bifurcations of fixed points and periodic solutions of a lumped model of neocortex
with two delays*, Journal of Mathematical Neuroscience 2 (2012), 8, §2 (not read; unverified). -/
theorem symmetric_equilibria_and_modes (d : Delays) {S : ℝ → ℝ} (hS : ContDiff ℝ (⊤ : ℕ∞) S)
    (hS' : ∀ x, 0 < deriv S x) (hS0 : S 0 = 0) (_hS1 : deriv S 0 = 1) {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    (field d S a₁ a₂ b₁ b₂ (.const _ (0, 0)) = 0 ∧
      ∀ p q, field d S a₁ a₂ b₁ b₂ (.const _ (p, q)) = 0 → p = q) ∧
    (∀ s, field d S a₁ a₂ b₁ b₂ (.const _ (s, s)) = 0 → ∀ k₁ k₂ : ℝ,
      k₁ = a₁ * b₁ * deriv S (b₁ * s) → k₂ = a₂ * b₂ * deriv S (b₂ * s) →
      0 < k₁ ∧ 0 < k₂ ∧
      HasFDerivAt (field d S a₁ a₂ b₁ b₂) (historyOperator d k₁ k₂) (.const _ (s, s)) ∧
      (∀ z : ℂ, (characteristic d k₁ k₂ z).det =
        (diagonal d k₁ z + crossTerm d k₂ z) * (diagonal d k₁ z - crossTerm d k₂ z)) ∧
      (∀ (z : ℂ) (v : ℂ × ℂ), v ≠ 0 →
        (IsSolution (max d.selfLag d.crossLag) (historyOperator d (k₁ : ℂ) (k₂ : ℂ))
            (expSolution z v) ↔
          (diagonal d k₁ z - crossTerm d k₂ z = 0 ∧ v.1 = v.2) ∨
          (diagonal d k₁ z + crossTerm d k₂ z = 0 ∧ v.1 = -v.2))) ∧
      ∀ v : ℂ × ℂ, v ≠ 0 →
        (IsSolution (max d.selfLag d.crossLag) (historyOperator d (k₁ : ℂ) (k₂ : ℂ))
            (expSolution 0 v) ↔ 1 + k₁ - k₂ = 0 ∧ v.1 = v.2)) ∧
    ∀ k₁ k₂ ω σ : ℝ, ω ≠ 0 → (σ = 1 ∨ σ = -1) →
      (Real.sin (ω * (d.crossLag - d.selfLag)) ≠ 0 →
        (diagonal d k₁ (ω * Complex.I) + σ * crossTerm d k₂ (ω * Complex.I) = 0 ↔
          k₁ = -(Real.sin (ω * d.crossLag) + ω * Real.cos (ω * d.crossLag)) /
              Real.sin (ω * (d.crossLag - d.selfLag)) ∧
          k₂ = σ * (Real.sin (ω * d.selfLag) + ω * Real.cos (ω * d.selfLag)) /
              Real.sin (ω * (d.crossLag - d.selfLag)))) ∧
      (Real.sin (ω * (d.crossLag - d.selfLag)) = 0 →
        (diagonal d k₁ (ω * Complex.I) + σ * crossTerm d k₂ (ω * Complex.I) = 0 ↔
          ω = -Real.tan (ω * d.selfLag) ∧ ω = -Real.tan (ω * d.crossLag) ∧
          k₁ + σ * Real.cos (ω * (d.crossLag - d.selfLag)) * k₂ =
            -1 / Real.cos (ω * d.selfLag))) := by
  have hmono : StrictMono S := strictMono_of_deriv_pos hS'
  have hdiff : Differentiable ℝ S := hS.differentiable (by simp)
  refine ⟨⟨origin_equilibrium d hS0 a₁ a₂ b₁ b₂, fun p q h =>
    ((equilibrium_iff d hmono ha₁ ha₂ hb₁ hb₂ p q).1 h).1⟩, ?_, ?_⟩
  · rintro s - k₁ k₂ rfl rfl
    have h1 : 0 < a₁ * b₁ * deriv S (b₁ * s) := mul_pos (mul_pos ha₁ hb₁) (hS' _)
    have h2 : 0 < a₂ * b₂ * deriv S (b₂ * s) := mul_pos (mul_pos ha₂ hb₂) (hS' _)
    refine ⟨h1, h2, hasFDerivAt_field d a₁ a₂ b₁ b₂ s _ _ (hdiff _).hasDerivAt
      (hdiff _).hasDerivAt, det_characteristic d _ _, mode_iff_factors d _ h2.ne',
      fun v hv => (zero_mode_iff d h1.le h2 v hv).trans (and_congr_left fun _ => ?_)⟩
    constructor <;> intro h <;> linarith
  · exact fun k₁ k₂ ω σ hω hσ => ⟨imaginary_root_iff d k₁ k₂ hσ,
      imaginary_root_iff_of_sin_eq_zero d k₁ k₂ σ hω⟩

end Domains.Biology.Neuroscience.TwoDelayNeocortex
