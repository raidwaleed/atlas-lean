/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TwoDimensionalPatlakKellerSegel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absolute entropy from signed entropy and the second moment

## Main results

* `integral_mul_abs_log_le`: for `u ≥ 0` on the plane with `u`, `|x|² u` and `u log u` integrable,
  `u |log u|` is integrable and
  `∫ u |log u| ≤ ∫ u log u + ∫ |x|² u + 2 (∫ u) log (2 π) + 2 / e`.

## Implementation notes

The bound is integrated from a pointwise one. With the Gaussian `g(x) = exp (-|x|² / 2) / (2 π)`,
which has integral `1`, `u |log u| ≤ u log u + |x|² u + 2 log (2 π) u + (2 / e) g`. For `u ≥ 1` this
holds since the last three terms are nonnegative. For `0 < u < 1` it is `-s log s ≤ 1 / e` for
`s = u / g`, multiplied by `2 g`.
-/

@[expose] public section

namespace WantedExt.Biology.KellerSegelAbsoluteEntropyWanted

open MeasureTheory
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted

/-- For `v ≥ 0` and any `t`, with `g = exp (-t / 2) / (2 π)`:
`v |log v| ≤ v log v + t v + 2 log (2 π) v + (2 / e) g` when `t ≥ 0`. -/
private lemma mul_abs_log_le {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    v * |Real.log v| ≤ v * Real.log v + t * v + 2 * Real.log (2 * Real.pi) * v +
      2 / Real.exp 1 * (Real.exp (-(1 / 2) * t) / (2 * Real.pi)) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hlog : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  set g := Real.exp (-(1 / 2) * t) / (2 * Real.pi) with hg
  have hg0 : 0 < g := by positivity
  rcases hv.eq_or_lt with rfl | hv0
  · simp only [zero_mul, mul_zero, zero_add]
    positivity
  rcases le_total 0 (Real.log v) with h | h
  · rw [abs_of_nonneg h]
    have h1 : 0 ≤ t * v := mul_nonneg ht hv
    have h2 : 0 ≤ 2 * Real.log (2 * Real.pi) * v := by positivity
    have h3 : 0 ≤ 2 / Real.exp 1 * g := by positivity
    linarith
  · rw [abs_of_nonpos h]
    -- `-s log s ≤ 1 / e` for `s = v / g`
    have hs : 0 < v / g := div_pos hv0 hg0
    have h1 : -(v / g * Real.log (v / g)) ≤ 1 / Real.exp 1 := by
      have h2 := Real.add_one_le_exp (-Real.log (v / g) - 1)
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hs, Real.exp_neg] at h2
      have h3 : -Real.log (v / g) ≤ (v / g)⁻¹ * (Real.exp 1)⁻¹ := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 hs.le
      rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at h4
      rw [one_div]
      linarith
    have h5 : Real.log (v / g) = Real.log v + t / 2 + Real.log (2 * Real.pi) := by
      rw [Real.log_div hv0.ne' hg0.ne', hg, Real.log_div (Real.exp_pos _).ne' hπ.ne',
        Real.log_exp]
      ring
    have h6 := mul_le_mul_of_nonneg_left h1 hg0.le
    have h7 : g * -(v / g * Real.log (v / g)) = -(v * Real.log (v / g)) := by
      field_simp
    rw [h7, h5] at h6
    have h8 : g * (1 / Real.exp 1) = 1 / Real.exp 1 * g := mul_comm _ _
    rw [h8] at h6
    have h9 : 2 / Real.exp 1 * g = 2 * (1 / Real.exp 1 * g) := by ring
    rw [h9]
    linarith

/-- The Gaussian `exp (-|x|² / 2) / (2 π)` on the plane is integrable and has integral `1`. -/
private lemma gaussian_plane :
    Integrable (fun x : Plane => Real.exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * Real.pi)) ∧
      ∫ x : Plane, Real.exp (-(1 / 2) * ‖x‖ ^ 2) / (2 * Real.pi) = 1 := by
  have h1 : ∫ x : Plane, Real.exp (-(1 / 2) * ‖x‖ ^ 2) = 2 * Real.pi := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, div_self (two_ne_zero' ℝ),
      Real.rpow_one]
    ring
  have h2 : Integrable (fun x : Plane => Real.exp (-(1 / 2) * ‖x‖ ^ 2)) := by
    by_contra h
    rw [integral_undef h] at h1
    linarith [Real.pi_pos]
  refine ⟨h2.div_const _, ?_⟩
  rw [integral_div, h1, div_self (by positivity)]

/-- **Absolute entropy from signed entropy and the second moment.** Let $u \geq 0$ be a density
on the plane $\mathbb{R}^2$ with finite mass $M = \int_{\mathbb{R}^2} u \, dx$, finite second
moment $I = \int_{\mathbb{R}^2} |x|^2 u \, dx$, where $|x|$ is the Euclidean norm, and finite
signed entropy $\int_{\mathbb{R}^2} u \log u \, dx$, with the natural logarithm and
$u \log u = u \lvert \log u \rvert = 0$ where $u = 0$. The repository page states that
$\int_{\mathbb{R}^2} u \lvert \log u \rvert \, dx \leq \int_{\mathbb{R}^2} u \log u \, dx + I +
2 M \log(2 \pi) + 2 / e$. Reading the finite mass, second moment and signed entropy as
integrability of $u$, $|x|^2 u$ and $u \log u$, and stating the integrability of
$u \lvert \log u \rvert$, which follows from that of $u \log u$ since
$\lvert u \log u \rvert = u \lvert \log u \rvert$ for $u \geq 0$, are introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/pattern-formation/`
`chemotaxis-alignment-and-wavetrains/keller-segel-critical-mass-and-blow-up/`
`absolute-entropy-from-second-moment.md`, which credits [A. Blanchet, J. Dolbeault and
B. Perthame, *Two-dimensional Keller–Segel model: Optimal critical mass and qualitative properties
of the solutions* (Lemma 2.6, p. 9)][blanchet2006kellersegel] (not read; unverified). -/
theorem integral_mul_abs_log_le (u : Plane → ℝ) (hu : ∀ x, 0 ≤ u x)
    (hmass : Integrable u) (hmoment : Integrable fun x => ‖x‖ ^ 2 * u x)
    (hentropy : Integrable fun x => u x * Real.log (u x)) :
    Integrable (fun x => u x * |Real.log (u x)|) ∧
      ∫ x, u x * |Real.log (u x)| ≤
        (∫ x, u x * Real.log (u x)) + (∫ x, ‖x‖ ^ 2 * u x) +
          2 * mass u * Real.log (2 * Real.pi) + 2 / Real.exp 1 := by
  have hi : Integrable (fun x => u x * |Real.log (u x)|) := by
    refine hentropy.norm.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu x)]
  refine ⟨hi, ?_⟩
  obtain ⟨hg, hg1⟩ := gaussian_plane
  have i1 := hentropy.add hmoment
  have i2 := i1.add (hmass.const_mul (2 * Real.log (2 * Real.pi)))
  have i3 := i2.add (hg.const_mul (2 / Real.exp 1))
  refine (integral_mono hi i3 fun x => mul_abs_log_le (hu x) (sq_nonneg ‖x‖)).trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add (by exact i2) (by exact hg.const_mul _), integral_add (by exact i1)
    (by exact hmass.const_mul _), integral_add hentropy hmoment, integral_const_mul,
    integral_const_mul, hg1, mass]
  ring

end WantedExt.Biology.KellerSegelAbsoluteEntropyWanted
