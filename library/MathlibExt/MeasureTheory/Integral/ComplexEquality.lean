/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Equality in the triangle inequality for a complex integral -/

open MeasureTheory
open scoped ComplexConjugate

namespace MathlibExt

/-- **Equality in the integral triangle inequality.** For any measure `μ` and integrable
complex function `h`, the norm of its integral is at most the integral of its norm.
Equality holds exactly when a single unit complex number `z` satisfies `h = z * ‖h‖`
almost everywhere. If the integral of the norm is positive, the only possible phase is
`z = A / ‖A‖`, where `A` is the integral of `h`. -/
public theorem norm_integral_eq_iff_common_phase {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : Ω → ℂ) (hh : Integrable h μ) :
    let A := ∫ x, h x ∂μ
    let B := ∫ x, ‖h x‖ ∂μ
    let phase := fun z : ℂ => ‖z‖ = 1 ∧ ∀ᵐ x ∂μ, h x = z * (‖h x‖ : ℂ)
    ‖A‖ ≤ B ∧ (‖A‖ = B ↔ ∃ z, phase z) ∧
      (0 < B → ∀ z, phase z → z = A / (‖A‖ : ℂ)) := by
  intro A B phase
  have hB : 0 ≤ B := integral_nonneg fun x => norm_nonneg (h x)
  have hmul (z : ℂ) (hz : phase z) : A = z * (B : ℂ) := by
    calc
      A = ∫ x, z * (‖h x‖ : ℂ) ∂μ := integral_congr_ae hz.2
      _ = z * (B : ℂ) := by rw [integral_const_mul, integral_complex_ofReal]
  have heq (z : ℂ) (hz : phase z) : ‖A‖ = B := by
    rw [hmul z hz, norm_mul, hz.1, one_mul, Complex.norm_of_nonneg hB]
  refine ⟨norm_integral_le_integral_norm h, ⟨?_, fun ⟨z, hz⟩ => heq z hz⟩, ?_⟩
  · intro hAB
    rcases hB.eq_or_lt with hzero | hpos
    · refine ⟨1, norm_one, ?_⟩
      have hn := (integral_eq_zero_iff_of_nonneg (fun x => norm_nonneg (h x)) hh.norm).mp hzero.symm
      filter_upwards [hn] with x hx
      simp [norm_eq_zero.mp (show ‖h x‖ = 0 from hx)]
    have hA : ‖A‖ ≠ 0 := (hpos.trans_eq hAB.symm).ne'
    let z := A / (‖A‖ : ℂ)
    have hz : ‖z‖ = 1 := by simp [z, hA]
    refine ⟨z, hz, ?_⟩
    have hzA : conj z * A = (‖A‖ : ℂ) := by
      unfold z
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hA)]
    let g (x : Ω) := conj z * h x
    have hg : Integrable g μ := hh.const_mul _
    have hg_norm (x : Ω) : ‖g x‖ = ‖h x‖ := by simp [g, hz]
    -- The nonnegative difference between the norm and the rotated real part integrates to zero.
    have hre : (fun x => (g x).re) =ᵐ[μ] fun x => ‖h x‖ := by
      apply (integral_eq_iff_of_ae_le hg.re hh.norm (ae_of_all μ fun x =>
        (Complex.re_le_norm (g x)).trans_eq (hg_norm x))).mp
      calc
        _ = (∫ x, g x ∂μ).re := integral_re hg
        _ = B := by rw [show (∫ x, g x ∂μ) = conj z * A from integral_const_mul _ h,
          hzA, Complex.ofReal_re, hAB]
    filter_upwards [hre] with x hx
    have hreal : g x = (‖h x‖ : ℂ) := by
      refine Complex.ext hx ?_
      rw [Complex.ofReal_im, ← Complex.abs_re_eq_norm, hx, hg_norm, abs_norm]
    rw [← hreal, show g x = conj z * h x from rfl, ← mul_assoc, Complex.mul_conj', hz]
    simp
  · intro hpos z hz
    rw [heq z hz]
    exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hpos.ne')).mpr (hmul z hz).symm

end MathlibExt
