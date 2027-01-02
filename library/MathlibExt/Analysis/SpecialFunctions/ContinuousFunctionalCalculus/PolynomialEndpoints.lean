/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Polynomial approximation with zero endpoint values

Subtracting the affine interpolant of the endpoint errors corrects a polynomial on `[0, 1]`.
The correction has norm at most the larger of the two endpoint errors on that interval.
-/

@[expose] public section

open scoped Polynomial

namespace Polynomial

/-- Subtract the affine interpolant of the values of `p` at zero and one. -/
noncomputable def subEndpointInterpolant (p : ℂ[X]) : ℂ[X] :=
  p - (C (p.eval 0) * (1 - X) + C (p.eval 1) * X)

/-- A complex polynomial corrected by its endpoint interpolant vanishes at zero. -/
@[simp]
theorem eval_subEndpointInterpolant_zero (p : ℂ[X]) : p.subEndpointInterpolant.eval 0 = 0 := by
  simp [subEndpointInterpolant]

/-- A complex polynomial corrected by its endpoint interpolant vanishes at one. -/
@[simp]
theorem eval_subEndpointInterpolant_one (p : ℂ[X]) : p.subEndpointInterpolant.eval 1 = 0 := by
  simp [subEndpointInterpolant]

/-- If the endpoint values and the error at `t ∈ [0, 1]` each have norm at most `ε`, subtracting
the endpoint interpolant leaves error of norm at most `2 * ε`. -/
theorem norm_eval_subEndpointInterpolant_sub_le (p : ℂ[X]) (z : ℂ) {t ε : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (h0 : ‖p.eval 0‖ ≤ ε) (h1 : ‖p.eval 1‖ ≤ ε)
    (hz : ‖p.eval (t : ℂ) - z‖ ≤ ε) :
    ‖p.subEndpointInterpolant.eval (t : ℂ) - z‖ ≤ 2 * ε := by
  let correction := p.eval 0 * (1 - (t : ℂ)) + p.eval 1 * (t : ℂ)
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hleft : ‖(1 : ℂ) - (t : ℂ)‖ = 1 - t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg ht1]
  have hright : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_of_nonneg ht0]
  have hc : ‖correction‖ ≤ ε := calc
    _ ≤ ‖p.eval 0‖ * (1 - t) + ‖p.eval 1‖ * t := by
      simpa only [correction, norm_mul, hleft, hright] using
        norm_add_le (p.eval 0 * (1 - (t : ℂ))) (p.eval 1 * (t : ℂ))
    _ ≤ ε * (1 - t) + ε * t :=
      add_le_add (mul_le_mul_of_nonneg_right h0 ht1) (mul_le_mul_of_nonneg_right h1 ht0)
    _ = ε := by ring
  have hsplit : p.subEndpointInterpolant.eval (t : ℂ) - z =
      (p.eval (t : ℂ) - z) - correction := by
    simp only [subEndpointInterpolant, eval_sub, eval_add, eval_mul, eval_C, eval_one,
      eval_X, correction]
    ring
  rw [hsplit]
  exact (norm_sub_le _ _).trans (by linarith)

/-- A continuous complex-valued function on `[0, 1]` that vanishes at both endpoints can be
uniformly approximated by complex polynomials vanishing at both endpoints. -/
theorem exists_approx_zero_endpoints {f : ℝ → ℂ} (hf : ContinuousOn f (Set.Icc 0 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], p.eval 0 = 0 ∧ p.eval 1 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖p.eval (t : ℂ) - f t‖ < ε := by
  have hδ : 0 < ε / 8 := by linarith
  obtain ⟨pRe, hpRe⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun t => (f t).re)
    (Complex.continuous_re.comp_continuousOn hf) (ε / 8) hδ
  obtain ⟨pIm, hpIm⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun t => (f t).im)
    (Complex.continuous_im.comp_continuousOn hf) (ε / 8) hδ
  let p : ℂ[X] := pRe.map (algebraMap ℝ ℂ) + pIm.map (algebraMap ℝ ℂ) * C Complex.I
  have hmap (q : ℝ[X]) (t : ℝ) :
      (q.map (algebraMap ℝ ℂ)).eval (t : ℂ) = Complex.ofReal (q.eval t) :=
    eval_map_apply (f := algebraMap ℝ ℂ) (p := q) t
  have hp (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖p.eval (t : ℂ) - f t‖ ≤ ε / 4 := by
    have heval : p.eval (t : ℂ) =
        Complex.ofReal (pRe.eval t) + Complex.ofReal (pIm.eval t) * Complex.I := by
      simp only [p, eval_add, eval_mul, eval_C, hmap]
    have hRe : (p.eval (t : ℂ) - f t).re = pRe.eval t - (f t).re := by
      rw [heval]
      simp [Complex.mul_re]
    have hIm : (p.eval (t : ℂ) - f t).im = pIm.eval t - (f t).im := by
      rw [heval]
      simp [Complex.mul_im]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hRe, hIm]
    have hr := hpRe t ht
    have hi := hpIm t ht
    linarith
  have hp0 : ‖p.eval 0‖ ≤ ε / 4 := by
    simpa [h0] using hp 0 ⟨le_rfl, zero_le_one⟩
  have hp1 : ‖p.eval 1‖ ≤ ε / 4 := by
    simpa [h1] using hp 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨p.subEndpointInterpolant, eval_subEndpointInterpolant_zero p,
    eval_subEndpointInterpolant_one p, ?_⟩
  intro t ht
  exact (norm_eval_subEndpointInterpolant_sub_le p (f t) ht hp0 hp1 (hp t ht)).trans_lt
    (by linarith)

end Polynomial
