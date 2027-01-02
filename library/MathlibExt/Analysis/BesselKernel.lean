/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Definitions/Def_LanglandsTunnell_ArchBessel.lean`,
`Theorems/Thm_LanglandsTunnell_ArchBessel_exists_besselKernel_ne_zero.lean`,
`Theorems/Thm_LanglandsTunnell_ArchBessel_hasDerivAt_besselKernel_
and_hasDerivAt_deriv_besselKernel.lean`,
`Theorems/Thm_LanglandsTunnell_ArchBessel_hasDerivAt_besselKernel.lean`,
`Theorems/Thm_LanglandsTunnell_ArchBessel_integrableOn_exp_neg_mul_add_inv_mul_cpow.lean`,
`Theorems/Thm_LanglandsTunnell_ArchBessel_mellin_besselKernel_eq_mul_Gamma_mul_Gamma.lean`,
`Theorems/Thm_LanglandsTunnell_ArchBessel_mul_besselKernel_eq_mul_sub.lean`
and their `P2M/Sol` proofs
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the definition, the statements and parts of the proof outline are
reused here with that machinery removed and the names restated in Mathlib
style. The Lean proofs are rewritten.
-/

module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

@[expose] public section

open MeasureTheory Set Filter

namespace ArchBessel

/-- The archimedean Bessel kernel, defined by an integral over the
positive real axis. -/
noncomputable def besselKernel (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))

theorem besselKernel_def (ν : ℂ) (x : ℝ) :
    besselKernel ν x = ∫ t in Ioi (0 : ℝ),
      (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1)) :=
  rfl

/-- The kernel is the Mellin transform of `t ↦ exp (-(x * (t + t⁻¹) / 2))` at `ν`. -/
private theorem besselKernel_eq_mellin (ν : ℂ) (x : ℝ) :
    besselKernel ν x = mellin (fun t : ℝ => (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ)) ν := by
  simp only [besselKernel, mellin, smul_eq_mul, mul_comm]

/-- The integral of `u ^ (ν - 1) * exp (-(u + y / u))` over `u > 0`. For `x > 0` the kernel is a
rescaling of this function, see `besselKernel_eq_Φ`. -/
private noncomputable def Φ (ν : ℂ) (y : ℝ) : ℂ :=
  mellin (fun u : ℝ => (Real.exp (-(u + y / u)) : ℂ)) ν

/-- The integral defining `Φ ν y` converges for `y > 0`. -/
private theorem mellinConvergent_Φ (ν : ℂ) {y : ℝ} (hy : 0 < y) :
    MellinConvergent (fun u : ℝ => (Real.exp (-(u + y / u)) : ℂ)) ν := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-ν.re)
  refine ((Real.GammaIntegral_convergent (by linarith : 0 < m + ν.re)).const_mul
    (m.factorial / y ^ m)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have h := inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (y / u) (by positivity) m)
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp, neg_add, Real.exp_add, Real.exp_neg (y / u), add_sub_assoc, Real.rpow_add hu,
    Real.rpow_natCast, Complex.sub_re, Complex.one_re]
  grw [h, div_pow]
  field_simp
  rfl

/-- For `x > 0`, the exponential in the Bessel integrand is the one in `Φ ν ((x / 2) ^ 2)` at
`u = x / 2 * t`. -/
private theorem exp_rescale {x : ℝ} (hx : 0 < x) :
    (fun t : ℝ => (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ)) =
      fun t : ℝ => (Real.exp (-(x / 2 * t + (x / 2) ^ 2 / (x / 2 * t))) : ℂ) := by
  funext t
  rw [sq, mul_div_mul_left _ _ (half_pos hx).ne']
  ring_nf

/-- For `x > 0`, the substitution `u = x / 2 * t` expresses the kernel through `Φ`. -/
private theorem besselKernel_eq_Φ (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselKernel ν x = ((x / 2 : ℝ) : ℂ) ^ (-ν) * Φ ν ((x / 2) ^ 2) := by
  rw [besselKernel_eq_mellin, exp_rescale hx]
  exact mellin_comp_mul_left (fun u : ℝ => (Real.exp (-(u + (x / 2) ^ 2 / u)) : ℂ)) ν (half_pos hx)

/-- The Bessel integrand is integrable on the positive axis. -/
theorem integrableOn_exp_neg_mul_add_inv_mul_cpow (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ => (Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))) (Set.Ioi 0) := by
  have h := (MellinConvergent.comp_mul_left (half_pos hx)).2
    (mellinConvergent_Φ ν (pow_pos (half_pos hx) 2))
  rw [← exp_rescale hx] at h
  simpa only [MellinConvergent, smul_eq_mul, mul_comm] using h

/-- Off the positive axis the defining integrand is not integrable (its norm dominates
`t ^ (ν.re - 1)`), so the kernel takes the junk value `0`. -/
private theorem besselKernel_eq_zero_of_nonpos (ν : ℂ) {x : ℝ} (hx : x ≤ 0) :
    besselKernel ν x = 0 := by
  refine integral_undef fun h => not_integrableOn_Ioi_cpow (ν - 1)
    (h.mono (Measurable.aestronglyMeasurable (by fun_prop)) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
  have : 0 < t + t⁻¹ := by positivity
  nlinarith

/-- The kernel is even in `ν`, by the substitution `t ↦ t⁻¹`. -/
private theorem besselKernel_neg (ν : ℂ) (x : ℝ) : besselKernel (-ν) x = besselKernel ν x := by
  rw [besselKernel_eq_mellin, ← mellin_comp_inv, besselKernel_eq_mellin]
  simp only [inv_inv, add_comm]

/-- For `y > 0`, the derivative of `Φ ν` at `y` is `-Φ (ν - 1) y`, by differentiation under the
integral sign. -/
private theorem hasDerivAt_Φ (ν : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (Φ ν) (-Φ (ν - 1) y) y := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun y u : ℝ => (u : ℂ) ^ (ν - 1) • (Real.exp (-(u + y / u)) : ℂ))
    (F' := fun y u : ℝ => -((u : ℂ) ^ (ν - 1 - 1) • (Real.exp (-(u + y / u)) : ℂ)))
    (Ioi_mem_nhds (half_lt_self hy)) (.of_forall fun _ => by fun_prop) (mellinConvergent_Φ ν hy)
    (by fun_prop) ?_ (mellinConvergent_Φ (ν - 1) (half_pos hy)).norm ?_).2
  · rwa [integral_neg] at h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z (hz : y / 2 < z)
    simp only [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u) z _
    refine ((((hasDerivAt_id' z).div_const u).const_add u).fun_neg.exp.ofReal_comp.const_mul
      ((u : ℂ) ^ (ν - 1))).congr_deriv ?_
    rw [Complex.cpow_sub (ν - 1) 1 (Complex.ofReal_ne_zero.2 hu.ne'), Complex.cpow_one, smul_eq_mul]
    push_cast
    ring

/-- The derivative of the kernel at every `x ≠ 0`, in terms of the index `ν - 1`. For `x > 0` it
comes from `hasDerivAt_Φ`; near every `x < 0` the kernel is `0`. -/
private theorem hasDerivAt_besselKernel_sub_one (ν : ℂ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselKernel ν) (-(ν / x * besselKernel ν x + besselKernel (ν - 1) x)) x := by
  rcases hx.lt_or_gt with hx | hx
  · simpa [besselKernel_eq_zero_of_nonpos _ hx.le] using
      (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq ((eventually_lt_nhds hx).mono fun _ hy =>
        besselKernel_eq_zero_of_nonpos ν hy.le)
  · have hx' := half_pos hx
    have h0 : ((x / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx'.ne'
    have hd := (hasDerivAt_id' x).div_const 2
    have h1 := (HasDerivAt.cpow_const (c := -ν) (hasDerivAt_id' ((x / 2 : ℝ) : ℂ))
      (Complex.ofReal_mem_slitPlane.2 hx')).comp_ofReal.scomp x hd
    have h2 := (hasDerivAt_Φ ν (pow_pos hx' 2)).scomp x (hd.fun_pow 2)
    refine ((h1.mul h2).congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun _ hy =>
      besselKernel_eq_Φ ν hy)).congr_deriv ?_
    rw [besselKernel_eq_Φ ν hx, besselKernel_eq_Φ (ν - 1) hx, show -(ν - 1) = -ν + 1 by ring,
      Complex.cpow_add _ _ h0, Complex.cpow_sub _ _ h0, Complex.cpow_one]
    simp only [Function.comp_apply, Complex.real_smul]
    push_cast at h0 ⊢
    field_simp
    ring

/-- The derivative of the kernel at every `x ≠ 0`, in terms of the index `ν + 1`. This is the
previous formula for `-ν`, since the kernel is even in `ν`. -/
private theorem hasDerivAt_besselKernel_add_one (ν : ℂ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselKernel ν) (-besselKernel (ν + 1) x + ν / x * besselKernel ν x) x := by
  have h := hasDerivAt_besselKernel_sub_one (-ν) hx
  rw [← neg_add', besselKernel_neg, besselKernel_neg, funext (besselKernel_neg ν)] at h
  exact h.congr_deriv (by ring)

/-- First derivative of the Bessel kernel, at every `x ≠ 0`. The classical formula for `x > 0` is
the special case; for `x < 0` the defining integral diverges, the kernel takes the junk value `0`
near `x`, and both sides vanish. -/
theorem hasDerivAt_besselKernel (ν : ℂ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => besselKernel ν x)
      (-(besselKernel (ν - 1) x + besselKernel (ν + 1) x) / 2) x := by
  have h := hasDerivAt_besselKernel_sub_one ν hx
  refine h.congr_deriv ?_
  linear_combination h.unique (hasDerivAt_besselKernel_add_one ν hx) / 2

/-- Index recurrence for the Bessel kernel, for every real `x`. The classical recurrence for
`x > 0` is the special case; for `x ≤ 0` the defining integral diverges, the kernel takes the junk
value `0`, and both sides vanish. -/
theorem mul_besselKernel_eq_mul_sub (ν : ℂ) (x : ℝ) :
    ν * besselKernel ν x = (x : ℂ) / 2 * (besselKernel (ν + 1) x - besselKernel (ν - 1) x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [besselKernel_eq_zero_of_nonpos _ le_rfl]
  · have h := (hasDerivAt_besselKernel_sub_one ν hx).unique (hasDerivAt_besselKernel_add_one ν hx)
    have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    field_simp at h ⊢
    linear_combination -h

/-- For `0 < z.re` and `0 < w.re`, the Mellin transform of `Φ (w - z)` at `z` converges and equals
`Γ(z) * Γ(w)`, by Fubini's theorem. -/
private theorem hasMellin_Φ {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    HasMellin (Φ (w - z)) z (Complex.Gamma z * Complex.Gamma w) := by
  let G (p : ℝ × ℝ) : ℂ := (p.2 : ℂ) ^ (w - z - 1) * (Real.exp (-p.2) : ℂ) *
    ((p.1 : ℂ) ^ (z - 1) * (Real.exp (-(p.2⁻¹ * p.1)) : ℂ))
  have hΦ (y : ℝ) : (y : ℂ) ^ (z - 1) • Φ (w - z) y = ∫ u in Ioi (0 : ℝ), G (y, u) := by
    rw [Φ, mellin, ← integral_smul]
    congr with u
    simp only [G, smul_eq_mul, neg_add, Real.exp_add, div_eq_inv_mul, Complex.ofReal_mul]
    ring
  have hI {u : ℝ} (hu : 0 < u) : ∫ y in Ioi (0 : ℝ), G (y, u) =
      Complex.Gamma z * ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (w - 1)) := by
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hz (inv_pos.2 hu)
    simp only [G, integral_const_mul]
    push_cast at h ⊢
    rw [h, one_div, inv_inv, show w - 1 = w - z - 1 + z by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 hu.ne')]
    ring
  have hG : Integrable G ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' (by fun_prop)]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact .of_integral_ne_zero (by simp [hI hu, Complex.Gamma_ne_zero_of_re_pos hz, hu.ne'])
    · refine IntegrableOn.congr_fun ((Real.GammaIntegral_convergent hw).const_mul
        (Real.Gamma z.re)) (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
      have hn {y : ℝ} (hy : y ∈ Ioi (0 : ℝ)) : ‖G (y, u)‖ =
          u ^ (w.re - z.re - 1) * Real.exp (-u) * (y ^ (z.re - 1) * Real.exp (-(u⁻¹ * y))) := by
        simp only [G, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy,
          Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real, Real.norm_eq_abs,
          Real.abs_exp, Complex.sub_re, Complex.one_re]
      rw [setIntegral_congr_fun measurableSet_Ioi fun y hy => hn hy, integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi hz (inv_pos.2 hu), one_div, inv_inv,
        show w.re - 1 = w.re - z.re - 1 + z.re by ring, Real.rpow_add hu]
      ring
  refine ⟨hG.integral_prod_left.congr (.of_forall fun y => (hΦ y).symm), ?_⟩
  rw [mellin, funext hΦ, integral_integral_swap (f := fun y u => G (y, u)) hG,
    setIntegral_congr_fun measurableSet_Ioi fun u hu => hI hu, integral_const_mul,
    Complex.Gamma_eq_integral hw, Complex.GammaIntegral]

/-- Mellin transform of the Bessel kernel in terms of Gamma factors. -/
theorem mellin_besselKernel_eq_mul_Gamma_mul_Gamma (ν s : ℂ) (hs : |ν.re| < s.re) :
    MellinConvergent (fun x : ℝ => besselKernel ν x) s ∧
      mellin (fun x : ℝ => besselKernel ν x) s =
        (2 : ℂ) ^ (s - 1) * Complex.Gamma ((s + ν) / 2) * Complex.Gamma ((s - ν) / 2) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have hΦ := hasMellin_Φ (z := (s + -ν) / (2 : ℝ)) (w := (s + ν) / 2) (by simp; linarith)
    (by simp; linarith)
  rw [show (s + ν) / 2 - (s + -ν) / (2 : ℝ) = ν by push_cast; ring] at hΦ
  have hK : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • besselKernel ν (2 * t))
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • (t : ℂ) ^ (-ν) • Φ ν (t ^ (2 : ℝ))) (Ioi 0) := by
    intro t ht
    dsimp only
    rw [besselKernel_eq_Φ ν (mul_pos two_pos ht), mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_two,
      smul_eq_mul (_ ^ (-ν))]
  constructor
  · refine (MellinConvergent.comp_mul_left two_pos).1 ((integrableOn_congr_fun hK
      measurableSet_Ioi).2 (MellinConvergent.cpow_smul.2 ?_))
    exact (MellinConvergent.comp_rpow two_ne_zero).2 hΦ.1
  · have h := mellin_comp_mul_left (besselKernel ν) s two_pos
    rw [mellin, setIntegral_congr_fun measurableSet_Ioi hK, ← mellin, mellin_cpow_smul,
      mellin_comp_rpow, hΦ.2, ← sub_eq_add_neg, Complex.ofReal_ofNat, Complex.cpow_neg,
      smul_eq_mul, eq_inv_mul_iff_mul_eq₀ (by simp)] at h
    rw [← h, Complex.cpow_sub _ _ two_ne_zero, Complex.cpow_one, abs_two, Complex.real_smul]
    push_cast
    ring

/-- The Bessel kernel is not identically zero on the positive axis. -/
theorem exists_besselKernel_ne_zero (ν : ℂ) :
    ∃ x : ℝ, 0 < x ∧ besselKernel ν x ≠ 0 := by
  by_contra! h
  have hs := lt_add_one |ν.re|
  have hm := (mellin_besselKernel_eq_mul_Gamma_mul_Gamma ν ((|ν.re| + 1 : ℝ) : ℂ) hs).2
  rw [mellin, setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [h x hx, smul_zero]] at hm
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  exact mul_ne_zero (mul_ne_zero (by simp) (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)) hm.symm

/-- Derivatives of the Bessel kernel and of its derivative, at every `x ≠ 0`. The classical
identities for `x > 0` are the special case; for `x < 0` the defining integral diverges, the kernel
takes the junk value `0` near `x`, and both identities hold trivially. -/
theorem hasDerivAt_besselKernel_and_hasDerivAt_deriv_besselKernel
    (ν : ℂ) (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun x : ℝ => besselKernel ν x) (-besselKernel (ν + 1) x + ν / (x : ℂ) *
      besselKernel ν x) x ∧
      HasDerivAt (deriv fun x : ℝ => besselKernel ν x)
        ((1 + ν ^ 2 / (x : ℂ) ^ 2) * besselKernel ν x - (deriv (fun x : ℝ => besselKernel ν x) x) /
          (x : ℂ)) x := by
  have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  have h := hasDerivAt_besselKernel_add_one ν hx
  have h' := (hasDerivAt_besselKernel_sub_one (ν + 1) hx).neg.add
    (((hasDerivAt_inv h0).const_mul ν).comp_ofReal.mul h)
  refine ⟨h, (h'.congr_of_eventuallyEq ((eventually_ne_nhds hx).mono fun y hy =>
    (hasDerivAt_besselKernel_add_one ν hy).deriv)).congr_deriv ?_⟩
  rw [h.deriv, add_sub_cancel_right]
  field_simp
  ring

end ArchBessel
