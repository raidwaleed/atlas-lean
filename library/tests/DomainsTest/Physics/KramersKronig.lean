/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.KramersKronig
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Checks of the Kramers–Kronig relations on the Debye relaxation response `1/(1-iω)`. -/

open MeasureTheory Filter Topology WantedExt.Physics

/-- The Debye relaxation response, with unit relaxation time and unit static value. -/
private noncomputable def debye (ω : ℂ) : ℂ := (1 - Complex.I * ω)⁻¹

private lemma norm_ge {ω : ℂ} (h : 0 ≤ ω.im) : (1 + ‖ω‖) / 2 ≤ ‖1 - Complex.I * ω‖ := by
  have h1 : 1 ≤ ‖1 - Complex.I * ω‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simpa using h
  have h2 : ‖ω‖ ≤ ‖1 - Complex.I * ω‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp
    nlinarith
  linarith

private lemma denom_ne {ω : ℂ} (h : 0 ≤ ω.im) : 1 - Complex.I * ω ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (norm_ge h))

private lemma debye_re (x : ℝ) : (debye x).re = 1 / (1 + x ^ 2) := by
  simp [debye, Complex.inv_re, Complex.normSq_apply, sq]

private lemma debye_im (x : ℝ) : (debye x).im = x / (1 + x ^ 2) := by
  simp [debye, Complex.inv_im, Complex.normSq_apply, sq]

private lemma debye_diff {ω : ℂ} (h : 0 ≤ ω.im) : DifferentiableAt ℂ debye ω :=
  DifferentiableAt.inv (by fun_prop) (denom_ne h)

private lemma debye_cross (ω : ℂ) (_ : 0 ≤ ω.im) : debye (-star ω) = star (debye ω) := by
  simp [debye]

private lemma debye_decay : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
    ∀ ω : ℂ, 0 ≤ ω.im → ‖debye ω‖ ≤ C * (1 + ‖ω‖) ^ (-α) := by
  refine ⟨2, 1, two_pos, one_pos, fun ω h => ?_⟩
  have h1 : 0 < 1 + ‖ω‖ := by positivity
  rw [debye, norm_inv, Real.rpow_neg_one, ← div_eq_mul_inv, ← inv_div]
  exact inv_anti₀ (by positivity) (norm_ge h)

private lemma debye_holder (ω₀ : ℝ) : ∃ β L : NNReal, ∃ δ : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < δ ∧
    HolderOnWith L β (fun x : ℝ => debye (x : ℂ)) (Set.Ioo (ω₀ - δ) (ω₀ + δ)) := by
  refine ⟨1, 1, 1, one_pos, le_rfl, one_pos, holderOnWith_one.2 (LipschitzWith.lipschitzOnWith ?_)⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hn (t : ℝ) : 1 ≤ ‖1 - Complex.I * (t : ℂ)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp
  have hx := denom_ne (ω := (x : ℂ)) (by simp)
  have hy := denom_ne (ω := (y : ℂ)) (by simp)
  have hsub : debye x - debye y =
      Complex.I * ((x - y : ℝ) : ℂ) / ((1 - Complex.I * x) * (1 - Complex.I * y)) := by
    rw [debye, debye]
    field_simp
    push_cast
    ring
  rw [dist_eq_norm, hsub, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    NNReal.coe_one, one_mul, dist_eq_norm]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (hn x) (hn y))

private lemma debye_holo : DifferentiableOn ℂ debye {ω : ℂ | 0 < ω.im} :=
  fun _ h => (debye_diff (le_of_lt h)).differentiableWithinAt

private lemma debye_cont : ContinuousOn debye {ω : ℂ | 0 ≤ ω.im} :=
  fun _ h => (debye_diff h).continuousAt.continuousWithinAt

-- Every hypothesis holds for this response, and the static sum rule evaluates `∫₀^∞ dx/(1+x²)`.
example : ∫ x in Set.Ioi (0 : ℝ), 1 / (1 + x ^ 2) = Real.pi / 2 := by
  have hcongr : Set.EqOn (fun x : ℝ => (debye x).im / x) (fun x => 1 / (1 + x ^ 2))
      (Set.Ioi 0) := fun x hx => by
    have hx0 : x ≠ 0 := ne_of_gt hx
    simp only [debye_im]
    field_simp
  have hint : IntegrableOn (fun x : ℝ => (debye x).im / x) (Set.Ioo 0 1) := by
    refine IntegrableOn.congr_fun ?_ (hcongr.mono Set.Ioo_subset_Ioi_self).symm measurableSet_Ioo
    refine (Continuous.integrableOn_Icc ?_).mono_set Set.Ioo_subset_Icc_self
    exact continuous_const.div (by fun_prop) fun x => by positivity
  have hkk := kramers_kronig debye_holo debye_cont debye_cross debye_decay debye_holder
  have h := (hkk.2.2
    ⟨fun x hx => by rw [debye_im]; positivity, 1, one_pos, hint⟩).1
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr] at h
  have h1 : (1 : ℝ) = 2 / Real.pi * ∫ x in Set.Ioi (0 : ℝ), 1 / (1 + x ^ 2) := by
    have h0 : debye 0 = 1 := by simp [debye]
    rw [h0] at h
    exact_mod_cast h
  have hπ := Real.pi_pos
  field_simp at h1
  linarith

-- A full-line relation at `ω = 1`, with the sign and the constant made explicit.
example : Tendsto
    (fun p : ℝ × ℝ =>
      (∫ x in (-p.2)..(1 - p.1), 1 / (1 + x ^ 2) / (x - 1)) +
      (∫ x in (1 + p.1)..p.2, 1 / (1 + x ^ 2) / (x - 1)))
    (𝓝[>] 0 ×ˢ atTop) (𝓝 (-(Real.pi / 2))) := by
  have hkk := kramers_kronig debye_holo debye_cont debye_cross debye_decay debye_holder
  have h := (hkk.1 1).2.2
  simp only [debye_re, debye_im] at h
  convert h using 2
  ring

-- The half-line form at a negative frequency, where the excised window is about `|ω| = 1`.
example : Tendsto
    (fun p : ℝ × ℝ => ∫ x in (Set.Icc 0 p.2 \ Set.Ioo (1 - p.1) (1 + p.1)),
      1 / (1 + x ^ 2) / (x ^ 2 - 1))
    (𝓝[>] 0 ×ˢ atTop) (𝓝 (-(Real.pi / 4))) := by
  have hkk := kramers_kronig debye_holo debye_cont debye_cross debye_decay debye_holder
  have h := hkk.2.1 (-1) (by norm_num)
  simp only [debye_re, debye_im, abs_neg, abs_one] at h
  convert h using 2
  · norm_num
  · ring

-- At `ω = 0` the other half-line form is the improper integral of `Im χ(x)/x`.
example : Tendsto
    (fun p : ℝ × ℝ => ∫ x in (Set.Icc 0 p.2 \ Set.Ioo (-p.1) p.1),
      x * (x / (1 + x ^ 2)) / x ^ 2)
    (𝓝[>] 0 ×ˢ atTop) (𝓝 (Real.pi / 2)) := by
  have hkk := kramers_kronig debye_holo debye_cont debye_cross debye_decay debye_holder
  have h := (hkk.1 0).2.1
  simp only [debye_re, debye_im] at h
  simpa using h
