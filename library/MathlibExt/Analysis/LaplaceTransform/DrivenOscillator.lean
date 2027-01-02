/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.LaplaceTransform.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.LaplaceTransform.BasicProperties
import MathlibExt.Analysis.LaplaceTransform.Derivative

/-!
# A driven oscillator starting from rest

The displacement and velocity on the closed positive ray have sine and cosine integral
representations. Their exponential bounds follow from the force alone.
-/

open Set MeasureTheory

noncomputable section

namespace DrivenOscillator

/-- `x` is a twice continuously differentiable solution of `x'' + w² x = f` on `[0, ∞)`,
with zero displacement and velocity at time zero. Derivatives there are from the right.
The values of `f` and `x` at negative times are unrestricted. -/
@[expose] public def Solves (w : ℝ) (f x : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 x (Ici 0) ∧ x 0 = 0 ∧ derivWithin x (Ici 0) 0 = 0 ∧
    ∀ t ∈ Ici (0 : ℝ), iteratedDerivWithin 2 x (Ici 0) t + (w : ℂ) ^ 2 * x t = f t

variable {w M a : ℝ} {f x : ℝ → ℂ}

private theorem velocity_diff (hx : Solves w f x) :
    ContDiffOn ℝ 1 (derivWithin x (Ici 0)) (Ici 0) :=
  hx.1.derivWithin (uniqueDiffOn_Ici 0) le_rfl

private theorem acceleration (hx : Solves w f x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (derivWithin x (Ici 0)) (iteratedDerivWithin 2 x (Ici 0) t) (Ici 0) t := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact ((velocity_diff hx).differentiableOn one_ne_zero t ht).hasDerivWithinAt

-- Pair the solution with a homogeneous solution running backwards from the terminal time.
private theorem integral_pairing (hf : ContinuousOn f (Ici 0)) (hx : Solves w f x)
    {p q : ℝ → ℂ} (hp : ∀ u, HasDerivAt p ((w : ℂ) ^ 2 * q u) u)
    (hq : ∀ u, HasDerivAt q (-p u) u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, q u * f u) = p t * x t + q t * derivWithin x (Ici 0) t := by
  let v := derivWithin x (Ici 0)
  let F := fun u => p u * x u + q u * v u
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun u => (hp u).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun u => (hq u).continuousAt
  have hc : ContinuousOn F (Icc 0 t) :=
    ((cp.continuousOn.mul hx.1.continuousOn).add
      (cq.continuousOn.mul (velocity_diff hx).continuousOn)).mono Icc_subset_Ici_self
  have hd (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivWithinAt F (q u * f u) (Ioi u) u := by
    have dx : HasDerivWithinAt x (v u) (Ici 0) u :=
      (hx.1.differentiableOn (by norm_num) u hu.1.le).hasDerivWithinAt
    have h := ((hp u).hasDerivWithinAt.mul dx).add
      ((hq u).hasDerivWithinAt.mul (acceleration hx hu.1.le))
    refine (h.mono (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hu.1.le))).congr_deriv ?_
    rw [← hx.2.2.2 u hu.1.le]
    dsimp [v]
    ring
  have hi : IntervalIntegrable (fun u => q u * f u) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (cq.continuousOn.mul hf).mono Icc_subset_Ici_self
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hc hd hi]
  simp [F, v, hx.2.1, hx.2.2.1]

private theorem backward_trig (w t u : ℝ) :
    HasDerivAt (fun r => (Real.sin (w * (t - r)) : ℂ))
      (-(w : ℂ) * Real.cos (w * (t - u))) u ∧
    HasDerivAt (fun r => (Real.cos (w * (t - r)) : ℂ))
      ((w : ℂ) * Real.sin (w * (t - u))) u := by
  have h := ((hasDerivAt_id' u).const_sub t).const_mul w
  exact ⟨h.sin.ofReal_comp.congr_deriv (by push_cast; ring),
    h.cos.ofReal_comp.congr_deriv (by push_cast; ring)⟩

private theorem response (hw : 0 < w) (hf : ContinuousOn f (Ici 0)) (hx : Solves w f x)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = (w : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t, (Real.sin (w * (t - u)) : ℂ) * f u := by
  have h := integral_pairing hf hx (p := fun u => (w : ℂ) * Real.cos (w * (t - u)))
    (q := fun u => (Real.sin (w * (t - u)) : ℂ))
    (fun u => ((backward_trig w t u).2.const_mul _).congr_deriv (by ring))
    (fun u => (backward_trig w t u).1.congr_deriv (by ring)) ht
  rw [h]
  simp [hw.ne']

private theorem velocity (hf : ContinuousOn f (Ici 0)) (hx : Solves w f x)
    {t : ℝ} (ht : 0 ≤ t) :
    derivWithin x (Ici 0) t = ∫ u in (0 : ℝ)..t, (Real.cos (w * (t - u)) : ℂ) * f u := by
  have h := integral_pairing hf hx (p := fun u => -(w : ℂ) * Real.sin (w * (t - u)))
    (q := fun u => (Real.cos (w * (t - u)) : ℂ))
    (fun u => ((backward_trig w t u).1.const_mul _).congr_deriv (by ring))
    (fun u => (backward_trig w t u).2.congr_deriv (by ring)) ht
  rw [h]
  simp

private theorem exists_solution (hw : 0 < w) (hf : ContinuousOn f (Ici 0)) :
    ∃ x, Solves w f x := by
  let g := fun t : ℝ => f (max t 0)
  have cg : Continuous g := hf.comp_continuous (continuous_id.max continuous_const)
    (fun _ => le_max_right _ _)
  let S := fun t : ℝ => (Real.sin (w * t) : ℂ)
  let C := fun t : ℝ => (Real.cos (w * t) : ℂ)
  have dS (t : ℝ) : HasDerivAt S (C t * w) t := by
    simpa only [S, C, mul_one, Complex.ofReal_mul] using
      ((hasDerivAt_id' t).const_mul w).sin.ofReal_comp
  have dC (t : ℝ) : HasDerivAt C (-S t * w) t := by
    simpa only [S, C, mul_one, Complex.ofReal_mul, Complex.ofReal_neg] using
      ((hasDerivAt_id' t).const_mul w).cos.ofReal_comp
  let U := fun t => ∫ u in (0 : ℝ)..t, C u * g u
  let V := fun t => ∫ u in (0 : ℝ)..t, S u * g u
  have dU (t : ℝ) : HasDerivAt U (C t * g t) t := by
    have h : Continuous (fun u => C u * g u) :=
      (continuous_iff_continuousAt.mpr fun u => (dC u).continuousAt).mul cg
    exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  have dV (t : ℝ) : HasDerivAt V (S t * g t) t := by
    have h : Continuous (fun u => S u * g u) :=
      (continuous_iff_continuousAt.mpr fun u => (dS u).continuousAt).mul cg
    exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
      (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  let y := fun t => (w : ℂ)⁻¹ * (S t * U t - C t * V t)
  let v := fun t => C t * U t + S t * V t
  have hw' : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have dy (t : ℝ) : HasDerivAt y (v t) t := by
    refine ((((dS t).mul (dU t)).sub ((dC t).mul (dV t))).const_mul _).congr_deriv ?_
    dsimp [v]
    field_simp
    ring
  have dv (t : ℝ) : HasDerivAt v (g t - (w : ℂ) ^ 2 * y t) t := by
    have trig : S t ^ 2 + C t ^ 2 = 1 := by
      simpa only [S, C, Complex.ofReal_sin, Complex.ofReal_cos] using
        Complex.sin_sq_add_cos_sq (w * t : ℝ)
    refine (((dC t).mul (dU t)).add ((dS t).mul (dV t))).congr_deriv ?_
    calc
      _ = (S t ^ 2 + C t ^ 2) * g t - w * (S t * U t - C t * V t) := by ring
      _ = _ := by rw [trig]; dsimp [y]; field_simp
  have cy : ContDiff ℝ 2 y := by
    refine (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun t => (dy t).differentiableAt, by simp, ?_⟩
    rw [show deriv y = v from funext fun t => (dy t).deriv]
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (dv t).differentiableAt, ?_⟩
    rw [show deriv v = _ from funext fun t => (dv t).deriv]
    exact cg.sub (continuous_const.mul (continuous_iff_continuousAt.mpr fun t =>
      (dy t).continuousAt))
  have hvel : EqOn (derivWithin y (Ici 0)) v (Ici 0) := fun t ht =>
    (dy t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨y, cy.contDiffOn, by simp [y, U, V], ?_, ?_⟩
  · rw [hvel self_mem_Ici]
    simp [v, U, V]
  · intro t ht
    have h := (dv t).hasDerivWithinAt.congr_of_mem (fun _ hu => hvel hu) ht
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      h.derivWithin (uniqueDiffOn_Ici 0 t ht), sub_add_cancel]
    simp only [g, max_eq_left (mem_Ici.mp ht)]

private theorem bound_nonneg (h : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (a * t)) : 0 ≤ M := by
  simpa using (norm_nonneg (f 0)).trans (h 0 le_rfl)

private theorem integral_bound (ha : 0 ≤ a) (h : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (a * t))
    {b t : ℝ} (hb : a < b) (ht : 0 ≤ t) {k : ℝ → ℝ} (hk : ∀ u, |k u| ≤ 1) :
    ‖∫ u in (0 : ℝ)..t, (k u : ℂ) * f u‖ ≤ M / (b - a) * Real.exp (b * t) := by
  have hM := bound_nonneg h
  have hba := sub_pos.mpr hb
  calc
    _ ≤ M * Real.exp (a * t) * |t - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [uIoc_of_le ht] at hu
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hk u)).trans
        ((h u hu.1.le).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 ha)) hM))
    _ = M / (b - a) * (Real.exp (a * t) * ((b - a) * t)) := by
      rw [sub_zero, abs_of_nonneg ht]
      field_simp
    _ ≤ M / (b - a) * (Real.exp (a * t) * Real.exp ((b - a) * t)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hM hba.le)
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    _ = _ := by rw [← Real.exp_add, ← add_mul, add_sub_cancel]

private theorem growth (hw : 0 < w) (ha : 0 ≤ a) (hf : ContinuousOn f (Ici 0))
    (h : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (a * t)) (hx : Solves w f x) (b : ℝ) (hb : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
      max ‖x t‖ (max ‖derivWithin x (Ici 0) t‖ ‖iteratedDerivWithin 2 x (Ici 0) t‖) ≤
        C * Real.exp (b * t) := by
  let D := M / (b - a)
  let A := ‖(w : ℂ)⁻¹‖ * D
  let B := M + ‖(w : ℂ) ^ 2‖ * A
  have hM := bound_nonneg h
  have hD : 0 ≤ D := div_nonneg hM (sub_nonneg.mpr hb.le)
  refine ⟨max A (max D B), (mul_nonneg (norm_nonneg _) hD).trans (le_max_left _ _), ?_⟩
  intro t ht
  have hx0 : ‖x t‖ ≤ A * Real.exp (b * t) := by
    rw [response hw hf hx ht, norm_mul]
    dsimp only [A, D]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_bound ha h hb ht
      (k := fun u => Real.sin (w * (t - u))) fun _ => Real.abs_sin_le_one _) (norm_nonneg _)
  have hv : ‖derivWithin x (Ici 0) t‖ ≤ D * Real.exp (b * t) := by
    rw [velocity hf hx ht]
    exact integral_bound ha h hb ht (k := fun u => Real.cos (w * (t - u)))
      fun _ => Real.abs_cos_le_one _
  have hacc : ‖iteratedDerivWithin 2 x (Ici 0) t‖ ≤ B * Real.exp (b * t) := by
    rw [eq_sub_of_add_eq (hx.2.2.2 t ht)]
    refine (norm_sub_le _ _).trans ?_
    dsimp only [B]
    rw [add_mul, mul_assoc, norm_mul]
    exact add_le_add ((h t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le ht)) hM))
      (mul_le_mul_of_nonneg_left hx0 (norm_nonneg _))
  rw [max_mul_of_nonneg _ _ (Real.exp_pos _).le, max_mul_of_nonneg _ _ (Real.exp_pos _).le]
  exact max_le_max hx0 (max_le_max hv hacc)

/-- For `w > 0` and `a ≥ 0`, let the continuous complex force `f` on `[0, ∞)` satisfy
`‖f t‖ ≤ M exp(a t)`. There is a unique `C²` solution there of `x'' + w² x = f` with
`x(0) = x'(0) = 0`, taking right derivatives at zero. Its value at `t` is the integral of
`sin(w(t-u)) f(u) / w` from zero to `t`. For each `b > a` its norm and the norms of its
first two derivatives have a common bound `C exp(b t)` with `C ≥ 0`.
The sign of `M` follows from the bound at zero.

Source: derived here. -/
public theorem exists_unique_solution_and_bound_of_exp_bound (w M a : ℝ) (f : ℝ → ℂ)
    (hw : 0 < w) (ha : 0 ≤ a) (hf : ContinuousOn f (Ici 0))
    (h : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (a * t)) :
    ∃ x : ℝ → ℂ, Solves w f x ∧
      (∀ y : ℝ → ℂ, Solves w f y → EqOn y x (Ici 0)) ∧
      (∀ t ≥ 0, x t = (w : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t, (Real.sin (w * (t - u)) : ℂ) * f u) ∧
      ∀ b > a, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
        max ‖x t‖ (max ‖derivWithin x (Ici 0) t‖ ‖iteratedDerivWithin 2 x (Ici 0) t‖) ≤
          C * Real.exp (b * t) := by
  obtain ⟨y, hy⟩ := exists_solution hw hf
  refine ⟨y, hy, ?_, fun _ ht => response hw hf hy ht, growth hw ha hf h hy⟩
  exact fun z hz _ ht => (response hw hf hz ht).trans (response hw hf hy ht).symm

/-- **Sine response and exponential bound for a driven oscillator.** For `w > 0`, `M,a ≥ 0`
and a continuous complex force with `‖f t‖ ≤ M exp(a t)` for `t ≥ 0`, the equation
`x'' + w² x = f` has a unique `C²` solution on `[0, ∞)` with `x(0) = x'(0) = 0` and right
derivatives at zero. It is the integral of `sin(w(t-u)) f(u) / w` from zero to `t`.
For each `b > a`, a single `C ≥ 0` bounds the norms of all three functions `x, x', x''`
by `C exp(b t)`. The hypothesis `_hM` is retained although the force bound implies it at zero.

Source: derived here. For transform context only, [Jiří Lebl, *Notes on Diffy Qs: Differential
Equations for Engineers* (6th ed., version 6.11, May 18, 2026, §6.2.1, Table 6.2, p. 300,
and §6.2.4, Example 6.2.3, p. 304)][leblDiffyQsV611] (not read; unverified). -/
public theorem exists_unique_solution_and_bound (w M a : ℝ) (f : ℝ → ℂ)
    (hw : 0 < w) (_hM : 0 ≤ M) (ha : 0 ≤ a) (hf : ContinuousOn f (Ici 0))
    (h : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (a * t)) :
    ∃ x : ℝ → ℂ, Solves w f x ∧
      (∀ y : ℝ → ℂ, Solves w f y → EqOn y x (Ici 0)) ∧
      (∀ t ≥ 0, x t = (w : ℂ)⁻¹ * ∫ u in (0 : ℝ)..t, (Real.sin (w * (t - u)) : ℂ) * f u) ∧
      ∀ b > a, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0,
        max ‖x t‖ (max ‖derivWithin x (Ici 0) t‖ ‖iteratedDerivWithin 2 x (Ici 0) t‖) ≤
          C * Real.exp (b * t) :=
  exists_unique_solution_and_bound_of_exp_bound w M a f hw ha hf h

private theorem transform (hw : 0 < w) (ha : 0 ≤ a) (hf : ContinuousOn f (Ici 0))
    (h : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (a * t)) (hx : Solves w f x)
    {s : ℂ} (hs : a < s.re) :
    LaplaceConvergent x s ∧ LaplaceConvergent f s ∧
      (s ^ 2 + (w : ℂ) ^ 2) * laplace x s = laplace f s := by
  obtain ⟨b, hb, hbs⟩ := exists_between hs
  obtain ⟨C, hC, hbound⟩ := growth hw ha hf h hx b hb
  let v := derivWithin x (Ici 0)
  let z := iteratedDerivWithin 2 x (Ici 0)
  have hv : ContinuousOn v (Ici 0) := (velocity_diff hx).continuousOn
  have hz : ContinuousOn z (Ici 0) :=
    hx.1.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) (uniqueDiffOn_Ici 0)
  obtain ⟨cx, _, lv⟩ := LaplaceTransform.laplace_deriv_of_norm_le_exp x v
    (fun t ht => (hx.1.differentiableOn (by norm_num) t ht).hasDerivWithinAt) hv hC
    (fun t ht => ⟨(max_le_iff.mp (hbound t ht)).1,
      (max_le_iff.mp (max_le_iff.mp (hbound t ht)).2).1⟩) hbs
  obtain ⟨_, cz, lz⟩ := LaplaceTransform.laplace_deriv_of_norm_le_exp v z
    (fun _ ht => acceleration hx ht) hz hC
    (fun t ht => max_le_iff.mp (max_le_iff.mp (hbound t ht)).2) hbs
  have cf := laplaceConvergent_of_norm_le_exp f a M
    ((hf.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) (bound_nonneg h) h hs
  have hmul := hasLaplace_const_smul cx ((w : ℂ) ^ 2)
  have hadd := (hasLaplace_add cz hmul.1).2
  rw [hmul.2, lz, lv, hx.2.1, show v 0 = 0 from hx.2.2.1, sub_zero, sub_zero] at hadd
  refine ⟨cx, cf, ?_⟩
  calc
    _ = s • (s • laplace x s) + (w : ℂ) ^ 2 • laplace x s := by simp only [smul_eq_mul]; ring
    _ = _ := hadd.symm
    _ = laplace f s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact congrArg (Complex.exp (-s * (t : ℂ)) • ·) (hx.2.2.2 t (mem_Ioi.mp ht).le)

/-- For `w > 0` and `a ≥ 0`, let the continuous complex force `f` on `[0, ∞)` satisfy
`‖f t‖ ≤ M exp(a t)`. Take a `C²` solution of `x'' + w² x = f` there with `x(0) = x'(0) = 0`,
using right derivatives at zero. For `a < s.re` the one-sided transforms `X` of `x` and `F`
of `f` converge absolutely, `(s² + w²) X(s) = F(s)` and `X(s) = F(s) / (s² + w²)`.
The denominator is nonzero there: its roots are exactly `±iw` on the imaginary axis.
No separate sign assumption on `M` or growth assumption on the solution is needed.

Source: derived here. -/
public theorem laplace_solution_half_plane_of_exp_bound (w M a : ℝ) (f x : ℝ → ℂ)
    (hw : 0 < w) (ha : 0 ≤ a) (hf : ContinuousOn f (Ici 0))
    (h : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (a * t)) (hx : Solves w f x) :
    (∀ s : ℂ, a < s.re → LaplaceConvergent x s ∧ LaplaceConvergent f s ∧
      (s ^ 2 + (w : ℂ) ^ 2) * laplace x s = laplace f s ∧ s ^ 2 + (w : ℂ) ^ 2 ≠ 0 ∧
      laplace x s = laplace f s / (s ^ 2 + (w : ℂ) ^ 2)) ∧
    (∀ z : ℂ, z ^ 2 + (w : ℂ) ^ 2 = 0 ↔ z = Complex.I * w ∨ z = -(Complex.I * w)) ∧
    (∀ z : ℂ, z ^ 2 + (w : ℂ) ^ 2 = 0 → z.re = 0 ∧ ¬ a < z.re) := by
  have roots (z : ℂ) : z ^ 2 + (w : ℂ) ^ 2 = 0 ↔ z = Complex.I * w ∨ z = -(Complex.I * w) := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg, mul_pow, Complex.I_sq, neg_one_mul, add_eq_zero_iff_eq_neg]
  have outside (z : ℂ) (hz : z ^ 2 + (w : ℂ) ^ 2 = 0) : z.re = 0 ∧ ¬ a < z.re := by
    rcases (roots z).mp hz with rfl | rfl <;> simp [not_lt.mpr ha]
  refine ⟨?_, roots, outside⟩
  intro s hs
  obtain ⟨cx, cf, heq⟩ := transform hw ha hf h hx hs
  have hne : s ^ 2 + (w : ℂ) ^ 2 ≠ 0 := fun hz => (outside s hz).2 hs
  exact ⟨cx, cf, heq, hne, (eq_div_iff hne).mpr ((mul_comm _ _).trans heq)⟩

/-- **Laplace identity throughout the open convergence half plane.** Let `w > 0`, `M,a ≥ 0`
and `f` be continuous on `[0, ∞)` with `‖f t‖ ≤ M exp(a t)` there. Let `x` be the `C²`
solution of `x'' + w² x = f` with zero initial displacement and velocity, using right
derivatives at zero. For `a < s.re` both one-sided transforms converge absolutely and
`(s² + w²) X(s) = F(s)`, hence `X(s) = F(s) / (s² + w²)`. The denominator is nonzero there:
its roots are exactly `±iw` on the imaginary axis. No growth bound on `x` is assumed.
The hypothesis `_hM` is retained although the force bound implies it at zero.

Source: the full half-plane result is derived here. For the transform rules and oscillator
example, [Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (6th ed.,
version 6.11, May 18, 2026, §6.2.1, Table 6.2, p. 300, and §6.2.4, Example 6.2.3,
p. 304)][leblDiffyQsV611] (not read; unverified). -/
public theorem laplace_solution_half_plane (w M a : ℝ) (f x : ℝ → ℂ)
    (hw : 0 < w) (_hM : 0 ≤ M) (ha : 0 ≤ a) (hf : ContinuousOn f (Ici 0))
    (h : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (a * t)) (hx : Solves w f x) :
    (∀ s : ℂ, a < s.re → LaplaceConvergent x s ∧ LaplaceConvergent f s ∧
      (s ^ 2 + (w : ℂ) ^ 2) * laplace x s = laplace f s ∧ s ^ 2 + (w : ℂ) ^ 2 ≠ 0 ∧
      laplace x s = laplace f s / (s ^ 2 + (w : ℂ) ^ 2)) ∧
    (∀ z : ℂ, z ^ 2 + (w : ℂ) ^ 2 = 0 ↔ z = Complex.I * w ∨ z = -(Complex.I * w)) ∧
    (∀ z : ℂ, z ^ 2 + (w : ℂ) ^ 2 = 0 → z.re = 0 ∧ ¬ a < z.re) :=
  laplace_solution_half_plane_of_exp_bound w M a f x hw ha hf h hx

end DrivenOscillator
