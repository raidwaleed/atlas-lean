/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Geometry.ThinShellCubeBound
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform
public import MathlibExt.Probability.ThinShellBoundsUniformCubeIsotropicVariance
public import MathlibExt.Probability.ThinShellBoundsKlartag2007aWidthBound
public import MathlibExt.Probability.Geometry.ThinShellFleury2010
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Tactic.NormNum.RealSqrt
import MathlibExt.MeasureTheory.Integral.PrekopaLeindler
import MathlibExt.Probability.Geometry.ThinShellMoments

/-!
# The Klartag–Lehec bound for the thin-shell width

The thin-shell width of dimension `n` is bounded by a constant that does not depend on `n`.

The first proof of this dimension-free thin-shell width bound appeared in B. Klartag and J. Lehec,
*Thin-shell bounds via parallel coupling*, arXiv:2507.15495v1 (2025), Theorem 1.1 (read in
arXiv:2507.15495v1). This formalization makes no claim of independence or priority.

## Main results

* `MathlibExt.Probability.ThinShell.klartagLehec2025_width_bound`: there is a real `C > 0` with
  `thinShellWidth n ≤ C` for every natural number `n ≥ 1`.

## Outline of the proof

The proof bounds `∫ (‖x‖ ^ 2 - n) ^ 2 dμ` by a multiple of `n` for every isotropic log-concave `μ`.
It has the structure of the source: an inequality that reduces the variance of `‖x‖ ^ 2` to the
pairing of the coordinates with test functions, and growth estimates for the covariance of the
Gaussian tilts of `μ`. The stochastic process of the source is replaced by a comparison principle
for functions of the tilt parameters, so no stochastic calculus is used.

* *Static part.* For a smooth, uniformly log-concave density we solve the weighted Poisson equation
  approximately with test functions (weakly harmonic functions are constant) and combine it with
  Bochner's formula. This gives the improved Lichnerowicz inequality (Klartag, Ars Inveniendi
  Analytica (2023), Paper 4; not read; unverified): if the covariance is at most `u` and the
  potential is `s`-uniformly convex, the Poincaré constant is at most `√(u / s)`.
* *Third moments.* The improved Lichnerowicz inequality, applied to a Gaussian smoothing of a linear
  image of a tilt, bounds the third moments of the tilt in an eigenbasis of its covariance. The
  source credits this bound to Guan, arXiv:2412.09075 (not read; unverified).
* *Comparison principle.* For the tilts of `μ` by `exp (⟪c, x⟫ - s * ‖x‖ ^ 2 / 2)` we compare the
  pairing `∑ i, Cov(x i, φ i)` with `θ * E ∑ i, ‖∇ φ i‖ ^ 2`, a multiple of `n / θ` and the trace of
  `l ^ (b + 3) / (1 + K * √(s * l)) ^ (2 * b)` over the eigenvalues `l` of the covariance. The time
  derivative of this trace absorbs the third moments.
* *Conclusion.* The pairing bound with `φ i = ∂ i U`, where `U` approximately solves the weighted
  Poisson equation for `‖x - a‖ ^ 2 - c` in `L²`, bounds the variance of the squared radius of a
  smoothed law; a limit gives the general case.

## References

* B. Klartag and J. Lehec, *Thin-shell bounds via parallel coupling*, arXiv:2507.15495v1 (2025),
  Introduction and Theorem 1.1.
-/

open MeasureTheory

namespace MathlibExt.Probability.ThinShell

namespace BoundedWidth

/-! ### The scalar potential

For `κ ≥ 0` and `l ≥ 0` put `q = (1 + κ * √l)⁻¹` and `f = l ^ (b + 3) * q ^ (2 * b)`. The function
`gd` is the derivative of `f` in `l`, and `gw` is an increasing upper bound for its second
derivative. With `κ = 48 * b * √s` and `b ≥ 500` the time derivative of `f` absorbs the third
moment terms as long as `s * l ≤ 1`.
-/

section

open Real Set Filter Topology

/-- The damping factor of the potential. -/
private noncomputable def qf (κ l : ℝ) : ℝ := (1 + κ * √l)⁻¹

/-- The scalar potential. -/
private noncomputable def gf (b : ℕ) (κ l : ℝ) : ℝ := l ^ (b + 3) * qf κ l ^ (2 * b)

/-- The derivative of the scalar potential in `l`. -/
private noncomputable def gd (b : ℕ) (κ l : ℝ) : ℝ :=
  l ^ (b + 2) * qf κ l ^ (2 * b) * (3 + b * qf κ l)

/-- An increasing upper bound for the second derivative of the scalar potential in `l`. -/
private noncomputable def gw (b : ℕ) (κ l : ℝ) : ℝ :=
  l ^ (b + 1) * qf κ l ^ (2 * b) * (3 + b * qf κ l) ^ 2

variable {b : ℕ} {κ l m : ℝ}

private lemma qf_den_pos (hκ : 0 ≤ κ) (l : ℝ) : 0 < 1 + κ * √l := by positivity
private lemma qf_pos (hκ : 0 ≤ κ) (l : ℝ) : 0 < qf κ l := inv_pos.mpr (qf_den_pos hκ l)
private lemma qf_le_one (hκ : 0 ≤ κ) (l : ℝ) : qf κ l ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
private lemma qf_mul (hκ : 0 ≤ κ) (l : ℝ) : κ * √l * qf κ l = 1 - qf κ l := by
  have h : (1 + κ * √l) * qf κ l = 1 := mul_inv_cancel₀ (qf_den_pos hκ l).ne'
  linarith

private lemma qf_cont (hκ : 0 ≤ κ) : Continuous (qf κ) :=
  (by fun_prop : Continuous fun l => 1 + κ * √l).inv₀ fun l => (qf_den_pos hκ l).ne'
private lemma gf_cont (hκ : 0 ≤ κ) : Continuous (gf b κ) := by
  have := qf_cont hκ; unfold gf; fun_prop
private lemma gd_cont (hκ : 0 ≤ κ) : Continuous (gd b κ) := by
  have := qf_cont hκ; unfold gd; fun_prop
private lemma gw_cont (hκ : 0 ≤ κ) : Continuous (gw b κ) := by
  have := qf_cont hκ; unfold gw; fun_prop

private lemma gf_nonneg (hκ : 0 ≤ κ) (hl : 0 ≤ l) : 0 ≤ gf b κ l := by
  have := qf_pos hκ l; unfold gf; positivity
private lemma gd_nonneg (hκ : 0 ≤ κ) (hl : 0 ≤ l) : 0 ≤ gd b κ l := by
  have := qf_pos hκ l; unfold gd; positivity
private lemma gw_nonneg (hκ : 0 ≤ κ) (hl : 0 ≤ l) : 0 ≤ gw b κ l := by
  have := qf_pos hκ l; unfold gw; positivity
private lemma gf_le_pow (hκ : 0 ≤ κ) (hl : 0 ≤ l) : gf b κ l ≤ l ^ (b + 3) :=
  mul_le_of_le_one_right (by positivity) (pow_le_one₀ (qf_pos hκ l).le (qf_le_one hκ l))
private lemma gw_le_pow (hκ : 0 ≤ κ) (hl : 0 ≤ l) : gw b κ l ≤ l ^ (b + 1) * (3 + b) ^ 2 := by
  have h0 := (qf_pos hκ l).le
  have h1 := qf_le_one hκ l
  unfold gw
  refine mul_le_mul (mul_le_of_le_one_right (by positivity) (pow_le_one₀ h0 h1)) ?_
    (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) b) h1]) 2

/-- `√l q` is increasing. -/
private lemma sqrt_mul_qf_mono (hκ : 0 ≤ κ) (h : l ≤ m) : √l * qf κ l ≤ √m * qf κ m := by
  have h' := Real.sqrt_le_sqrt h
  unfold qf
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (qf_den_pos hκ l) (qf_den_pos hκ m)]
  nlinarith

private lemma gw_eq (hl : 0 ≤ l) :
    gw b κ l = (√l * qf κ l) ^ (2 * b) * (3 * √l + b * (√l * qf κ l)) ^ 2 := by
  have h : √l ^ 2 = l := Real.sq_sqrt hl
  have h2 : √l ^ (2 * b) = l ^ b := by rw [pow_mul, h]
  rw [mul_pow, h2, show 3 * √l + b * (√l * qf κ l) = √l * (3 + b * qf κ l) by ring, mul_pow, h]
  unfold gw; ring

private lemma gw_mono (hκ : 0 ≤ κ) (hl : 0 ≤ l) (h : l ≤ m) : gw b κ l ≤ gw b κ m := by
  rw [gw_eq hl, gw_eq (hl.trans h)]
  have h1 := sqrt_mul_qf_mono hκ h
  have h0 : 0 ≤ √l * qf κ l := mul_nonneg (Real.sqrt_nonneg _) (qf_pos hκ l).le
  have h2 := Real.sqrt_le_sqrt h
  have h3 := h0.trans h1
  gcongr

private lemma qf_deriv (hκ : 0 ≤ κ) (hl : 0 < l) :
    HasDerivAt (qf κ) (-(κ / (2 * √l)) * qf κ l ^ 2) l := by
  have h := ((((Real.hasDerivAt_sqrt hl.ne').const_mul κ).const_add 1).inv (qf_den_pos hκ l).ne')
  refine h.congr_deriv ?_
  unfold qf
  have := (qf_den_pos hκ l).ne'
  have := (Real.sqrt_pos.mpr hl).ne'
  field_simp

/-- The derivative of `x ↦ qf κ x ^ (2 * b)` at `l > 0`. -/
private lemma qf_pow_deriv (hκ : 0 ≤ κ) (hl : 0 < l) :
    HasDerivAt (fun x => qf κ x ^ (2 * b)) (-(b * (1 - qf κ l) * qf κ l ^ (2 * b)) / l) l := by
  refine ((qf_deriv hκ hl).pow (2 * b)).congr_deriv ?_
  rw [← qf_mul hκ l]
  generalize qf κ l = q
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 < y ∧ y ^ 2 = l := ⟨√l, Real.sqrt_pos.mpr hl, Real.sq_sqrt hl.le⟩
  rw [Real.sqrt_sq hy.le]
  rcases b with _ | b
  · simp
  · rw [show 2 * (b + 1) - 1 = 2 * b + 1 by omega]
    push_cast
    field_simp
    ring

private lemma gf_deriv (hκ : 0 ≤ κ) (hl : 0 < l) : HasDerivAt (gf b κ) (gd b κ l) l := by
  refine ((hasDerivAt_pow (b + 3) l).mul (qf_pow_deriv (b := b) hκ hl)).congr_deriv ?_
  unfold gd
  rw [show b + 3 - 1 = b + 2 by omega]
  push_cast
  field_simp
  ring

private lemma gd_deriv (hκ : 0 ≤ κ) (hl : 0 < l) :
    ∃ d, HasDerivAt (gd b κ) d l ∧ d ≤ gw b κ l := by
  refine ⟨_, (((hasDerivAt_pow (b + 2) l).mul (qf_pow_deriv (b := b) hκ hl)).mul
    (((qf_deriv hκ hl).const_mul (b : ℝ)).const_add 3)), ?_⟩
  have h0 := qf_pos hκ l
  have h1 := qf_le_one hκ l
  have hq := qf_mul hκ l
  have hs := Real.sqrt_pos.mpr hl
  have h : √l ^ 2 = l := Real.sq_sqrt hl.le
  have hd : κ / (2 * √l) * qf κ l ^ 2 = (1 - qf κ l) * qf κ l / (2 * l) := by
    rw [← hq]
    generalize qf κ l = q
    obtain ⟨y, hy, rfl⟩ : ∃ y, 0 < y ∧ y ^ 2 = l := ⟨√l, hs, h⟩
    rw [Real.sqrt_sq hy.le]
    field_simp
  unfold gw
  simp only [Pi.mul_apply, neg_mul]
  rw [hd, show b + 2 - 1 = b + 1 by omega]
  have key : (((b + 2 : ℕ) : ℝ) * l ^ (b + 1) * qf κ l ^ (2 * b) +
      l ^ (b + 2) * (-(b * (1 - qf κ l) * qf κ l ^ (2 * b)) / l)) * (3 + b * qf κ l) +
      l ^ (b + 2) * qf κ l ^ (2 * b) * (b * -((1 - qf κ l) * qf κ l / (2 * l))) =
      l ^ (b + 1) * qf κ l ^ (2 * b) * ((2 + b * qf κ l) * (3 + b * qf κ l) -
        b * ((1 - qf κ l) * qf κ l) / 2) := by
    push_cast
    field_simp
    ring
  rw [key]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : 0 ≤ (b : ℝ) * ((1 - qf κ l) * qf κ l) := by
    have := sub_nonneg.mpr h1
    positivity
  have : 0 ≤ (b : ℝ) * qf κ l := by positivity
  nlinarith

/-- The second order upper bound for the potential. -/
private lemma gf_upper (hκ : 0 ≤ κ) (hl : 0 ≤ l) (hm : 0 ≤ m) :
    gf b κ m ≤ gf b κ l + gd b κ l * (m - l) + (gw b κ l + gw b κ m) / 2 * (m - l) ^ 2 := by
  rcases hl.eq_or_lt with rfl | hl
  · have h0 : gf b κ 0 = 0 := by simp [gf]
    have h1 : gd b κ 0 = 0 := by simp [gd]
    have h2 : gw b κ 0 = 0 := by simp [gw]
    rw [h0, h1, h2]
    have hq := qf_pos hκ m
    have : gf b κ m * 2 ≤ gw b κ m * m ^ 2 := by
      unfold gf gw
      have hb : 0 ≤ (b : ℝ) * qf κ m := by positivity
      have : (2 : ℝ) ≤ (3 + b * qf κ m) ^ 2 := by nlinarith
      calc _ = m ^ (b + 3) * qf κ m ^ (2 * b) * 2 := rfl
        _ ≤ m ^ (b + 3) * qf κ m ^ (2 * b) * (3 + b * qf κ m) ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    linarith
  · set M := max l m + 1 with hM
    set w := gw b κ (max l m) with hw
    have hlM : l < M := by rw [hM]; linarith [le_max_left l m]
    set T := max l m
    have hT : 0 < T := lt_of_lt_of_le hl (le_max_left _ _)
    have hww : w ≤ gw b κ l + gw b κ m := by
      rcases max_cases l m with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hw, show T = _ from h] <;>
        linarith [gw_nonneg (b := b) hκ hl.le, gw_nonneg (b := b) hκ hm]
    -- `gd - w t` is antitone on `[0,T]`
    have hanti : AntitoneOn (fun t => gd b κ t - w * t) (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (((gd_cont hκ).sub (by fun_prop)).continuousOn) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨d, hd, _⟩ := gd_deriv (b := b) hκ hx.1
        exact (hd.fun_sub ((hasDerivAt_id' x).const_mul w)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        obtain ⟨d, hd, hdw⟩ := gd_deriv (b := b) hκ hx.1
        rw [(hd.fun_sub ((hasDerivAt_id' x).const_mul w)).deriv, mul_one]
        linarith [gw_mono (b := b) hκ hx.1.le hx.2.le]
    have hder (x : ℝ) (hx : 0 < x) : HasDerivAt
        (fun t => gf b κ t - gd b κ l * (t - l) - w / 2 * (t - l) ^ 2)
        ((gd b κ x - w * x) - (gd b κ l - w * l)) x := by
      convert ((gf_deriv (b := b) hκ hx).sub (((hasDerivAt_id' x).sub_const l).const_mul
        (gd b κ l))).sub ((((hasDerivAt_id' x).sub_const l).pow 2).const_mul (w / 2)) using 1
      push_cast; ring
    have hc : Continuous (fun t => gf b κ t - gd b κ l * (t - l) - w / 2 * (t - l) ^ 2) := by
      have := gf_cont (b := b) hκ
      fun_prop
    have hlT : l ∈ Icc 0 T := ⟨hl.le, le_max_left _ _⟩
    have key : gf b κ m - gd b κ l * (m - l) - w / 2 * (m - l) ^ 2 ≤ gf b κ l := by
      rcases le_total l m with h | h
      · have : AntitoneOn (fun t => gf b κ t - gd b κ l * (t - l) - w / 2 * (t - l) ^ 2)
            (Icc l m) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn ?_ ?_ <;>
            intro x hx <;> rw [interior_Icc] at hx
          · exact (hder x (hl.trans hx.1)).differentiableAt.differentiableWithinAt
          · rw [(hder x (hl.trans hx.1)).deriv, sub_nonpos]
            exact hanti hlT ⟨(hl.trans hx.1).le, hx.2.le.trans (le_max_right _ _)⟩ hx.1.le
        simpa using this (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
      · have : MonotoneOn (fun t => gf b κ t - gd b κ l * (t - l) - w / 2 * (t - l) ^ 2)
            (Icc m l) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn ?_ ?_ <;>
            intro x hx <;> rw [interior_Icc] at hx
          · exact (hder x (hm.trans_lt hx.1)).differentiableAt.differentiableWithinAt
          · rw [(hder x (hm.trans_lt hx.1)).deriv, sub_nonneg]
            exact hanti ⟨(hm.trans_lt hx.1).le, hx.2.le.trans (le_max_left _ _)⟩ hlT hx.2.le
        simpa using this (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
    nlinarith [sq_nonneg (m - l), mul_le_mul_of_nonneg_right hww (sq_nonneg (m - l))]

/-- The time derivative of the potential. -/
private lemma gf_time {K s : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (l : ℝ) :
    HasDerivAt (fun r => gf b (K * √r) l)
      (-(l ^ (b + 3) * qf (K * √s) l ^ (2 * b) * (√l / √s) * (b * K * qf (K * √s) l))) s := by
  have hκ : 0 ≤ K * √s := by positivity
  have h1 : HasDerivAt (fun r => 1 + K * √r * √l) (K * (1 / (2 * √s)) * √l) s :=
    (((Real.hasDerivAt_sqrt hs.ne').const_mul K).mul_const (√l)).const_add 1
  have h2 := ((h1.inv (qf_den_pos hκ l).ne').pow (2 * b)).const_mul (l ^ (b + 3))
  refine h2.congr_deriv ?_
  have hs' := (Real.sqrt_pos.mpr hs).ne'
  have hd := (qf_den_pos hκ l).ne'
  simp only [Pi.inv_apply]
  change _ * (_ * qf (K * √s) l ^ _ * _) = _
  rw [show -(K * (1 / (2 * √s)) * √l) / (1 + K * √s * √l) ^ 2 =
    -(K * (1 / (2 * √s)) * √l) * qf (K * √s) l ^ 2 by unfold qf; rw [div_eq_mul_inv, inv_pow]]
  rcases b with _ | b
  · simp
  · rw [show 2 * (b + 1) - 1 = 2 * b + 1 by omega]
    push_cast
    field_simp
    ring

/-- The dissipation of the potential dominates the third moment terms. -/
private lemma dissipation {s : ℝ} (hb : 500 ≤ b) (hs : 0 < s) (hl : 0 ≤ l) (hls : s * l ≤ 1) :
    -(l ^ (b + 3) * qf (48 * b * √s) l ^ (2 * b) * (√l / √s) *
        (b * (48 * b) * qf (48 * b * √s) l)) +
      12 * (gw b (48 * b * √s) l * (√(l / s) * l * l)) ≤
      -(√s)⁻¹ * (l ^ (b + 3) * √l * qf (48 * b * √s) l ^ (2 * b)) := by
  have hκ : (0 : ℝ) ≤ 48 * b * √s := by positivity
  set q := qf (48 * b * √s) l with hq
  have h0 : 0 < q := qf_pos hκ l
  have h1 : q ≤ 1 := qf_le_one hκ l
  have hb' : (500 : ℝ) ≤ b := by exact_mod_cast hb
  have hs' := Real.sqrt_pos.mpr hs
  have hsl : √s * √l ≤ 1 := by
    rw [← Real.sqrt_mul hs.le]
    exact Real.sqrt_le_one.mpr hls
  have hql : 1 ≤ q * (1 + 48 * b) := by
    have hd := qf_den_pos hκ l
    have h : q * (1 + 48 * b * √s * √l) = 1 := by
      rw [hq]; exact inv_mul_cancel₀ hd.ne'
    calc 1 = q * (1 + 48 * b * √s * √l) := h.symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ h0.le
        have : 48 * b * (√s * √l) ≤ 48 * (b : ℝ) * 1 := by gcongr
        linarith
  have key : 12 * (3 + b * q) ^ 2 + 1 ≤ b * (48 * b) * q := by
    have hbq : 0 ≤ (b : ℝ) * q := by positivity
    have e1 : (b * q) * (b * q) ≤ b * (b * q) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h1) hbq
    have e2 : 500 * (b * q) ≤ b * (b * q) := mul_le_mul_of_nonneg_right hb' hbq
    have e3 : 1 ≤ q * (49 * b) := hql.trans (mul_le_mul_of_nonneg_left (by linarith) h0.le)
    nlinarith
  have hsd : √(l / s) = √l / √s := Real.sqrt_div hl s
  rw [hsd]
  have hP : 0 ≤ l ^ (b + 3) * q ^ (2 * b) * (√l / √s) := by positivity
  have e : gw b (48 * b * √s) l * (√l / √s * l * l) =
      l ^ (b + 3) * q ^ (2 * b) * (√l / √s) * (3 + b * q) ^ 2 := by
    unfold gw; rw [← hq]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left key hP
  have e2 : -(√s)⁻¹ * (l ^ (b + 3) * √l * q ^ (2 * b)) =
      -(l ^ (b + 3) * q ^ (2 * b) * (√l / √s)) := by ring
  rw [e2]
  linarith

/-- The cube is dominated by the dissipated quantity. -/
private lemma cube_le {s : ℝ} (hs : 0 < s) (hl : 0 ≤ l) (hls : s * l ≤ 1) :
    l ^ 3 ≤ 1 + (1 + 48 * (b : ℝ)) ^ (2 * b) *
      (l ^ (b + 3) * √l * qf (48 * b * √s) l ^ (2 * b)) := by
  have hκ : (0 : ℝ) ≤ 48 * b * √s := by positivity
  set q := qf (48 * b * √s) l with hq
  have h0 : 0 < q := qf_pos hκ l
  rcases le_total l 1 with h | h
  · have : l ^ 3 ≤ 1 := pow_le_one₀ hl h
    have : 0 ≤ (1 + 48 * (b : ℝ)) ^ (2 * b) * (l ^ (b + 3) * √l * q ^ (2 * b)) := by positivity
    linarith
  · have hsl : √s * √l ≤ 1 := by
      rw [← Real.sqrt_mul hs.le]
      exact Real.sqrt_le_one.mpr hls
    have hql : 1 ≤ q * (1 + 48 * b) := by
      have hd := qf_den_pos hκ l
      have h : q * (1 + 48 * b * √s * √l) = 1 := by
        rw [hq]; exact inv_mul_cancel₀ hd.ne'
      calc 1 = q * (1 + 48 * b * √s * √l) := h.symm
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ h0.le
          have : 48 * b * (√s * √l) ≤ 48 * (b : ℝ) * 1 := by gcongr
          linarith
    have e1 : 1 ≤ (q * (1 + 48 * b)) ^ (2 * b) := one_le_pow₀ hql
    have e2 : l ^ 3 ≤ l ^ (b + 3) := pow_le_pow_right₀ h (by omega)
    have e3 : 1 ≤ √l := Real.one_le_sqrt.mpr h
    have e4 : l ^ 3 * 1 * 1 ≤ l ^ (b + 3) * √l * (q * (1 + 48 * b)) ^ (2 * b) := by gcongr
    rw [mul_pow] at e4
    nlinarith

end

/-! ### A comparison principle on the space of tilts

The comparison principle for the backward operator `∂ₛ + Δ / 2 + d · ∇` with bounded drift. The
functions are only upper semicontinuous, and the differential inequality is stated with one-sided
second order expansions, because the trace potential below is not shown to be differentiable.
-/

section

open Real Set Filter Topology
open scoped RealInnerProductSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Lower second order expansions of `u` at `(c,s)` along an orthonormal basis, with a
nonnegative value of the localization operator with drift `d`. -/
private structure SubJet (u : E → ℝ → ℝ) (c : E) (s : ℝ) (d : E) : Prop where
  out : ∃ (e : OrthonormalBasis (Fin n) ℝ E) (P H : Fin n → ℝ) (r : ℝ),
    (∀ i, ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝 0,
      u c s + P i * h + (H i - ε) * h ^ 2 / 2 ≤ u (c + h • e i) s) ∧
    (∀ ε > 0, ∀ᶠ t in 𝓝[>] 0, u c s + (r - ε) * t ≤ u c (s + t)) ∧
    0 ≤ r + (∑ i, H i) / 2 + ∑ i, ⟪d, e i⟫ * P i

private lemma jet_eq {P H a b : ℝ} (h : ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝 0,
    P * h + (H - ε) * h ^ 2 / 2 ≤ a * h + b * h ^ 2) : P = a ∧ H ≤ 2 * b := by
  have hP : P = a := by
    by_contra hne
    have h1 := h 1 one_pos
    have hd : 0 < |P - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
    set C := |H - 1| / 2 + |b| + 1 with hC
    have hC0 : 0 < C := by positivity
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h1
    set t := min (δ / 2) (|P - a| / (2 * C)) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht2 : t * C ≤ |P - a| / 2 := by
      have : t ≤ |P - a| / (2 * C) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have e1 : (P - a) * t ≤ t ^ 2 * C := by
      have := hball (y := t) (by simpa [abs_of_pos ht0] using ht1)
      have : (P - a) * t ≤ t ^ 2 * (b - (H - 1) / 2) := by linarith
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      linarith [le_abs_self b, neg_abs_le (H - 1)]
    have e2 : -((P - a) * t) ≤ t ^ 2 * C := by
      have := hball (y := -t) (by simpa [abs_of_pos ht0] using ht1)
      have : -((P - a) * t) ≤ t ^ 2 * (b - (H - 1) / 2) := by nlinarith
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      linarith [le_abs_self b, neg_abs_le (H - 1)]
    have : |P - a| * t ≤ t ^ 2 * C := by
      rw [← abs_of_pos ht0, ← abs_mul, abs_of_pos ht0]
      exact abs_le.mpr ⟨by linarith, e1⟩
    nlinarith
  refine ⟨hP, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h ε hε)
  have := hball (y := δ / 2) (by simp [abs_of_pos hδ]; linarith)
  subst hP
  have h2 : 0 < (δ / 2) ^ 2 := by positivity
  nlinarith

private theorem compare {u : E → ℝ → ℝ} {a T A M : ℝ} (haT : a ≤ T) (hM : 0 ≤ M)
    (husc : UpperSemicontinuousOn (fun p : E × ℝ => u p.1 p.2) (univ ×ˢ Icc a T))
    (hup : ∀ x, ∀ s ∈ Icc a T, u x s ≤ A) (hend : ∀ x, u x T ≤ 0)
    (hsub : ∀ x, ∀ s ∈ Ico a T, 0 < u x s → ∃ d, ‖d‖ ≤ M ∧ SubJet u x s d) (c : E) :
    u c a ≤ 0 := by
  by_contra! hp
  obtain ⟨N, hNe⟩ : ∃ N, N = (n : ℝ) + M ^ 2 + 1 := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNe]; positivity
  obtain ⟨ε, hεe⟩ : ∃ ε, ε = u c a / (2 * (1 + ‖c‖ ^ 2)) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεe]; positivity
  let g (s : ℝ) := ε * exp (-N * (s - a))
  have hg (s) : 0 < g s := by unfold g; positivity
  have hd (s) : HasDerivAt g (-N * g s) s := by
    refine ((((hasDerivAt_id' s).sub_const a).const_mul (-N)).exp.const_mul ε).congr_deriv ?_
    simp only [g]
    ring
  have hga : g a = ε := by simp [g]
  have hgc : Continuous g := by unfold g; fun_prop
  have hgm (r : ℝ) (hr : r ≤ T) : g T ≤ g r := by
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hε.le
    nlinarith
  clear_value g
  obtain ⟨w, hwe⟩ : ∃ w : E → ℝ → ℝ, ∀ x s, w x s = g s * (1 + ‖x‖ ^ 2) := ⟨_, fun _ _ => rfl⟩
  have hw (x s) : 0 < w x s := by rw [hwe]; exact mul_pos (hg s) (by positivity)
  let R := √(max A 0 / g T)
  let K := Metric.closedBall (0 : E) (max R ‖c‖) ×ˢ Icc a T
  have hk : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hc0 : (c, a) ∈ K := ⟨by simp [Metric.mem_closedBall], le_rfl, haT⟩
  have hwc : Continuous (fun p : E × ℝ => w p.1 p.2) := by simp_rw [hwe]; fun_prop
  have husc' : UpperSemicontinuousOn (fun p : E × ℝ => u p.1 p.2 + -w p.1 p.2) K :=
    (husc.mono (prod_mono_left (subset_univ _))).add
      hwc.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨⟨x, s⟩, hm, hmax⟩ := husc'.exists_isMaxOn ⟨_, hc0⟩ hk
  have hval : 0 < u x s - w x s := by
    have h := isMaxOn_iff.mp hmax _ hc0
    have h2 : w c a = u c a / 2 := by
      rw [hwe, hga, hεe]
      field_simp
    dsimp only at h
    linarith
  have hs : s ∈ Icc a T := hm.2
  have hsT : s < T := lt_of_le_of_ne hs.2 fun he => by
    subst he
    linarith [hend x, hw x s]
  have hall (y : E) (r : ℝ) (hr : r ∈ Icc a T) : u y r - w y r ≤ u x s - w x s := by
    by_cases hy : ‖y‖ ≤ max R ‖c‖
    · have h := isMaxOn_iff.mp hmax (y, r)
        (show (y, r) ∈ K from ⟨by simpa [Metric.mem_closedBall] using hy, hr⟩)
      dsimp only at h
      linarith
    push Not at hy
    have hRy : R < ‖y‖ := (le_max_left _ _).trans_lt hy
    have hgT : g T ≤ g r := hgm r hr.2
    have hfar : max A 0 < g T * ‖y‖ ^ 2 := by
      rw [mul_comm, ← div_lt_iff₀ (hg T)]
      exact (sqrt_lt' ((sqrt_nonneg _).trans_lt hRy)).mp hRy
    have : g T * ‖y‖ ^ 2 ≤ w y r := by
      rw [hwe]
      exact mul_le_mul hgT (by linarith) (sq_nonneg _) (hg r).le
    linarith [hup y r hr, le_max_left A 0]
  obtain ⟨d, hdM, ⟨e, P, H, r, hsp, htm, hop⟩⟩ := hsub x s ⟨hs.1, hsT⟩ (by linarith [hw x s])
  have hwx (i : Fin n) (h : ℝ) :
      w (x + h • e i) s = w x s + 2 * g s * ⟪x, e i⟫ * h + g s * h ^ 2 := by
    rw [hwe, hwe, norm_add_sq_real, inner_smul_right, norm_smul, e.norm_eq_one, mul_one,
      norm_eq_abs, sq_abs]
    ring
  have hPH (i : Fin n) : P i = 2 * g s * ⟪x, e i⟫ ∧ H i ≤ 2 * g s := by
    refine jet_eq fun ε hε => ?_
    filter_upwards [hsp i ε hε] with h hh
    have := hall (x + h • e i) s hs
    rw [hwx] at this
    linarith
  have hr : r ≤ -N * g s * (1 + ‖x‖ ^ 2) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hwd : HasDerivAt (fun t => w x (s + t)) (-N * g s * (1 + ‖x‖ ^ 2)) 0 := by
      have := (hd (s + 0)).comp_const_add s 0
      rw [add_zero] at this
      simp_rw [hwe]
      exact this.mul_const _
    have hsl := hwd.tendsto_slope_zero_right
    refine ge_of_tendsto (hsl.add_const ε) ?_
    filter_upwards [htm ε hε, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hsT))] with t ht ht0 htT
    have h0 : 0 < t := ht0
    have := hall x (s + t) ⟨by linarith [hs.1], by linarith [show t < T - s from htT]⟩
    rw [zero_add, add_zero, smul_eq_mul]
    have h3 : (r - ε) * t ≤ w x (s + t) - w x s := by linarith
    have h4 : r - ε ≤ t⁻¹ * (w x (s + t) - w x s) := by
      rw [inv_mul_eq_div, le_div_iff₀ h0]; exact h3
    linarith
  have hH : ∑ i, H i ≤ n * (2 * g s) :=
    (Finset.sum_le_sum fun i _ => (hPH i).2).trans (by simp)
  have hD : ∑ i, ⟪d, e i⟫ * P i = 2 * g s * ⟪d, x⟫ := by
    simp_rw [(hPH _).1]
    rw [← e.sum_inner_mul_inner d x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm x (e i)]; ring
  have hdx : 2 * ⟪d, x⟫ ≤ M ^ 2 + ‖x‖ ^ 2 := by
    have h1 := real_inner_le_norm d x
    nlinarith [norm_nonneg d, norm_nonneg x, sq_nonneg (‖d‖ - ‖x‖)]
  rw [hD] at hop
  have hgs := hg s
  have h5 : g s * (2 * ⟪d, x⟫) ≤ g s * (M ^ 2 + ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hdx hgs.le
  have h6 : 0 ≤ g s * ((n : ℝ) + M ^ 2) * ‖x‖ ^ 2 := by positivity
  have : N * g s * (1 + ‖x‖ ^ 2) = g s * (n + M ^ 2 + 1) + g s * ((n : ℝ) + M ^ 2) * ‖x‖ ^ 2 +
    g s * ‖x‖ ^ 2 := by rw [hNe]; ring
  nlinarith

end

/-! ### A second order upper bound for trace functions

Two symmetric matrices are compared through the orthogonal matrix `c` that relates their
eigenbases. The squares of its entries are doubly stochastic, so scalar inequalities between the
eigenvalues give inequalities between traces.
-/

section

open Real Set Filter Topology Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `c` is an orthogonal matrix relating two eigenbases, `D` is the difference of the two
matrices in the first basis. -/
private theorem spec_upper {c D : ι → ι → ℝ} {l β : ι → ℝ}
    (h1 : ∀ i k, ∑ j, c i j * c k j = if i = k then 1 else 0)
    (h2 : ∀ j k, ∑ i, c i j * c i k = if j = k then 1 else 0)
    (hD : ∀ i k, D i k = ∑ j, β j * c i j * c k j - if i = k then l i else 0)
    {f f' W : ℝ → ℝ} {ε C d : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i j, f (β j) ≤ f (l i) + f' (l i) * (β j - l i) +
      (W (l i) + W (β j)) / 2 * (β j - l i) ^ 2)
    (hW : ∀ i j, |W (β j) - W (l i)| ≤ ε + C * |β j - l i|)
    (hε : 0 ≤ ε) (hd : ∑ i, ∑ k, |D i k| ≤ d) :
    ∑ j, f (β j) ≤ ∑ i, f (l i) + ∑ i, f' (l i) * D i i + ∑ i, ∑ k, W (l i) * D i k ^ 2 +
      d ^ 2 * (Fintype.card ι * (ε + C * d)) / 2 := by
  classical
  have hc1 (i j) : |c i j| ≤ 1 := by
    have : c i j * c i j ≤ 1 := by
      have := h1 i i
      rw [ite_eq_left rfl] at this
      rw [← this]
      exact single_le_sum (f := fun j => c i j * c i j) (fun _ _ => mul_self_nonneg _) (mem_univ j)
    exact abs_le_one_iff_mul_self_le_one.mpr this
  have hsym (i k) : D i k = D k i := by
    rw [hD, hD]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · by_cases h : i = k
      · simp [h]
      · simp [h, Ne.symm h]
  -- the action of `D` on the second basis
  have hDc (i j) : ∑ k, D i k * c k j = c i j * (β j - l i) := by
    simp_rw [hD, sub_mul, sum_sub_distrib, sum_mul]
    rw [sum_comm]
    have : ∀ m, ∑ k, β m * c i m * c k m * c k j = if m = j then β m * c i m else 0 := by
      intro m
      have := h2 m j
      calc _ = β m * c i m * ∑ k, c k m * c k j := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [this]; split_ifs <;> simp
    simp_rw [this]
    simp
    ring
  have hpars (i) : ∑ j, c i j ^ 2 * (β j - l i) ^ 2 = ∑ k, D i k ^ 2 := by
    calc _ = ∑ j, (∑ k, D i k * c k j) * (∑ m, D i m * c m j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [hDc]; ring
      _ = ∑ j, ∑ k, ∑ m, D i k * D i m * (c k j * c m j) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_mul_sum]
          exact sum_congr rfl fun k _ => sum_congr rfl fun m _ => by ring
      _ = ∑ k, ∑ m, D i k * D i m * ∑ j, c k j * c m j := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun m _ => by rw [mul_sum]
      _ = _ := by
          refine sum_congr rfl fun k _ => ?_
          simp_rw [h1]
          simp [sq]
  have hdiag (i) : ∑ j, c i j ^ 2 * (β j - l i) = D i i := by
    rw [hD, ite_eq_left rfl]
    have := h1 i i
    rw [ite_eq_left rfl] at this
    calc _ = ∑ j, β j * c i j * c i j - l i * ∑ j, c i j * c i j := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [this, mul_one]
  have hrow (i) : ∑ j, c i j ^ 2 = 1 := by simpa [sq] using h1 i i
  have hcol (j) : ∑ i, c i j ^ 2 = 1 := by simpa [sq] using h2 j j
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  -- the remainder
  let R (k m : ι) : ℝ := ∑ j, (W (β j) - W (l k)) * c k j * c m j
  have hR (k m) : |R k m| ≤ Fintype.card ι * (ε + C * d) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _j : ι, (ε + C * d) := by
          refine sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h3 : |W (β j) - W (l k)| * |c k j| ≤ ε + C * d := by
            calc _ ≤ (ε + C * |β j - l k|) * |c k j| :=
                  mul_le_mul_of_nonneg_right (hW k j) (abs_nonneg _)
              _ = ε * |c k j| + C * |∑ m, D k m * c m j| := by rw [hDc, abs_mul]; ring
              _ ≤ ε * 1 + C * d := by
                  gcongr
                  · exact hc1 _ _
                  · refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hd)
                    refine (sum_le_sum fun m _ => ?_).trans
                      (single_le_sum (f := fun i => ∑ k, |D i k|) (fun _ _ => by positivity)
                        (mem_univ k))
                    rw [abs_mul]
                    exact mul_le_of_le_one_right (abs_nonneg _) (hc1 _ _)
              _ = _ := by ring
          exact (mul_le_of_le_one_right (by positivity) (hc1 m j)).trans h3
      _ = _ := by simp [mul_add]
  have hWR (k m) : ∑ j, W (β j) * (c k j * c m j) = (if k = m then W (l k) else 0) + R k m := by
    have : (if k = m then W (l k) else 0) = W (l k) * ∑ j, c k j * c m j := by
      rw [h1]; split_ifs <;> simp
    rw [this, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hS : ∑ i, ∑ j, W (β j) * (c i j ^ 2 * (β j - l i) ^ 2) ≤
      ∑ i, ∑ k, W (l i) * D i k ^ 2 + d ^ 2 * (Fintype.card ι * (ε + C * d)) := by
    have e1 (i) : ∑ j, W (β j) * (c i j ^ 2 * (β j - l i) ^ 2) =
        ∑ k, W (l k) * D i k ^ 2 + ∑ k, ∑ m, D i k * D i m * R k m := by
      calc _ = ∑ j, ∑ k, ∑ m, D i k * D i m * (W (β j) * (c k j * c m j)) := by
            refine sum_congr rfl fun j _ => ?_
            calc _ = W (β j) * ((∑ k, D i k * c k j) * (∑ m, D i m * c m j)) := by rw [hDc]; ring
              _ = _ := by
                rw [sum_mul_sum, mul_sum]
                refine sum_congr rfl fun k _ => ?_
                rw [mul_sum]
                exact sum_congr rfl fun m _ => by ring
        _ = ∑ k, ∑ m, D i k * D i m * ∑ j, W (β j) * (c k j * c m j) := by
            rw [sum_comm]
            refine sum_congr rfl fun k _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun m _ => by rw [mul_sum]
        _ = _ := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun k _ => ?_
            simp_rw [hWR, mul_add, sum_add_distrib]
            congr 1
            simp [sq]; ring
    simp_rw [e1, sum_add_distrib]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by rw [hsym]
    · have hB : 0 ≤ Fintype.card ι * (ε + C * d) := by positivity
      calc _ ≤ ∑ i, (∑ k, |D i k|) * (∑ m, |D i m|) * (Fintype.card ι * (ε + C * d)) := by
            refine sum_le_sum fun i _ => ?_
            rw [sum_mul_sum, sum_mul]
            refine sum_le_sum fun k _ => ?_
            rw [sum_mul]
            refine sum_le_sum fun m _ => ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hR k m) (by positivity)
        _ ≤ ∑ i, (∑ k, |D i k|) * d * (Fintype.card ι * (ε + C * d)) := by
            refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_trans ?_ hd) (by positivity)) hB
            exact single_le_sum (f := fun i => ∑ k, |D i k|) (fun _ _ => by positivity) (mem_univ i)
        _ = (∑ i, ∑ k, |D i k|) * d * (Fintype.card ι * (ε + C * d)) := by
            rw [sum_mul, sum_mul]
        _ ≤ _ := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hd0) hB
  calc ∑ j, f (β j) = ∑ i, ∑ j, c i j ^ 2 * f (β j) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← sum_mul, hcol, one_mul]
    _ ≤ ∑ i, ∑ j, c i j ^ 2 * (f (l i) + f' (l i) * (β j - l i) +
          (W (l i) + W (β j)) / 2 * (β j - l i) ^ 2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf i j) (sq_nonneg _)
    _ = ∑ i, (f (l i) + f' (l i) * D i i + W (l i) / 2 * ∑ k, D i k ^ 2) +
          (∑ i, ∑ j, W (β j) * (c i j ^ 2 * (β j - l i) ^ 2)) / 2 := by
        rw [sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← hpars, ← hdiag, mul_sum, mul_sum, sum_div]
        have : f (l i) = ∑ j, c i j ^ 2 * f (l i) := by rw [← sum_mul, hrow, one_mul]
        nth_rewrite 2 [this]
        rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
        simp_rw [sum_add_distrib]
        have : ∑ i, W (l i) / 2 * ∑ k, D i k ^ 2 = (∑ i, ∑ k, W (l i) * D i k ^ 2) / 2 := by
          rw [sum_div]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum]; ring
        rw [this]
        linarith

/-- A continuous function on a compact interval is Lipschitz up to an arbitrarily small error. -/
private lemma lip_up_to {W : ℝ → ℝ} (hW : Continuous W) (L : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L, |W y - W x| ≤ ε + C * |y - x| := by
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := L))
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hW.continuousOn
  have hu := hc.uniformContinuousOn_of_continuous hW.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have hM' : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨2 * max M 0 / δ, by positivity, fun x hx y hy => ?_⟩
  by_cases h : |y - x| < δ
  · have := hu y hy x hx (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at this
    have h2 : 0 ≤ 2 * max M 0 / δ * |y - x| := by positivity
    linarith
  · push Not at h
    have h1 := (hM x hx).trans (le_max_left M 0)
    have h2 := (hM y hy).trans (le_max_left M 0)
    rw [Real.norm_eq_abs] at h1 h2
    have h3 : |W y - W x| ≤ 2 * max M 0 := by
      calc _ ≤ |W y| + |W x| := abs_sub _ _
        _ ≤ _ := by linarith
    have h4 : 2 * max M 0 ≤ 2 * max M 0 / δ * |y - x| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    linarith

end

/-! ### The Poincaré inequality from the midpoint bound

The midpoint integral inequality for `exp (τ * ψ)`, `exp (-τ * ψ)` and `exp (a * ‖D‖ ^ 2)` gives
the Poincaré inequality with constant `1 / t` as `τ → 0`.
-/

section

open Real Set Filter Topology
open scoped RealInnerProductSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma sq_div_eq {r : ℝ} (hr : r ≠ 0) (τ x y : ℝ) : (τ * x - r * y) ^ 2 / r =
    τ ^ 2 / r * x ^ 2 + r * y ^ 2 - 2 * τ * (x * y) := by
  field_simp
  ring

private lemma two_add_sq_le (u : ℝ) : 2 + u ^ 2 ≤ exp u + exp (-u) := by
  have h := Real.add_one_le_exp (0 : ℝ)
  have hd (x : ℝ) :
      HasDerivAt (fun y => exp y + exp (-y) - y ^ 2) (exp x - exp (-x) - 2 * x) x := by
    refine (((Real.hasDerivAt_exp x).add ((hasDerivAt_neg x).exp)).sub
      (hasDerivAt_pow 2 x)).congr_deriv ?_
    push_cast; ring
  have hs (x : ℝ) (hx : 0 ≤ x) : 0 ≤ exp x - exp (-x) - 2 * x := by
    have := Real.self_le_sinh_iff.mpr hx
    rw [Real.sinh_eq] at this
    linarith
  have hm : MonotoneOn (fun y => exp y + exp (-y) - y ^ 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) (by fun_prop)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hd x).deriv]
    exact hs x (interior_subset hx)
  have h0 : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 ≤ exp x + exp (-x) := fun x hx => by
    have := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    norm_num at this
    linarith
  rcases le_total 0 u with hu | hu
  · exact h0 u hu
  · have := h0 (-u) (by linarith)
    rw [neg_neg] at this
    linarith [neg_sq u]

private theorem poincare_of_midpoint {ν : Measure E} [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t)
    (hν : MidpointBound ν t) {ψ : E → ℝ} {D : E → E} (hψ : Continuous ψ) (hD : Continuous D)
    {B C : ℝ} (hB : ∀ z, ‖D z‖ ≤ B)
    (hexp : ∀ z w, ψ (z + w) - ψ (z - w) ≤ 2 * ⟪D z, w⟫ + C * ‖w‖ ^ 2)
    (hi1 : Integrable ψ ν) (hi2 : Integrable (fun x => ψ x ^ 2) ν)
    (hie : ∀ τ : ℝ, Integrable (fun x => exp (τ * ψ x)) ν) :
    ∫ x, (ψ x - ∫ y, ψ y ∂ν) ^ 2 ∂ν ≤ (∫ x, ‖D x‖ ^ 2 ∂ν) / t := by
  set m := ∫ y, ψ y ∂ν with hm
  set N := ∫ x, ‖D x‖ ^ 2 ∂ν with hN
  set V := ∫ x, (ψ x - m) ^ 2 ∂ν with hV
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hDi : Integrable (fun x => ‖D x‖ ^ 2) ν :=
    (integrable_const (B ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)
  have hie' (τ : ℝ) : Integrable (fun x => exp (τ * (ψ x - m))) ν := by
    have := (hie τ).mul_const (exp (-(τ * m)))
    refine this.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← exp_add]; ring_nf
  have hVi : Integrable (fun x => (ψ x - m) ^ 2) ν := by
    have := (hi2.sub (hi1.const_mul (2 * m))).add (integrable_const (m ^ 2))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hi0 : Integrable (fun x => ψ x - m) ν := hi1.sub (integrable_const m)
  have hc0 : ∫ x, (ψ x - m) ∂ν = 0 := by
    rw [integral_sub hi1 (integrable_const _)]; simp [hm]
  have hge1 (τ : ℝ) : 1 ≤ ∫ x, exp (τ * (ψ x - m)) ∂ν := by
    have h : ∫ x, (τ * (ψ x - m) + 1) ∂ν ≤ ∫ x, exp (τ * (ψ x - m)) ∂ν :=
      integral_mono ((hi0.const_mul τ).add (integrable_const 1))
        (hie' τ) fun x => add_one_le_exp _
    rw [integral_add (hi0.const_mul τ) (integrable_const 1), integral_const_mul, hc0] at h
    simpa using h
  have hsum (τ : ℝ) : 2 + τ ^ 2 * V ≤ ∫ x, exp (τ * (ψ x - m)) ∂ν +
      ∫ x, exp (-τ * (ψ x - m)) ∂ν := by
    rw [← integral_add (hie' τ) (hie' (-τ)), hV, ← integral_const_mul]
    have : (2 : ℝ) = ∫ _x : E, (2 : ℝ) ∂ν := by simp
    nth_rewrite 1 [this]
    rw [← integral_add (integrable_const _) (hVi.const_mul _)]
    refine integral_mono ((integrable_const _).add (hVi.const_mul _))
      ((hie' τ).add (hie' (-τ))) fun x => ?_
    have h := two_add_sq_le (τ * (ψ x - m))
    dsimp only
    rw [neg_mul]
    linarith [mul_pow τ (ψ x - m) 2]
  -- the key inequality for small `τ`
  obtain ⟨α, hαe⟩ : ∃ α : ℝ → ℝ, ∀ τ, α τ = 1 / (2 * (t - C * τ)) := ⟨_, fun _ => rfl⟩
  have hαc : ContinuousAt α 0 := by
    rw [show α = fun τ => 1 / (2 * (t - C * τ)) from funext hαe]
    have h0 : (fun τ : ℝ => 2 * (t - C * τ)) 0 ≠ 0 := by simp [ht.ne']
    exact ContinuousAt.div continuousAt_const
      (by fun_prop : Continuous fun τ : ℝ => 2 * (t - C * τ)).continuousAt h0
  have key : ∀ᶠ τ in 𝓝[>] (0 : ℝ), V ≤ (α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4) *
      (2 + τ ^ 2 * (α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4)) := by
    have e1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), C * τ < t :=
      mem_nhdsWithin_of_mem_nhds ((continuous_const.mul continuous_id).continuousAt.eventually_lt
        continuousAt_const (by simpa using ht))
    have e2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ^ 2 * α τ * B ^ 2 < 1 := by
      have hc : ContinuousAt (fun τ : ℝ => τ ^ 2 * α τ * B ^ 2) 0 := by
        fun_prop
      exact mem_nhdsWithin_of_mem_nhds (hc.eventually_lt continuousAt_const (by simp))
    filter_upwards [e1, e2, self_mem_nhdsWithin] with τ h1 h2 h0
    have hτ : 0 < τ := h0
    have hp : 0 < t - C * τ := by linarith
    have hα : 0 < α τ := by rw [hαe]; positivity
    set a := τ ^ 2 * α τ with ha
    have ha0 : 0 < a := by positivity
    have hexpc : Continuous fun x => exp (a * ‖D x‖ ^ 2) := by fun_prop
    have hhi : Integrable (fun x => exp (a * ‖D x‖ ^ 2)) ν :=
      (integrable_const (exp (a * B ^ 2))).mono' hexpc.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) ha0.le))
    have hmid := hν (fun x => exp (τ * (ψ x - m))) (fun x => exp (-τ * (ψ x - m)))
      (fun x => exp (a * ‖D x‖ ^ 2)) (by fun_prop) (by fun_prop) hexpc
      (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
      (hie' τ) (hie' (-τ)) hhi (fun x y => by
        rw [← exp_add, ← exp_nat_mul, ← exp_add]
        apply exp_le_exp.mpr
        set z := (1 / 2 : ℝ) • (x + y) with hz
        set w := (1 / 2 : ℝ) • (x - y) with hw
        have hx : x = z + w := by
          rw [hz, hw, ← smul_add, show x + y + (x - y) = (2 : ℝ) • x by rw [two_smul]; abel,
            smul_smul]
          norm_num
        have hy : y = z - w := by
          rw [hz, hw, ← smul_sub, show x + y - (x - y) = (2 : ℝ) • y by rw [two_smul]; abel,
            smul_smul]
          norm_num
        have hxy : ‖x - y‖ ^ 2 = 4 * ‖w‖ ^ 2 := by
          rw [hw, norm_smul, mul_pow]; norm_num; ring
        have h3 := hexp z w
        rw [← hx, ← hy] at h3
        rw [hxy]
        have h4 : ⟪D z, w⟫ ≤ ‖D z‖ * ‖w‖ := real_inner_le_norm _ _
        have h5 : τ * (ψ x - ψ y) ≤ τ * (2 * (‖D z‖ * ‖w‖) + C * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hτ.le
        have h6 : 2 * τ * (‖D z‖ * ‖w‖) ≤ 2 * a * ‖D z‖ ^ 2 + (t - C * τ) * ‖w‖ ^ 2 := by
          have e : 2 * a = τ ^ 2 / (t - C * τ) := by
            rw [ha, hαe]; field_simp
          rw [e]
          have : 0 ≤ (τ * ‖D z‖ - (t - C * τ) * ‖w‖) ^ 2 / (t - C * τ) := by positivity
          have e' : (τ * ‖D z‖ - (t - C * τ) * ‖w‖) ^ 2 / (t - C * τ) =
              τ ^ 2 / (t - C * τ) * ‖D z‖ ^ 2 + (t - C * τ) * ‖w‖ ^ 2 -
                2 * τ * (‖D z‖ * ‖w‖) := sq_div_eq hp.ne' _ _ _
          linarith
        push_cast
        linarith)
    have hrhs : ∫ x, exp (a * ‖D x‖ ^ 2) ∂ν ≤ 1 + a * N + a ^ 2 * B ^ 4 := by
      have : ∫ x, exp (a * ‖D x‖ ^ 2) ∂ν ≤ ∫ x, (1 + a * ‖D x‖ ^ 2 + a ^ 2 * B ^ 4) ∂ν := by
        refine integral_mono hhi (((integrable_const _).add (hDi.const_mul a)).add
          (integrable_const _)) fun x => ?_
        have hx2 : ‖D x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
        have hle : a * ‖D x‖ ^ 2 ≤ a * B ^ 2 := mul_le_mul_of_nonneg_left hx2 ha0.le
        have h := abs_exp_sub_one_sub_id_le (x := a * ‖D x‖ ^ 2)
          (by rw [abs_of_nonneg (by positivity)]; exact hle.trans h2.le)
        have h' := (abs_le.mp h).2
        have h'' : (a * ‖D x‖ ^ 2) ^ 2 ≤ (a * B ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
        dsimp only
        nlinarith
      have hi3 : Integrable (fun x => 1 + a * ‖D x‖ ^ 2) ν :=
        (integrable_const _).add (hDi.const_mul a)
      rw [integral_add hi3 (integrable_const _),
        integral_add (integrable_const _) (hDi.const_mul a), integral_const_mul] at this
      simpa using this
    have hN0 : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
    have hpos : 0 ≤ ∫ x, exp (a * ‖D x‖ ^ 2) ∂ν := integral_nonneg fun _ => (exp_pos _).le
    have hlhs : 1 + τ ^ 2 * V ≤ (∫ x, exp (τ * (ψ x - m)) ∂ν) * ∫ x, exp (-τ * (ψ x - m)) ∂ν := by
      nlinarith [hge1 τ, hge1 (-τ), hsum τ]
    have h7 : 1 + τ ^ 2 * V ≤ (1 + a * N + a ^ 2 * B ^ 4) ^ 2 :=
      hlhs.trans (hmid.trans (pow_le_pow_left₀ hpos hrhs 2))
    have h8 : τ ^ 2 * V ≤ τ ^ 2 * ((α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4) *
        (2 + τ ^ 2 * (α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4))) := by
      have : (1 + a * N + a ^ 2 * B ^ 4) ^ 2 - 1 = τ ^ 2 * ((α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4) *
        (2 + τ ^ 2 * (α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4))) := by rw [ha]; ring
      linarith
    exact le_of_mul_le_mul_left h8 (by positivity)
  have hlim : Tendsto (fun τ => (α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4) *
      (2 + τ ^ 2 * (α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4))) (𝓝[>] 0) (𝓝 (N / t)) := by
    have : ContinuousAt (fun τ => (α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4) *
      (2 + τ ^ 2 * (α τ * N + τ ^ 2 * α τ ^ 2 * B ^ 4))) 0 := by fun_prop
    have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert h using 2
    rw [hαe]
    simp only [mul_zero, sub_zero]
    field_simp
    ring
  exact ge_of_tendsto hlim key

end

/-! ### Derivatives of the moments of the Gaussian tilts

`mn μ f c s` is the mean of `f` under the tilt of `μ` by `exp (⟪c, x⟫ - s * ‖x‖ ^ 2 / 2)`. For a
compactly supported `μ` we compute its expansion to second order along lines in `c` and its
derivative in `s`.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- second order expansion at `0`. -/
private def J2 (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ h : ℝ in 𝓝 0, |F h - F 0 - a * h - b * h ^ 2 / 2| ≤ ε * h ^ 2

private lemma J2.of_deriv {F F' : ℝ → ℝ} {b : ℝ} (hF : ∀ h, HasDerivAt F (F' h) h)
    (hF' : HasDerivAt F' b 0) : J2 F (F' 0) b := by
  intro ε hε
  have h1 := (hasDerivAt_iff_isLittleO.mp hF').def hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h1
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh => ?_⟩
  let g (x : ℝ) := F x - F' 0 * x - b * x ^ 2 / 2
  have hg (x) : HasDerivAt g (F' x - F' 0 - b * x) x := by
    refine (((hF x).sub ((hasDerivAt_id' x).const_mul (F' 0))).sub
      (((hasDerivAt_pow 2 x).const_mul b).div_const 2)).congr_deriv ?_
    push_cast; ring
  have hb : ∀ x ∈ Metric.closedBall (0 : ℝ) |h|, ‖F' x - F' 0 - b * x‖ ≤ ε * |h| := by
    intro x hx
    have hx' : |x| ≤ |h| := by simpa [Metric.mem_closedBall] using hx
    have := hball (y := x) (by
      rw [Real.dist_eq, sub_zero] at hh ⊢; linarith)
    simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs, mul_comm b x]
    exact this.trans (mul_le_mul_of_nonneg_left hx' hε.le)
  have := (convex_closedBall (0 : ℝ) |h|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hg x).hasDerivWithinAt) hb
    (Metric.mem_closedBall_self (abs_nonneg h)) (show h ∈ Metric.closedBall (0 : ℝ) |h| by simp)
  simp only [g, sub_zero, Real.norm_eq_abs] at this
  calc _ = |F h - F' 0 * h - b * h ^ 2 / 2 - (F 0 - F' 0 * 0 - b * 0 ^ 2 / 2)| := by
        congr 1; ring
    _ ≤ _ := this
    _ = ε * h ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ}
  {f g : EuclideanSpace ℝ (Fin n) → ℝ}

/-- mean of `f` under the tilt. -/
private noncomputable def mn (μ : Measure E) (f : E → ℝ) (c : E) (s : ℝ) : ℝ :=
  ∫ x, f x ∂μ.tilted (shellTilt c s)

/-- unnormalized moments -/
private noncomputable def rawM (μ : Measure E) (f : E → ℝ) (c : E) (s : ℝ) : ℝ :=
  ∫ x, exp (shellTilt c s x) * f x ∂μ

private lemma mn_eq (μ : Measure E) (f : E → ℝ) (c : E) (s : ℝ) :
    mn μ f c s = rawM μ f c s / rawM μ (fun _ => 1) c s := by
  simp only [mn, rawM, integral_tilted, smul_eq_mul, mul_one, div_mul_eq_mul_div, integral_div]

section
variable [IsFiniteMeasure μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
include ha

private lemma cint (hf : Continuous f) : Integrable f μ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) (isCompact_closedBall 0 R)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ha] at hi

private lemma rawM_cont (hf : Continuous f) : Continuous (fun p : E × ℝ => rawM μ f p.1 p.2) := by
  have h := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun p : E × ℝ => fun x => exp (shellTilt p.1 p.2 x) * f x)
    (by unfold Function.uncurry shellTilt; fun_prop) (isCompact_closedBall (0 : E) R)
  rwa [Measure.restrict_eq_self_of_ae_mem ha] at h

/-- differentiate an integral of exponentials `exp (P x + r Q x) f x` in `r`. -/
private lemma exp_deriv {P Q : E → ℝ} (hP : Continuous P) (hQ : Continuous Q) (hf : Continuous f)
    (r : ℝ) :
    HasDerivAt (fun r => ∫ x, exp (P x + r * Q x) * f x ∂μ)
      (∫ x, exp (P x + r * Q x) * (Q x * f x) ∂μ) r := by
  have hG : Continuous fun p : ℝ × E => exp (P p.2 + p.1 * Q p.2) * (Q p.2 * f p.2) := by fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_closedBall r 1).prod (isCompact_closedBall (0 : E) R)
    ).exists_bound_of_continuousOn hG.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => M)
    (Metric.closedBall_mem_nhds r one_pos)
    (F' := fun r x => exp (P x + r * Q x) * (Q x * f x))
    (Eventually.of_forall fun r => (by fun_prop : Continuous _).aestronglyMeasurable)
    (cint ha (by fun_prop)) (by fun_prop : Continuous _).aestronglyMeasurable ?_
    (integrable_const M) (ae_of_all _ fun x t _ => ?_)).2
  · filter_upwards [ha] with x hx using fun t ht => hM (t, x) ⟨ht, hx⟩
  · convert ((((hasDerivAt_id' t).mul_const (Q x)).const_add (P x)).exp.mul_const (f x)) using 1
    ring

private lemma rawM_line (hf : Continuous f) (c v : E) (s h : ℝ) :
    HasDerivAt (fun h => rawM μ f (c + h • v) s)
      (rawM μ (fun x => ⟪v, x⟫ * f x) (c + h • v) s) h := by
  have he (r : ℝ) (x : E) : shellTilt (c + r • v) s x = shellTilt c s x + r * ⟪v, x⟫ := by
    simp only [shellTilt, inner_add_left, inner_smul_left, conj_trivial]; ring
  simp only [rawM, he]
  exact exp_deriv ha (by unfold shellTilt; fun_prop) (by fun_prop) hf h

private lemma rawM_time (hf : Continuous f) (c : E) (s : ℝ) :
    HasDerivAt (fun r => rawM μ f c r) (rawM μ (fun x => -(‖x‖ ^ 2 / 2) * f x) c s) s := by
  have he (r : ℝ) (x : E) : shellTilt c r x = ⟪c, x⟫ + r * -(‖x‖ ^ 2 / 2) := by
    simp only [shellTilt]; ring
  simp only [rawM, he]
  exact exp_deriv ha (by fun_prop) (by fun_prop) hf s

variable [NeZero μ]

private lemma rawM_pos (c : E) (s : ℝ) : 0 < rawM μ (fun _ => 1) c s := by
  simp only [rawM, mul_one]
  exact integral_exp_pos (cint ha (by unfold shellTilt; fun_prop))

private lemma mn_cont (hf : Continuous f) : Continuous (fun p : E × ℝ => mn μ f p.1 p.2) := by
  simp only [mn_eq]
  exact (rawM_cont ha hf).div (rawM_cont ha continuous_const) fun p => (rawM_pos ha _ _).ne'

private lemma tprob (c : E) (s : ℝ) : IsProbabilityMeasure (μ.tilted (shellTilt c s)) :=
  isProbabilityMeasure_tilted (cint ha (by unfold shellTilt; fun_prop))

omit [IsFiniteMeasure μ] [NeZero μ] in
private lemma tae (c : E) (s : ℝ) : ∀ᵐ x ∂μ.tilted (shellTilt c s), x ∈ Metric.closedBall 0 R :=
  ha.filter_mono (tilted_absolutelyContinuous μ _).ae_le

private lemma tint (hf : Continuous f) (c : E) (s : ℝ) : Integrable f
    (μ.tilted (shellTilt c s)) := by
  have := tprob ha c s
  exact cint (tae ha c s) hf

private lemma mn_line (hf : Continuous f) (c v : E) (s h : ℝ) :
    HasDerivAt (fun h => mn μ f (c + h • v) s) (mn μ (fun x => ⟪v, x⟫ * f x) (c + h • v) s -
      mn μ f (c + h • v) s * mn μ (fun x => ⟪v, x⟫) (c + h • v) s) h := by
  simp only [mn_eq]
  have hp := (rawM_pos ha (c + h • v) s).ne'
  refine ((rawM_line ha hf c v s h).div (rawM_line ha continuous_const c v s h) hp).congr_deriv ?_
  simp only [mul_one]
  field_simp

private lemma mn_time (hf : Continuous f) (c : E) (s : ℝ) :
    HasDerivAt (fun r => mn μ f c r)
      (-(mn μ (fun x => ‖x‖ ^ 2 * f x) c s - mn μ f c s * mn μ (fun x => ‖x‖ ^ 2) c s) / 2) s := by
  simp only [mn_eq]
  have hp := (rawM_pos ha c s).ne'
  refine ((rawM_time ha hf c s).div (rawM_time ha continuous_const c s) hp).congr_deriv ?_
  have e (g : E → ℝ) : rawM μ (fun x => -(‖x‖ ^ 2 / 2) * g x) c s =
      -(rawM μ (fun x => ‖x‖ ^ 2 * g x) c s) / 2 := by
    simp only [rawM]
    rw [← integral_neg, ← integral_div]
    congr 1; ext x; ring
  rw [e, e]
  simp only [mul_one]
  field_simp
  ring

/-- expansion of a mean along a line, with a centred linear function -/
private lemma mn_J2 (hf : Continuous f) (c v : E) (s : ℝ) {y : E → ℝ} {a : ℝ}
    (hy : ∀ x, y x = ⟪v, x⟫ - a) (hy0 : mn μ y c s = 0) :
    J2 (fun h => mn μ f (c + h • v) s) (mn μ (fun x => y x * f x) c s)
      (mn μ (fun x => y x ^ 2 * f x) c s - mn μ f c s * mn μ (fun x => y x ^ 2) c s) := by
  have hyc : Continuous y := by
    rw [show y = fun x => ⟪v, x⟫ - a from funext hy]; fun_prop
  -- the derivative formula with the centred linear function
  have hd {f : E → ℝ} (hf : Continuous f) (h : ℝ) :
      HasDerivAt (fun h => mn μ f (c + h • v) s) (mn μ (fun x => y x * f x) (c + h • v) s -
        mn μ f (c + h • v) s * mn μ y (c + h • v) s) h := by
    refine (mn_line ha hf c v s h).congr_deriv ?_
    have := tprob ha (c + h • v) s
    have e1 : mn μ (fun x => y x * f x) (c + h • v) s =
        mn μ (fun x => ⟪v, x⟫ * f x) (c + h • v) s - a * mn μ f (c + h • v) s := by
      simp only [mn, hy, sub_mul]
      rw [integral_sub (tint ha (by fun_prop) _ _) (tint ha (by fun_prop) _ _), integral_const_mul]
    have e2 : mn μ y (c + h • v) s = mn μ (fun x => ⟪v, x⟫) (c + h • v) s - a := by
      simp only [mn, hy]
      rw [integral_sub (tint ha (by fun_prop) _ _) (integrable_const _)]
      simp
    rw [e1, e2]; ring
  have hyf : Continuous fun x => y x * f x := hyc.mul hf
  have h2 := (hd hyf 0).sub ((hd hf 0).mul (hd hyc 0))
  have := J2.of_deriv (hd hf) h2
  simp only [zero_smul, add_zero, hy0, mul_zero, sub_zero, zero_add] at this
  convert this using 1
  have e (F G : E → ℝ) (h : ∀ x, F x = G x) : mn μ F c s = mn μ G c s := by
    rw [funext h]
  rw [e (fun x => y x ^ 2 * f x) (fun x => y x * (y x * f x)) fun x => by ring,
    e (fun x => y x ^ 2) (fun x => y x * y x) fun x => by ring]

/-- expansion of a covariance along a line; all functions are centred at the base point -/
private lemma cov_J2 (hf : Continuous f) (hg : Continuous g) (c v : E) (s : ℝ) {y : E → ℝ} {a : ℝ}
    (hy : ∀ x, y x = ⟪v, x⟫ - a) (hy0 : mn μ y c s = 0) (hf0 : mn μ f c s = 0)
    (hg0 : mn μ g c s = 0) :
    J2 (fun h => mn μ (fun x => f x * g x) (c + h • v) s -
        mn μ f (c + h • v) s * mn μ g (c + h • v) s)
      (mn μ (fun x => y x * (f x * g x)) c s)
      (mn μ (fun x => y x ^ 2 * (f x * g x)) c s -
        mn μ (fun x => f x * g x) c s * mn μ (fun x => y x ^ 2) c s -
        2 * (mn μ (fun x => y x * f x) c s * mn μ (fun x => y x * g x) c s)) := by
  have hyc : Continuous y := by
    rw [show y = fun x => ⟪v, x⟫ - a from funext hy]; fun_prop
  have hd {f : E → ℝ} (hf : Continuous f) (h : ℝ) :
      HasDerivAt (fun h => mn μ f (c + h • v) s) (mn μ (fun x => y x * f x) (c + h • v) s -
        mn μ f (c + h • v) s * mn μ y (c + h • v) s) h := by
    refine (mn_line ha hf c v s h).congr_deriv ?_
    have := tprob ha (c + h • v) s
    have e1 : mn μ (fun x => y x * f x) (c + h • v) s =
        mn μ (fun x => ⟪v, x⟫ * f x) (c + h • v) s - a * mn μ f (c + h • v) s := by
      simp only [mn, hy, sub_mul]
      rw [integral_sub (tint ha (by fun_prop) _ _) (tint ha (by fun_prop) _ _), integral_const_mul]
    have e2 : mn μ y (c + h • v) s = mn μ (fun x => ⟪v, x⟫) (c + h • v) s - a := by
      simp only [mn, hy]
      rw [integral_sub (tint ha (by fun_prop) _ _) (integrable_const _)]
      simp
    rw [e1, e2]; ring
  have hfg : Continuous fun x => f x * g x := hf.mul hg
  have hyf : Continuous fun x => y x * f x := hyc.mul hf
  have hyg : Continuous fun x => y x * g x := hyc.mul hg
  have h1 (h : ℝ) := (hd hfg h).sub ((hd hf h).mul (hd hg h))
  have h2 := ((hd (hyc.mul hfg) 0).sub ((hd hfg 0).mul (hd hyc 0))).sub
    ((((hd hyf 0).sub ((hd hf 0).mul (hd hyc 0))).mul (hd hg 0)).add
      ((hd hf 0).mul ((hd hyg 0).sub ((hd hg 0).mul (hd hyc 0)))))
  have := J2.of_deriv h1 h2
  simp only [Pi.mul_apply, Pi.sub_apply, zero_smul, add_zero, hy0, hf0, hg0,
    mul_zero, zero_mul, sub_zero, add_zero, zero_add] at this
  convert this using 1
  have e (F G : E → ℝ) (h : ∀ x, F x = G x) : mn μ F c s = mn μ G c s := by
    rw [funext h]
  rw [e (fun x => y x ^ 2 * (f x * g x)) (fun x => y x * (y x * (f x * g x))) fun x => by ring,
    e (fun x => y x ^ 2) (fun x => y x * y x) fun x => by ring]
  ring

private lemma cov_time (hf : Continuous f) (hg : Continuous g) (c : E) (s : ℝ)
    (hf0 : mn μ f c s = 0)
    (hg0 : mn μ g c s = 0) :
    HasDerivAt (fun r => mn μ (fun x => f x * g x) c r - mn μ f c r * mn μ g c r)
      (-(mn μ (fun x => ‖x‖ ^ 2 * (f x * g x)) c s -
        mn μ (fun x => f x * g x) c s * mn μ (fun x => ‖x‖ ^ 2) c s) / 2) s := by
  refine ((mn_time ha (f := fun x => f x * g x) (hf.mul hg) c s).sub ((mn_time ha hf c s).mul
    (mn_time ha hg c s))).congr_deriv ?_
  simp only [hf0, hg0]
  ring

/-- The heat equation satisfied by the means, summed over an orthonormal basis. -/
private lemma mn_sq_expand (hf : Continuous f) (c : E) (s : ℝ) (u : OrthonormalBasis (Fin n) ℝ E)
    {y : Fin n → E → ℝ} {a : Fin n → ℝ} (hy : ∀ i x, y i x = ⟪u i, x⟫ - a i)
    (hy0 : ∀ i, mn μ (y i) c s = 0) :
    -(mn μ (fun x => ‖x‖ ^ 2 * f x) c s - mn μ f c s * mn μ (fun x => ‖x‖ ^ 2) c s) / 2 +
      (∑ i, (mn μ (fun x => y i x ^ 2 * f x) c s -
        mn μ f c s * mn μ (fun x => y i x ^ 2) c s)) / 2 +
      ∑ i, a i * mn μ (fun x => y i x * f x) c s = 0 := by
  have := tprob ha c s
  have hyc (i) : Continuous (y i) := by
    rw [show y i = fun x => ⟪u i, x⟫ - a i from funext (hy i)]; fun_prop
  have hn (x : E) : ‖x‖ ^ 2 = ∑ i, (y i x ^ 2 + 2 * a i * y i x + a i ^ 2) := by
    rw [← u.sum_sq_norm_inner_right x]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, hy]; ring
  have key {f : E → ℝ} (hf : Continuous f) : mn μ (fun x => ‖x‖ ^ 2 * f x) c s =
      ∑ i, (mn μ (fun x => y i x ^ 2 * f x) c s + 2 * a i * mn μ (fun x => y i x * f x) c s +
        a i ^ 2 * mn μ f c s) := by
    simp only [mn, hn, Finset.sum_mul, add_mul]
    rw [integral_finsetSum _ fun i _ => tint ha (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (tint ha (by fun_prop) _ _) (tint ha (by fun_prop) _ _),
      integral_add (tint ha (by fun_prop) _ _) (tint ha (by fun_prop) _ _), integral_const_mul]
    congr 2
    rw [← integral_const_mul]
    congr 1; ext x; ring
  have k1 := key hf
  have k2 := key (f := fun _ => 1) continuous_const
  simp only [mul_one] at k2
  have h1 : mn μ (fun _ => 1) c s = 1 := by simp [mn]
  simp only [h1, hy0] at k2
  rw [k1, k2]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => by ring

end

end

/-! ### Weighted integration by parts and Bochner's inequality

For a smooth positive density `ρ` the function `KU ρ U` is `ρ` times the weighted Laplacian of
`U`.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- the `i`-th partial derivative -/
private noncomputable def pd (i : Fin n) (F : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ F x (EuclideanSpace.single i 1)

/-- smooth test functions -/
private def TF (U : EuclideanSpace ℝ (Fin n) → ℝ) : Prop := ContDiff ℝ ∞ U ∧ HasCompactSupport U

variable {F G U W ρ : EuclideanSpace ℝ (Fin n) → ℝ} {i j : Fin n}

private lemma sdiff (hF : ContDiff ℝ ∞ F) : Differentiable ℝ F := hF.differentiable (by simp)

private lemma pd_smooth (hF : ContDiff ℝ ∞ F) (i : Fin n) : ContDiff ℝ ∞ (pd i F) :=
  (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma TF.pd (hU : TF U) (i : Fin n) : TF (pd i U) :=
  ⟨pd_smooth hU.1 i, hU.2.fderiv_apply (𝕜 := ℝ) _⟩

private lemma TF.mul_left (hU : TF U) (hF : ContDiff ℝ ∞ F) : TF (fun x => F x * U x) :=
  ⟨hF.mul hU.1, hU.2.mul_left⟩

private lemma TF.add (hU : TF U) (hW : TF W) : TF (fun x => U x + W x) :=
  ⟨hU.1.add hW.1, hU.2.add hW.2⟩

private lemma TF.zero : TF (fun _ : E => (0 : ℝ)) := ⟨contDiff_const, HasCompactSupport.zero⟩

private lemma TF.sum {ι : Type*} (s : Finset ι) {U : ι → E → ℝ} (h : ∀ i, TF (U i)) :
    TF (fun x => ∑ i ∈ s, U i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TF.zero
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

private lemma TF.int (hU : TF U) : Integrable U :=
  hU.1.continuous.integrable_of_hasCompactSupport hU.2

private lemma pd_mul (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (i : Fin n) (x : E) :
    pd i (fun y => F y * G y) x = pd i F x * G x + F x * pd i G x := by
  unfold pd
  rw [fderiv_fun_mul (sdiff hF x) (sdiff hG x)]
  simp; ring

private lemma pd_add (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (i : Fin n) (x : E) :
    pd i (fun y => F y + G y) x = pd i F x + pd i G x := by
  unfold pd
  rw [fderiv_fun_add (sdiff hF x) (sdiff hG x)]
  simp

private lemma pd_sum {ι : Type*} (s : Finset ι) {F : ι → E → ℝ} (h : ∀ i, ContDiff ℝ ∞ (F i))
    (i : Fin n)
    (x : E) : pd i (fun y => ∑ j ∈ s, F j y) x = ∑ j ∈ s, pd i (F j) x := by
  unfold pd
  rw [fderiv_fun_sum fun j _ => sdiff (h j) x]
  simp

private lemma pd_comm (hF : ContDiff ℝ ∞ F) (i j : Fin n) (x : E) : pd i (pd j F) x = pd j
    (pd i F) x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have e (a b : Fin n) : pd a (pd b F) x =
      fderiv ℝ (fderiv ℝ F) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    change fderiv ℝ (fun y => fderiv ℝ F y (EuclideanSpace.single b 1)) x _ = _
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _

/-- integration by parts -/
private lemma ibp (hF : ContDiff ℝ ∞ F) (hU : TF U) (i : Fin n) :
    ∫ x, F x * pd i U x = -∫ x, pd i F x * U x :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hU.mul_left (pd_smooth hF i)).int) (((hU.pd i).mul_left hF).int) ((hU.mul_left hF).int)
    (fun x _ => sdiff hF x) (fun x _ => sdiff hU.1 x)

/-- `ρ L U`, the weighted Laplacian multiplied by the density. -/
private noncomputable def KU (ρ U : E → ℝ) (x : E) : ℝ := ∑ i, pd i (fun y => ρ y * pd i U y) x

private lemma TF.KU (hρ : ContDiff ℝ ∞ ρ) (hU : TF U) : TF (KU ρ U) :=
  TF.sum _ fun i => ((hU.pd i).mul_left hρ).pd i

private lemma int_mul_KU (hρ : ContDiff ℝ ∞ ρ) (hF : ContDiff ℝ ∞ F) (hU : TF U) :
    ∫ x, F x * KU ρ U x = -∫ x, (∑ i, pd i F x * pd i U x) * ρ x := by
  have h (i) := (hU.pd i).mul_left hρ
  simp only [KU, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => (((h i).pd i).mul_left hF).int,
    integral_finsetSum _ fun i _ => (by
      have := ((h i).mul_left (pd_smooth hF i)).int
      refine this.congr (ae_of_all _ fun x => ?_)
      dsimp only; ring), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ibp hF (h i) i]
  congr 2; ext x; ring

private lemma KU_eq (hρ : ContDiff ℝ ∞ ρ) (hU : ContDiff ℝ ∞ U) (x : E) :
    KU ρ U x = ρ x * ∑ i, pd i (pd i U) x + ∑ i, pd i ρ x * pd i U x := by
  simp only [KU, pd_mul hρ (pd_smooth hU _), Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- Bochner's inequality for the weighted Laplacian. -/
private theorem bochner (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ x, 0 < ρ x) {s : ℝ}
    (hlc : ∀ x, ∀ b : Fin n → ℝ, ∑ i, ∑ j, pd i (fun y => pd j ρ y / ρ y) x * (b i * b j) ≤
      -s * ∑ i, b i ^ 2) (hU : TF U) :
    (∑ i, ∑ j, ∫ x, pd j (pd i U) x ^ 2 * ρ x) + s * ∑ i, ∫ x, pd i U x ^ 2 * ρ x ≤
      ∫ x, (KU ρ U x / ρ x) ^ 2 * ρ x := by
  let θ (j : Fin n) (y : E) := pd j ρ y / ρ y
  have hθ (j) : ContDiff ℝ ∞ (θ j) := (pd_smooth hρ j).div hρ fun x => (hpos x).ne'
  have hinv : ContDiff ℝ ∞ fun x => KU ρ U x / ρ x :=
    (hU.KU hρ).1.div hρ fun x => (hpos x).ne'
  have hL (V : E → ℝ) (hV : ContDiff ℝ ∞ V) : (fun x => KU ρ V x / ρ x) =
      fun x => ∑ i, pd i (pd i V) x + ∑ j, θ j x * pd j V x := by
    ext x
    rw [KU_eq hρ hV, add_div, mul_div_cancel_left₀ _ (hpos x).ne', Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [θ]; ring
  have hsm (V : E → ℝ) (hV : ContDiff ℝ ∞ V) (a : Fin n) :
      ContDiff ℝ ∞ fun x => ∑ i, pd i (pd i V) x :=
    ContDiff.sum fun i _ => pd_smooth (pd_smooth hV i) i
  have hsm2 (V : E → ℝ) (hV : ContDiff ℝ ∞ V) (j : Fin n) :
      ContDiff ℝ ∞ fun x => θ j x * pd j V x := (hθ j).mul (pd_smooth hV j)
  -- commutation
  have hcomm (a : Fin n) (x : E) : pd a (fun x => KU ρ U x / ρ x) x =
      KU ρ (pd a U) x / ρ x + ∑ j, pd a (θ j) x * pd j U x := by
    rw [hL U hU.1, congrFun (hL (pd a U) (pd_smooth hU.1 a)) x,
      pd_add (ContDiff.sum fun i _ => pd_smooth (pd_smooth hU.1 i) i)
        (ContDiff.sum fun j _ => hsm2 U hU.1 j),
      pd_sum _ fun i => pd_smooth (pd_smooth hU.1 i) i, pd_sum _ fun j => hsm2 U hU.1 j]
    simp only [pd_mul (hθ _) (pd_smooth hU.1 _), Finset.sum_add_distrib]
    have e1 : ∑ i, pd a (pd i (pd i U)) x = ∑ i, pd i (pd i (pd a U)) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pd_comm (pd_smooth hU.1 i) a i, show pd a (pd i U) = pd i (pd a U) from
        funext fun y => pd_comm hU.1 a i y]
    have e2 : ∑ j, θ j x * pd a (pd j U) x = ∑ j, θ j x * pd j (pd a U) x :=
      Finset.sum_congr rfl fun j _ => by rw [pd_comm hU.1 a j]
    rw [e1, e2]; ring
  have hint1 (i j : Fin n) : Integrable fun x => pd j (pd i U) x ^ 2 * ρ x := by
    refine ((((hU.pd i).pd j).mul_left (((hU.pd i).pd j).1.mul hρ))).int.congr
      (ae_of_all _ fun x => ?_)
    dsimp only; ring
  have hint2 (i : Fin n) : Integrable fun x => pd i U x ^ 2 * ρ x := by
    refine ((hU.pd i).mul_left ((hU.pd i).1.mul hρ)).int.congr (ae_of_all _ fun x => ?_)
    dsimp only; ring
  have hint3 (i j : Fin n) : Integrable fun x => pd i (θ j) x * (pd i U x * pd j U x) * ρ x := by
    refine ((hU.pd i).mul_left (((pd_smooth (hθ j) i).mul (hU.pd j).1).mul hρ)).int.congr
      (ae_of_all _ fun x => ?_)
    dsimp only; ring
  have e0 : ∫ x, (KU ρ U x / ρ x) ^ 2 * ρ x = ∫ x, (KU ρ U x / ρ x) * KU ρ U x := by
    congr 1; ext x
    have := (hpos x).ne'
    field_simp
  have e1 (i : Fin n) : -∫ x, (KU ρ (pd i U) x / ρ x) * pd i U x * ρ x =
      ∑ j, ∫ x, pd j (pd i U) x ^ 2 * ρ x := by
    have : ∫ x, (KU ρ (pd i U) x / ρ x) * pd i U x * ρ x = ∫ x, pd i U x * KU ρ (pd i U) x := by
      congr 1; ext x
      have := (hpos x).ne'
      field_simp
    rw [this, int_mul_KU hρ (hU.pd i).1 (hU.pd i), neg_neg,
      ← integral_finsetSum _ fun j _ => hint1 i j]
    congr 1; ext x
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hint4 (i : Fin n) : Integrable fun x => (KU ρ (pd i U) x / ρ x) * pd i U x * ρ x := by
    have hq : ContDiff ℝ ∞ fun x => KU ρ (pd i U) x / ρ x :=
      ((hU.pd i).KU hρ).1.div hρ fun x => (hpos x).ne'
    refine ((hU.pd i).mul_left (hq.mul hρ)).int.congr (ae_of_all _ fun x => ?_)
    dsimp only; ring
  have e2 : ∫ x, (KU ρ U x / ρ x) ^ 2 * ρ x = (∑ i, ∑ j, ∫ x, pd j (pd i U) x ^ 2 * ρ x) -
      ∫ x, ∑ i, ∑ j, pd i (θ j) x * (pd i U x * pd j U x) * ρ x := by
    rw [e0, int_mul_KU hρ hinv hU]
    have : ∀ x, (∑ i, pd i (fun x => KU ρ U x / ρ x) x * pd i U x) * ρ x =
        ∑ i, (KU ρ (pd i U) x / ρ x) * pd i U x * ρ x +
        ∑ i, ∑ j, pd i (θ j) x * (pd i U x * pd j U x) * ρ x := by
      intro x
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcomm, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this]
    rw [integral_add (integrable_finsetSum _ fun i _ => hint4 i)
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint3 i j),
      integral_finsetSum _ fun i _ => hint4 i, neg_add, ← Finset.sum_neg_distrib]
    simp_rw [e1]
    ring
  have e3 : ∫ x, ∑ i, ∑ j, pd i (θ j) x * (pd i U x * pd j U x) * ρ x ≤
      -s * ∑ i, ∫ x, pd i U x ^ 2 * ρ x := by
    rw [← integral_finsetSum _ fun i _ => hint2 i, ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      hint3 i j) ((integrable_finsetSum _ fun i _ => hint2 i).const_mul _) fun x => ?_
    have := mul_le_mul_of_nonneg_right (hlc x fun i => pd i U x) (hpos x).le
    dsimp only
    simp only [Finset.sum_mul] at this ⊢
    rw [← Finset.sum_mul, ← mul_assoc]
    refine this.trans (le_of_eq ?_)
    ring
  rw [e2]
  linarith

end

/-! ### Mollification of weak solutions

If `g` is orthogonal to all weighted Laplacians of test functions, the mollification of `g * ρ`
solves the equation up to an error that is controlled by the oscillation of `∇ log ρ`.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff Convolution
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {ρ g : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma loc_int {h k : E → ℝ} (hh : Continuous h) (hc : HasCompactSupport h)
    (hk : LocallyIntegrable k) : Integrable fun x => h x * k x := by
  have := hk.integrable_smul_left_of_hasCompactSupport hh hc
  simpa only [smul_eq_mul] using this

/-- convolution with a test function -/
private noncomputable def cvl (f k : E → ℝ) (y : E) : ℝ := ∫ x, f (y - x) * k x

private lemma cvl_eq (f k : E → ℝ) : (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k) = cvl f k := by
  ext y
  rw [convolution_eq_swap]
  rfl

private lemma cvl_smooth {f k : E → ℝ} (hf : TF f) (hk : LocallyIntegrable k) :
    ContDiff ℝ ∞ (cvl f k) := by
  rw [← cvl_eq]
  exact hf.2.contDiff_convolution_left _ hf.1 hk

private lemma pd_cvl {f k : E → ℝ} (hf : TF f) (hk : LocallyIntegrable k) (i : Fin n) (y : E) :
    pd i (cvl f k) y = cvl (pd i f) k y := by
  have h1 : ContDiff ℝ 1 f := hf.1.of_le (by exact_mod_cast le_top)
  have h := hf.2.hasFDerivAt_convolution_left (𝕜 := ℝ) (ContinuousLinearMap.lsmul ℝ ℝ) h1 hk y
  rw [cvl_eq, convolution_eq_swap] at h
  have he : (fun x => (ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ))
      (fderiv ℝ f (y - x)) (k x)) = fun x => k x • fderiv ℝ f (y - x) := by
    ext x v
    simp [mul_comm]
  rw [he] at h
  have hc : Continuous fun x => fderiv ℝ f (y - x) :=
    (h1.continuous_fderiv one_ne_zero).comp (by fun_prop)
  have hs : HasCompactSupport fun x => fderiv ℝ f (y - x) :=
    (hf.2.fderiv (𝕜 := ℝ)).comp_homeomorph (Homeomorph.subLeft y)
  have hi : Integrable fun x => k x • fderiv ℝ f (y - x) :=
    hk.integrable_smul_right_of_hasCompactSupport hc hs
  unfold pd cvl
  unfold cvl at h
  rw [h.fderiv, ContinuousLinearMap.integral_apply hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

private lemma pd_sub {F G : E → ℝ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (i : Fin n) (x : E) :
    pd i (fun y => F y - G y) x = pd i F x - pd i G x := by
  unfold pd
  rw [fderiv_fun_sub (sdiff hF x) (sdiff hG x)]
  simp

/-- mollification -/
private noncomputable def mol (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k

variable {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}

private lemma mol_apply (φ : ContDiffBump (0 : E)) (k : E → ℝ) (y : E) :
    mol φ k y = ∫ t, φ.normed volume t * k (y - t) := rfl

private lemma mol_cvl (φ : ContDiffBump (0 : E)) (k : E → ℝ) : mol φ k = cvl (φ.normed volume) k :=
  cvl_eq _ _

private lemma bump_TF (φ : ContDiffBump (0 : E)) : TF (φ.normed volume : E → ℝ) :=
  ⟨φ.contDiff_normed, φ.hasCompactSupport_normed⟩

private lemma mol_smooth {k : E → ℝ} (hk : LocallyIntegrable k) : ContDiff ℝ ∞ (mol φ k) := by
  rw [mol_cvl]; exact cvl_smooth (bump_TF φ) hk

private lemma mol_int {k : E → ℝ} (hk : LocallyIntegrable k) (y : E) :
    Integrable fun t => φ.normed volume t * k (y - t) :=
  φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.continuous_normed hk y

/-- Jensen's inequality for the mollification -/
private lemma mol_sq_le {k : E → ℝ} (hk : LocallyIntegrable k)
    (hk2 : LocallyIntegrable fun x => k x ^ 2)
    (y : E) : mol φ k y ^ 2 ≤ mol φ (fun x => k x ^ 2) y := by
  have h1 := mol_int (φ := φ) hk y
  have h2 := mol_int (φ := φ) hk2 y
  have h3 : Integrable (φ.normed volume : E → ℝ) := φ.integrable_normed
  have h : 0 ≤ ∫ t, φ.normed volume t * (k (y - t) - mol φ k y) ^ 2 :=
    integral_nonneg fun t => mul_nonneg (φ.nonneg_normed t) (sq_nonneg _)
  have e : ∫ t, φ.normed volume t * (k (y - t) - mol φ k y) ^ 2 =
      mol φ (fun x => k x ^ 2) y - 2 * mol φ k y * mol φ k y + mol φ k y ^ 2 := by
    have : ∀ t, φ.normed volume t * (k (y - t) - mol φ k y) ^ 2 =
        φ.normed volume t * k (y - t) ^ 2 - 2 * mol φ k y * (φ.normed volume t * k (y - t)) +
          mol φ k y ^ 2 * φ.normed volume t := fun t => by ring
    simp_rw [this]
    have h4 : Integrable fun t => φ.normed volume t * k (y - t) ^ 2 -
        2 * mol φ k y * (φ.normed volume t * k (y - t)) := h2.sub (h1.const_mul _)
    rw [integral_add h4 (h3.const_mul _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, integral_const_mul, φ.integral_normed, mul_one]
    rfl
  nlinarith

/-- weighted `L²` bound for the mollification. -/
private lemma mol_weight {ψ : E → ℝ} {M : ℝ} (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (hψ : Continuous ψ) (hψ0 : ∀ x, 0 ≤ ψ x) (hψM : ∀ x, ψ x ≤ M)
    (hdb : ∀ y, ψ y ≠ 0 → ∀ t, ‖t‖ ≤ φ.rOut → ρ (y - t) ≤ 2 * ρ y)
    {k : E → ℝ} (hk : LocallyIntegrable k) (hk2 : LocallyIntegrable fun x => k x ^ 2)
    (hki : Integrable fun x => k x ^ 2 / ρ x) :
    Integrable (fun y => ψ y * mol φ k y ^ 2 / ρ y) ∧
    ∫ y, ψ y * mol φ k y ^ 2 / ρ y ≤ 2 * M * ∫ x, k x ^ 2 / ρ x := by
  have hM : 0 ≤ M := (hψ0 0).trans (hψM 0)
  have hpt (y : E) : ψ y * mol φ k y ^ 2 / ρ y ≤ 2 * M * mol φ (fun x => k x ^ 2 / ρ x) y := by
    have hr : 0 ≤ mol φ (fun x => k x ^ 2 / ρ x) y := by
      rw [mol_apply]
      exact integral_nonneg fun t => mul_nonneg (φ.nonneg_normed t)
        (div_nonneg (sq_nonneg _) (hpos _).le)
    by_cases h0 : ψ y = 0
    · rw [h0, zero_mul, zero_div]; positivity
    · have h1 : mol φ (fun x => k x ^ 2) y ≤ 2 * ρ y * mol φ (fun x => k x ^ 2 / ρ x) y := by
        rw [mol_apply, mol_apply, ← integral_const_mul]
        refine integral_mono (mol_int hk2 y) ((mol_int hki.locallyIntegrable y).const_mul _)
          fun t => ?_
        dsimp only
        by_cases ht : ‖t‖ ≤ φ.rOut
        · have h2 := hdb y h0 t ht
          have h3 : k (y - t) ^ 2 ≤ 2 * ρ y * (k (y - t) ^ 2 / ρ (y - t)) := by
            rw [mul_div_assoc', le_div_iff₀ (hpos _), mul_comm]
            exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          have := mul_le_mul_of_nonneg_left h3 (φ.nonneg_normed (μ := volume) t)
          linarith
        · have : φ.normed volume t = 0 := by
            by_contra hne
            have : t ∈ Function.support (φ.normed volume : E → ℝ) := hne
            rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at this
            exact ht this.le
          rw [this]; simp
      have hy := hpos y
      rw [div_le_iff₀ hy]
      calc _ ≤ M * mol φ (fun x => k x ^ 2) y :=
            mul_le_mul (hψM y) (mol_sq_le hk hk2 y) (sq_nonneg _) hM
        _ ≤ M * (2 * ρ y * mol φ (fun x => k x ^ 2 / ρ x) y) := mul_le_mul_of_nonneg_left h1 hM
        _ = _ := by ring
  have hmi : Integrable (mol φ fun x => k x ^ 2 / ρ x) :=
    φ.integrable_normed.integrable_convolution _ hki
  have hi : Integrable (fun y => ψ y * mol φ k y ^ 2 / ρ y) := by
    refine (hmi.const_mul (2 * M)).mono' ?_ (ae_of_all _ fun y => ?_)
    · have := (mol_smooth (φ := φ) hk).continuous
      exact ((hψ.mul (this.pow 2)).div hρ fun x => (hpos x).ne').aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (hψ0 y) (sq_nonneg _))
        (hpos y).le)]
      exact hpt y
  refine ⟨hi, (integral_mono hi (hmi.const_mul _) hpt).trans (le_of_eq ?_)⟩
  rw [integral_const_mul]
  congr 1
  have := integral_convolution (μ := (volume : Measure E)) (ν := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (φ.integrable_normed (μ := volume)) hki
  unfold mol
  rw [this, φ.integral_normed]
  simp

/-- the mollified equation in divergence form -/
private lemma mol_eq (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ x, 0 < ρ x)
    (hg : LocallyIntegrable fun x => g x * ρ x)
    (hweak : ∀ U, TF U → ∫ x, g x * KU ρ U x = 0) (y : E) :
    ∑ i, pd i (fun z => pd i (mol φ fun x => g x * ρ x) z -
      mol φ (fun x => pd i ρ x / ρ x * (g x * ρ x)) z) y = 0 := by
  have hθ (j) : ContDiff ℝ ∞ (fun x => pd j ρ x / ρ x) :=
    (pd_smooth hρ j).div hρ fun x => (hpos x).ne'
  have hgi (i) : LocallyIntegrable fun x => pd i ρ x / ρ x * (g x * ρ x) := by
    have := hg.continuous_smul (hθ i).continuous
    simpa only [smul_eq_mul] using this
  set η : E → ℝ := φ.normed volume with hη
  have hηs : ContDiff ℝ ∞ η := φ.contDiff_normed
  have hηT : TF η := ⟨hηs, φ.hasCompactSupport_normed⟩
  -- the test function
  have hUT : TF fun x => η (y - x) := by
    refine ⟨hηs.comp (contDiff_const.sub contDiff_id), ?_⟩
    exact hηT.2.comp_homeomorph (Homeomorph.subLeft y)
  have hpdU {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin n) (x : E) :
      pd i (fun x => f (y - x)) x = -pd i f (y - x) := by
    unfold pd
    have h1 : HasFDerivAt (fun x => f (y - x)) ((fderiv ℝ f (y - x)).comp
        (-ContinuousLinearMap.id ℝ E)) x :=
      ((sdiff hf (y - x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_sub y)
    rw [h1.fderiv]; simp
  have hpdU2 (i : Fin n) (x : E) :
      pd i (pd i fun x => η (y - x)) x = pd i (pd i η) (y - x) := by
    rw [show pd i (fun x => η (y - x)) = fun x => -pd i η (y - x) from funext (hpdU hηs i)]
    have : pd i (fun x => -pd i η (y - x)) x = -pd i (fun x => pd i η (y - x)) x := by
      unfold pd; rw [fderiv_fun_neg]; rfl
    rw [this, hpdU (pd_smooth hηs i), neg_neg]
  have h0 := hweak _ hUT
  have hloc (f : E → ℝ) (hf : TF f) {k : E → ℝ} (hk : LocallyIntegrable k) :
      Integrable fun x => f (y - x) * k x := by
    have hc : HasCompactSupport fun x => f (y - x) := hf.2.comp_homeomorph (Homeomorph.subLeft y)
    have hcc : Continuous fun x => f (y - x) := hf.1.continuous.comp (by fun_prop)
    exact loc_int hcc hc hk
  have e1 : ∀ x, g x * KU ρ (fun x => η (y - x)) x = ∑ i, (pd i (pd i η) (y - x) * (g x * ρ x) -
      pd i η (y - x) * (pd i ρ x / ρ x * (g x * ρ x))) := by
    intro x
    rw [KU_eq hρ hUT.1, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpdU2, hpdU hηs]
    have := (hpos x).ne'
    field_simp
    ring
  simp_rw [e1] at h0
  have hii (i : Fin n) : Integrable fun x => pd i (pd i η) (y - x) * (g x * ρ x) -
      pd i η (y - x) * (pd i ρ x / ρ x * (g x * ρ x)) :=
    (hloc _ ((hηT.pd i).pd i) hg).sub (hloc _ (hηT.pd i) (hgi i))
  rw [integral_finsetSum _ fun i _ => hii i] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (hloc _ ((hηT.pd i).pd i) hg) (hloc _ (hηT.pd i) (hgi i))]
  have e2 : pd i (fun z => pd i (mol φ fun x => g x * ρ x) z -
      mol φ (fun x => pd i ρ x / ρ x * (g x * ρ x)) z) y =
      pd i (pd i (mol φ fun x => g x * ρ x)) y -
        pd i (mol φ (fun x => pd i ρ x / ρ x * (g x * ρ x))) y :=
    pd_sub (pd_smooth (mol_smooth hg) i) (mol_smooth (hgi i)) i y
  have e3 : pd i (mol φ fun x => g x * ρ x) = cvl (pd i η) fun x => g x * ρ x := by
    ext z
    rw [mol_cvl, pd_cvl hηT hg]
  rw [e2, e3, pd_cvl (hηT.pd i) hg, mol_cvl, pd_cvl hηT (hgi i)]
  rfl

end

/-! ### The energy estimate for weakly harmonic functions

We cut off the mollified function and test the equation with it.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {ρ g χ : EuclideanSpace ℝ (Fin n) → ℝ}
variable {φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}

private lemma locInt_mul (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) (hgm : AEStronglyMeasurable g)
    (hg2 : Integrable fun x => g x ^ 2 * ρ x) : LocallyIntegrable (fun x => g x * ρ x) := by
  have h : LocallyIntegrable (fun x => g x ^ 2 * ρ x + ρ x) :=
    hg2.locallyIntegrable.add hρ.locallyIntegrable
  refine h.mono (hgm.mul hρ.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  have := hpos x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos this,
    abs_of_nonneg (by positivity : 0 ≤ g x ^ 2 * ρ x + ρ x)]
  have h1 : |g x| ≤ g x ^ 2 + 1 := by
    nlinarith [sq_nonneg (|g x| - 1), sq_abs (g x), abs_nonneg (g x)]
  nlinarith

private lemma sq_div_mul {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    (a * (b / r)) ^ 2 * r = a ^ 2 * b ^ 2 / r := by
  field_simp

/-- energy estimate for the mollified, cut-off function. -/
private lemma energy (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ x, 0 < ρ x) (hgm : AEStronglyMeasurable g)
    (hg2 : Integrable fun x => g x ^ 2 * ρ x)
    (hweak : ∀ U, TF U → ∫ x, g x * KU ρ U x = 0) (hχ : TF χ) (h0 : ∀ x, 0 ≤ χ x)
    (h1 : ∀ x, χ x ≤ 1) {D Λ R : ℝ} (hD : ∀ x, ∑ i, pd i χ x ^ 2 ≤ D)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (hdb : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ t, ‖t‖ ≤ φ.rOut → ρ (y - t) ≤ 2 * ρ y)
    (hosc : ∀ i, ∀ y ∈ Metric.closedBall (0 : E) R, ∀ t, ‖t‖ ≤ φ.rOut →
      |pd i ρ (y - t) / ρ (y - t) - pd i ρ y / ρ y| ≤ Λ) :
    TF (fun x => χ x * (mol φ (fun x => g x * ρ x) x / ρ x)) ∧
    ∫ x, (χ x * (mol φ (fun x => g x * ρ x) x / ρ x)) ^ 2 * ρ x ≤ 2 * ∫ x, g x ^ 2 * ρ x ∧
    ∑ i, ∫ x, pd i (fun x => χ x * (mol φ (fun x => g x * ρ x) x / ρ x)) x ^ 2 * ρ x ≤
      (6 * D + 4 * n * Λ ^ 2) * ∫ x, g x ^ 2 * ρ x := by
  have hG := locInt_mul hρ.continuous hpos hgm hg2
  have hρ0 (x) := (hpos x).ne'
  have eN : (fun x => (g x * ρ x) ^ 2 / ρ x) = fun x => g x ^ 2 * ρ x := by
    ext x; have := hρ0 x; field_simp
  have hG2 : LocallyIntegrable fun x => (g x * ρ x) ^ 2 := by
    have := hg2.locallyIntegrable.continuous_smul hρ.continuous
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [smul_eq_mul]; ring
  have hGa : LocallyIntegrable fun x => |g x * ρ x| := fun x => (hG x).norm
  have hGa2 : LocallyIntegrable fun x => |g x * ρ x| ^ 2 := by simpa only [sq_abs] using hG2
  have hNi : Integrable fun x => (g x * ρ x) ^ 2 / ρ x := by rw [eN]; exact hg2
  have hNia : Integrable fun x => |g x * ρ x| ^ 2 / ρ x := by simpa only [sq_abs] using hNi
  have hN0 : 0 ≤ ∫ x, g x ^ 2 * ρ x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hpos x).le
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  set G : E → ℝ := fun x => g x * ρ x with hGdef
  set m := mol φ G with hm
  have hms : ContDiff ℝ ∞ m := mol_smooth hG
  have hqs : ContDiff ℝ ∞ fun x => m x / ρ x := hms.div hρ hρ0
  set q : E → ℝ := fun x => m x / ρ x with hq
  have hθ (j) : ContDiff ℝ ∞ (fun x => pd j ρ x / ρ x) := (pd_smooth hρ j).div hρ hρ0
  have hθG (i) : LocallyIntegrable fun x => pd i ρ x / ρ x * G x := by
    have := hG.continuous_smul (hθ i).continuous
    simpa only [smul_eq_mul] using this
  have hw : TF fun x => χ x * q x := by
    have := hχ.mul_left hqs
    simpa only [mul_comm] using this
  set w : E → ℝ := fun x => χ x * q x with hwdef
  have hW : TF fun x => χ x * w x := hw.mul_left hχ.1
  let F (i : Fin n) (z : E) : ℝ := pd i m z - mol φ (fun x => pd i ρ x / ρ x * G x) z
  have hFs (i) : ContDiff ℝ ∞ (F i) := (pd_smooth hms i).sub (mol_smooth (hθG i))
  have hFeq (y : E) : ∑ i, pd i (F i) y = 0 := mol_eq hρ hpos hG hweak y
  -- support facts
  have hsχ (x : E) (hx : χ x ≠ 0) : x ∈ Metric.closedBall (0 : E) R :=
    hsupp (subset_tsupport _ hx)
  have hspd (i) (x : E) (hx : pd i χ x ≠ 0) : x ∈ Metric.closedBall (0 : E) R := by
    apply hsupp
    have : fderiv ℝ χ x ≠ 0 := fun h => hx (by unfold pd; rw [h]; rfl)
    exact support_fderiv_subset ℝ this
  -- the three weighted bounds
  have hb1 := mol_weight (φ := φ) (ψ := fun x => χ x ^ 2) (M := 1) hρ.continuous hpos
    (hχ.1.continuous.pow 2) (fun x => sq_nonneg _) (fun x => pow_le_one₀ (h0 x) (h1 x))
    (fun y hy => hdb y (hsχ y fun h => hy (by simp [h]))) hG hG2 hNi
  have hψc : Continuous fun x => ∑ i, pd i χ x ^ 2 :=
    continuous_finsetSum _ fun i _ => (hχ.pd i).1.continuous.pow 2
  have hb2 := mol_weight (φ := φ) (ψ := fun x => ∑ i, pd i χ x ^ 2) (M := D) hρ.continuous hpos
    hψc (fun x => by positivity) hD
    (fun y hy => hdb y (by
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
      exact hspd i y fun h => hi (by simp [h]))) hG hG2 hNi
  have hb3 := mol_weight (φ := φ) (ψ := fun x => χ x ^ 2) (M := 1) hρ.continuous hpos
    (hχ.1.continuous.pow 2) (fun x => sq_nonneg _) (fun x => pow_le_one₀ (h0 x) (h1 x))
    (fun y hy => hdb y (hsχ y fun h => hy (by simp [h]))) hGa hGa2 hNia
  rw [eN] at hb1 hb2
  simp only [sq_abs] at hb3
  rw [eN] at hb3
  -- remainder
  let r (i : Fin n) (z : E) : ℝ := mol φ (fun x => pd i ρ x / ρ x * G x) z - pd i ρ z / ρ z * m z
  have hrs (i) : ContDiff ℝ ∞ (r i) := (mol_smooth (hθG i)).sub ((hθ i).mul hms)
  have hrb (i) (z : E) (hz : z ∈ Metric.closedBall (0 : E) R) :
      |r i z| ≤ Λ * mol φ (fun x => |G x|) z := by
    have e : r i z = ∫ t, φ.normed volume t *
        ((pd i ρ (z - t) / ρ (z - t) - pd i ρ z / ρ z) * G (z - t)) := by
      simp only [r, hm, mol_apply]
      rw [← integral_const_mul, ← integral_sub (mol_int (hθG i) z) ((mol_int hG z).const_mul _)]
      congr 1; ext t; ring
    rw [e, mol_apply, ← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (ae_of_all _ fun t => abs_nonneg _) ((mol_int hGa z).const_mul Λ) (ae_of_all _ fun t => ?_))
    dsimp only
    rw [abs_mul, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
    by_cases ht : ‖t‖ ≤ φ.rOut
    · have := mul_le_mul_of_nonneg_right (hosc i z hz t ht) (abs_nonneg (G (z - t)))
      calc _ ≤ φ.normed volume t * (Λ * |G (z - t)|) :=
            mul_le_mul_of_nonneg_left this (φ.nonneg_normed t)
        _ = _ := by ring
    · have : φ.normed volume t = 0 := by
        by_contra hne
        have : t ∈ Function.support (φ.normed volume : E → ℝ) := hne
        rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at this
        exact ht this.le
      rw [this]; simp
  -- integrable pieces
  have hP2 (i) : Integrable fun x => pd i w x ^ 2 * ρ x := by
    refine ((hw.pd i).mul_left ((hw.pd i).1.mul hρ)).int.congr (ae_of_all _ fun x => ?_)
    dsimp only; ring
  have hB2 (i) : Integrable fun x => (pd i χ x * q x) ^ 2 * ρ x := by
    refine ((hχ.pd i).mul_left (((hχ.pd i).1.mul (hqs.pow 2)).mul hρ)).int.congr
      (ae_of_all _ fun x => ?_)
    dsimp only; ring
  have hR2 (i) : Integrable fun x => (χ x * r i x) ^ 2 / ρ x := by
    refine (hχ.mul_left ((hχ.1.mul ((hrs i).pow 2)).div hρ hρ0)).int.congr
      (ae_of_all _ fun x => ?_)
    dsimp only [Pi.div_apply]; ring
  -- the energy identity
  have hident : ∑ i, ∫ x, (pd i w x ^ 2 * ρ x - (pd i χ x * q x) ^ 2 * ρ x -
      χ x * r i x * (pd i w x + pd i χ x * q x)) = 0 := by
    have e1 (i) : ∫ x, F i x * pd i (fun x => χ x * w x) x = -∫ x, pd i (F i) x * (χ x * w x) :=
      ibp (hFs i) hW i
    have e2 : ∑ i, ∫ x, F i x * pd i (fun x => χ x * w x) x = 0 := by
      simp_rw [e1]
      rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ =>
        (hW.mul_left (pd_smooth (hFs i) i)).int]
      simp_rw [← Finset.sum_mul, hFeq]
      simp
    rw [← e2]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ext x
    have e3 : pd i m x = pd i ρ x * q x + ρ x * pd i q x := by
      have : m = fun x => ρ x * q x := by
        ext x; simp only [hq]; have := hρ0 x; field_simp
      rw [this]
      exact pd_mul hρ hqs i x
    have e4 : pd i w x = pd i χ x * q x + χ x * pd i q x := pd_mul hχ.1 hqs i x
    have e5 : pd i (fun x => χ x * w x) x = pd i χ x * w x + χ x * pd i w x :=
      pd_mul hχ.1 hw.1 i x
    have e6 : pd i ρ x / ρ x * m x = pd i ρ x * q x := by
      simp only [hq]; ring
    simp only [F, r, e5, e3, e6]
    have e7 : ρ x * (χ x * pd i q x) = ρ x * (pd i w x - pd i χ x * q x) := by rw [e4]; ring
    simp only [hwdef] at e4 ⊢
    rw [e4]
    ring
  have hcross (i) : Integrable fun x => χ x * r i x * (pd i w x + pd i χ x * q x) :=
    (hχ.mul_left ((hrs i).mul ((hw.pd i).1.add ((hχ.pd i).1.mul hqs)))).int.congr
      (ae_of_all _ fun x => by dsimp only; ring)
  have hsum : ∑ i, ∫ x, pd i w x ^ 2 * ρ x ≤ 3 * (∑ i, ∫ x, (pd i χ x * q x) ^ 2 * ρ x) +
      2 * ∑ i, ∫ x, (χ x * r i x) ^ 2 / ρ x := by
    have e1 : ∀ i, ∫ x, (pd i w x ^ 2 * ρ x - (pd i χ x * q x) ^ 2 * ρ x -
        χ x * r i x * (pd i w x + pd i χ x * q x)) ≥
        (∫ x, pd i w x ^ 2 * ρ x) / 2 - 3 / 2 * (∫ x, (pd i χ x * q x) ^ 2 * ρ x) -
          ∫ x, (χ x * r i x) ^ 2 / ρ x := by
      intro i
      have hsub1 : Integrable fun x => pd i w x ^ 2 * ρ x / 2 -
          3 / 2 * ((pd i χ x * q x) ^ 2 * ρ x) := ((hP2 i).div_const 2).sub ((hB2 i).const_mul _)
      have hsub2 : Integrable fun x => pd i w x ^ 2 * ρ x - (pd i χ x * q x) ^ 2 * ρ x :=
        (hP2 i).sub (hB2 i)
      rw [ge_iff_le, ← integral_div, ← integral_const_mul,
        ← integral_sub ((hP2 i).div_const 2) ((hB2 i).const_mul _), ← integral_sub hsub1 (hR2 i)]
      refine integral_mono (hsub1.sub (hR2 i)) (hsub2.sub (hcross i)) fun x => ?_
      have hx := hpos x
      dsimp only
      set P := pd i w x
      set B := pd i χ x * q x
      set S := χ x * r i x
      have key : S * (P + B) ≤ S ^ 2 / ρ x + ρ x * (P + B) ^ 2 / 4 := by
        have h2 : 0 ≤ (S - ρ x * (P + B) / 2) ^ 2 / ρ x := by positivity
        have h3 : (S - ρ x * (P + B) / 2) ^ 2 / ρ x =
            S ^ 2 / ρ x + ρ x * (P + B) ^ 2 / 4 - S * (P + B) := by field_simp; ring
        linarith
      nlinarith [mul_nonneg hx.le (sq_nonneg (P - B))]
    have e2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e1 i
    rw [hident] at e2
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at e2
    linarith
  refine ⟨hw, ?_, ?_⟩
  · have : ∫ x, w x ^ 2 * ρ x = ∫ y, χ y ^ 2 * m y ^ 2 / ρ y :=
      integral_congr_ae (ae_of_all _ fun x => sq_div_mul (hρ0 x) _ _)
    rw [this]; linarith [hb1.2]
  · have c1 : ∑ i, ∫ x, (pd i χ x * q x) ^ 2 * ρ x ≤ 2 * D * ∫ x, g x ^ 2 * ρ x := by
      rw [← integral_finsetSum _ fun i _ => hB2 i]
      refine le_trans (le_of_eq ?_) hb2.2
      congr 1; ext x
      rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => sq_div_mul (hρ0 x) _ _
    have c2 (i) : ∫ x, (χ x * r i x) ^ 2 / ρ x ≤ Λ ^ 2 * (2 * ∫ x, g x ^ 2 * ρ x) := by
      calc _ ≤ ∫ x, Λ ^ 2 * (χ x ^ 2 * mol φ (fun x => |G x|) x ^ 2 / ρ x) := by
            refine integral_mono (hR2 i) (hb3.1.const_mul _) fun x => ?_
            dsimp only
            rw [mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (hpos x).le
            by_cases hx : χ x = 0
            · simp [hx]
            · have h3 := hrb i x (hsχ x hx)
              rw [mul_pow, ← sq_abs (r i x)]
              have := pow_le_pow_left₀ (abs_nonneg _) h3 2
              calc _ ≤ χ x ^ 2 * (Λ * mol φ (fun x => |G x|) x) ^ 2 :=
                    mul_le_mul_of_nonneg_left this (sq_nonneg _)
                _ = _ := by ring
        _ ≤ _ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left (by linarith [hb3.2]) (sq_nonneg _)
    have c3 : ∑ i, ∫ x, (χ x * r i x) ^ 2 / ρ x ≤ n * (Λ ^ 2 * (2 * ∫ x, g x ^ 2 * ρ x)) :=
      (Finset.sum_le_sum fun i _ => c2 i).trans (by simp)
    calc _ ≤ _ := hsum
      _ ≤ 3 * (2 * D * ∫ x, g x ^ 2 * ρ x) + 2 * (n * (Λ ^ 2 * (2 * ∫ x, g x ^ 2 * ρ x))) := by
          gcongr
      _ = _ := by ring

end

/-! ### Approximate solutions of the weighted Poisson equation

A square integrable function orthogonal to all weighted Laplacians of test functions is constant
almost everywhere. Hence every continuous square-integrable function of mean zero is an `L²` limit
of weighted Laplacians of test functions.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {ρ g f : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma mean_sq_le (hint : Integrable ρ) (h1 : ∫ x, ρ x = 1) {w : E → ℝ}
    (hw : Integrable fun x => w x * ρ x)
    (hw2 : Integrable fun x => w x ^ 2 * ρ x) (c : ℝ) :
    ∫ x, (w x - c) ^ 2 * ρ x = (∫ x, w x ^ 2 * ρ x) - 2 * c * (∫ x, w x * ρ x) + c ^ 2 := by
  have : ∀ x, (w x - c) ^ 2 * ρ x = w x ^ 2 * ρ x - 2 * c * (w x * ρ x) + c ^ 2 * ρ x :=
    fun x => by ring
  simp_rw [this]
  have h4 : Integrable fun x => w x ^ 2 * ρ x - 2 * c * (w x * ρ x) := hw2.sub (hw.const_mul _)
  rw [integral_add h4 (hint.const_mul _), integral_sub hw2 (hw.const_mul _), integral_const_mul,
    integral_const_mul, h1, mul_one]

/-- A square integrable, weakly harmonic function is constant almost everywhere. -/
private theorem weak_const (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ x, 0 < ρ x) (hint : Integrable ρ)
    (h1 : ∫ x, ρ x = 1) {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ U, TF U → ∫ x, (U x - ∫ y, U y * ρ y) ^ 2 * ρ x ≤ CP * ∑ i, ∫ x, pd i U x ^ 2 * ρ x)
    (hgm : AEStronglyMeasurable g) (hg2 : Integrable fun x => g x ^ 2 * ρ x)
    (hweak : ∀ U, TF U → ∫ x, g x * KU ρ U x = 0) : ∃ c, g =ᵐ[volume] fun _ => c := by
  set N := ∫ x, g x ^ 2 * ρ x with hN
  have hN0 : 0 ≤ N := integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hpos x).le
  have hθ (j) : ContDiff ℝ ∞ (fun x => pd j ρ x / ρ x) :=
    (pd_smooth hρ j).div hρ fun x => (hpos x).ne'
  -- the cut-offs
  let χ₁ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ₁ : TF (χ₁ : E → ℝ) := ⟨χ₁.contDiff, χ₁.hasCompactSupport⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ x, ∑ i, pd i χ₁ x ^ 2 ≤ D := by
    have hc : Continuous fun x => ∑ i, pd i χ₁ x ^ 2 :=
      continuous_finsetSum _ fun i _ => (hχ₁.pd i).1.continuous.pow 2
    have hs : HasCompactSupport fun x => ∑ i, pd i χ₁ x ^ 2 := by
      have : TF fun x => ∑ i, pd i χ₁ x ^ 2 := TF.sum _ fun i => by
        simpa only [sq] using (hχ₁.pd i).mul_left (hχ₁.pd i).1
      exact this.2
    obtain ⟨D, hD⟩ := hc.bounded_above_of_compact_support hs
    exact ⟨D, fun x => (le_abs_self _).trans (hD x)⟩
  have hD0 : 0 ≤ D := le_trans (by positivity) (hD 0)
  let a (k : ℕ) : ℝ := (k : ℝ) + 1
  have ha (k) : 0 < a k := by positivity
  let χ (k : ℕ) (x : E) : ℝ := χ₁ ((a k)⁻¹ • x)
  have hχ (k) : TF (χ k) := by
    refine ⟨hχ₁.1.comp (contDiff_const_smul _), ?_⟩
    exact hχ₁.2.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero (ha k).ne'))
  have hpdχ (k) (i) (x : E) : pd i (χ k) x = (a k)⁻¹ * pd i χ₁ ((a k)⁻¹ • x) := by
    unfold pd
    have h : HasFDerivAt (χ k) ((fderiv ℝ χ₁ ((a k)⁻¹ • x)).comp
        ((a k)⁻¹ • ContinuousLinearMap.id ℝ E)) x :=
      ((sdiff hχ₁.1 _).hasFDerivAt).comp x (((a k)⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt)
    rw [h.fderiv]; simp
  have hDk (k) (x : E) : ∑ i, pd i (χ k) x ^ 2 ≤ D * (a k)⁻¹ ^ 2 := by
    simp_rw [hpdχ, mul_pow, ← Finset.mul_sum]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hD _) (by positivity)
  have hsupp (k) : tsupport (χ k) ⊆ Metric.closedBall 0 (2 * a k) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    have : (a k)⁻¹ • x ∈ Function.support χ₁ := hx
    rw [χ₁.support_eq, Metric.mem_ball, dist_zero_right, norm_smul, norm_inv, norm_eq_abs,
      abs_of_pos (ha k), inv_mul_lt_iff₀ (ha k)] at this
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : χ₁.rOut = 2 := rfl
    rw [h2] at this
    linarith
  -- small radii
  have hrad (k : ℕ) : ∃ δ > 0, δ ≤ (a k)⁻¹ ∧
      (∀ y ∈ Metric.closedBall (0 : E) (2 * a k), ∀ t, ‖t‖ ≤ δ → ρ (y - t) ≤ 2 * ρ y) ∧
      (∀ i, ∀ y ∈ Metric.closedBall (0 : E) (2 * a k), ∀ t, ‖t‖ ≤ δ →
        |pd i ρ (y - t) / ρ (y - t) - pd i ρ y / ρ y| ≤ (a k)⁻¹) := by
    have hK := isCompact_closedBall (0 : E) (2 * a k + 1)
    have hne : (Metric.closedBall (0 : E) (2 * a k + 1)).Nonempty :=
      Metric.nonempty_closedBall.mpr (by have := ha k; positivity)
    obtain ⟨z, _, hz⟩ := hK.exists_isMinOn hne hρ.continuous.continuousOn
    have hu := Metric.uniformContinuousOn_iff_le.mp
      (hK.uniformContinuousOn_of_continuous hρ.continuous.continuousOn) (ρ z) (hpos z)
    have hu2 := fun i => Metric.uniformContinuousOn_iff_le.mp
      (hK.uniformContinuousOn_of_continuous (hθ i).continuous.continuousOn) (a k)⁻¹
      (inv_pos.mpr (ha k))
    obtain ⟨δ₁, hδ₁, hu⟩ := hu
    choose δ₂ hδ₂ hu2 using hu2
    have hex : ∃ δ₃ > 0, ∀ i, δ₃ ≤ δ₂ i := by
      rcases isEmpty_or_nonempty (Fin n) with h | h
      · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
      · obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_min_image δ₂ Finset.univ_nonempty
        exact ⟨δ₂ i₀, hδ₂ i₀, fun i => hi₀ i (Finset.mem_univ i)⟩
    obtain ⟨δ₃, hδ₃, hle⟩ := hex
    have hmem {y t : E} (hy : y ∈ Metric.closedBall (0 : E) (2 * a k)) (ht : ‖t‖ ≤ 1) :
        y - t ∈ Metric.closedBall (0 : E) (2 * a k + 1) ∧
        y ∈ Metric.closedBall (0 : E) (2 * a k + 1) := by
      simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
      exact ⟨(norm_sub_le _ _).trans (by linarith), by linarith⟩
    refine ⟨min (min δ₁ δ₃) (min 1 (a k)⁻¹), lt_min (lt_min hδ₁ hδ₃)
      (lt_min one_pos (inv_pos.mpr (ha k))), (min_le_right _ _).trans (min_le_right _ _),
      fun y hy t ht => ?_, fun i y hy t ht => ?_⟩
    · have h2 := hmem hy (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h3 := hu _ h2.1 _ h2.2 (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact ht.trans ((min_le_left _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq] at h3
      linarith [(abs_le.mp h3).2, isMinOn_iff.mp hz _ h2.2]
    · have h2 := hmem hy (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h3 := hu2 i _ h2.1 _ h2.2 (by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (ht.trans ((min_le_left _ _).trans (min_le_right _ _))).trans (hle i))
      rwa [Real.dist_eq] at h3
  choose δ hδ0 hδ1 hdb hosc using hrad
  let φ (k : ℕ) : ContDiffBump (0 : E) := ⟨δ k / 2, δ k, half_pos (hδ0 k), half_lt_self (hδ0 k)⟩
  let w (k : ℕ) (x : E) : ℝ := χ k x * (mol (φ k) (fun x => g x * ρ x) x / ρ x)
  have hen (k : ℕ) := energy (φ := φ k) hρ hpos hgm hg2 hweak (hχ k) (fun x => χ₁.nonneg)
    (fun x => χ₁.le_one) (hDk k) (hsupp k) (hdb k) (hosc k)
  have hlim0 : Tendsto (fun k => (a k)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  have hwT (k) : TF (w k) := (hen k).1
  have hwi (k) : Integrable fun x => w k x * ρ x := by
    refine ((hwT k).mul_left hρ).int.congr (ae_of_all _ fun x => ?_)
    dsimp only; ring
  have hwi2 (k) : Integrable fun x => w k x ^ 2 * ρ x := by
    refine ((hwT k).mul_left ((hwT k).1.mul hρ)).int.congr (ae_of_all _ fun x => ?_)
    dsimp only; ring
  let m (k : ℕ) : ℝ := ∫ x, w k x * ρ x
  -- variance tends to zero
  have hvar : Tendsto (fun k => ∫ x, (w k x - m k) ^ 2 * ρ x) atTop (𝓝 0) := by
    have hb : Tendsto (fun k => CP * ((6 * (D * (a k)⁻¹ ^ 2) + 4 * n * (a k)⁻¹ ^ 2) * N))
        atTop (𝓝 0) := by
      have := (((((hlim0.pow 2).const_mul D).const_mul 6).add
        ((hlim0.pow 2).const_mul (4 * (n : ℝ)))).mul_const N).const_mul CP
      simpa using this
    refine squeeze_zero (fun k => integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hpos x).le)
      (fun k => ?_) hb
    exact (hP _ (hwT k)).trans (mul_le_mul_of_nonneg_left (hen k).2.2 hCP)
  -- the means are bounded
  have hmb (k) : m k ^ 2 ≤ 2 * N := by
    have h2 := mean_sq_le hint h1 (hwi k) (hwi2 k) (m k)
    have h3 : 0 ≤ ∫ x, (w k x - m k) ^ 2 * ρ x :=
      integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hpos x).le
    have h4 := (hen k).2.1
    rw [h2] at h3
    have h5 : ∫ x, w k x * ρ x = m k := rfl
    rw [h5] at h3
    have h6 : ∫ x, w k x ^ 2 * ρ x ≤ 2 * N := h4
    nlinarith
  have hmb' (k) : m k ∈ Icc (-(√(2 * N))) (√(2 * N)) := abs_le.mp (Real.abs_le_sqrt (hmb k))
  obtain ⟨c, _, ψ, hψ, hc⟩ := isCompact_Icc.tendsto_subseq hmb'
  refine ⟨c, ?_⟩
  -- almost everywhere convergence
  have hae : ∀ᵐ x : E, Tendsto (fun k => w k x) atTop (𝓝 (g x)) := by
    have hG := locInt_mul hρ.continuous hpos hgm hg2
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := (volume : Measure E)) (φ := φ) (l := atTop) (K := 2) (g := fun x => g x * ρ x)
      (squeeze_zero (fun k => (hδ0 k).le) hδ1 hlim0)
      (Eventually.of_forall fun k => by change δ k ≤ 2 * (δ k / 2); linarith) hG
    filter_upwards [h] with x hx
    have hχx : ∀ᶠ k in atTop, χ k x = 1 := by
      have : ∀ᶠ k : ℕ in atTop, ‖x‖ ≤ k := by
        obtain ⟨K, hK⟩ := exists_nat_ge ‖x‖
        filter_upwards [eventually_ge_atTop K] with k hk
        exact hK.trans (by exact_mod_cast hk)
      filter_upwards [this] with k hk
      refine χ₁.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, norm_eq_abs,
        abs_of_pos (ha k), inv_mul_le_iff₀ (ha k)]
      change ‖x‖ ≤ ((k : ℝ) + 1) * 1
      linarith
    have h3 : Tendsto (fun k => mol (φ k) (fun x => g x * ρ x) x / ρ x) atTop (𝓝 (g x)) := by
      have := hx.div_const (ρ x)
      rwa [mul_div_cancel_right₀ _ (hpos x).ne'] at this
    refine h3.congr' ?_
    filter_upwards [hχx] with k hk
    simp only [w, hk, one_mul]
  -- Fatou
  have hF : ∫⁻ x, ENNReal.ofReal ((g x - c) ^ 2 * ρ x) = 0 := by
    have hle := lintegral_liminf_le' (μ := (volume : Measure E)) (u := atTop)
      (f := fun k x => ENNReal.ofReal ((w (ψ k) x - m (ψ k)) ^ 2 * ρ x))
      fun k => (((((hwT (ψ k)).1.continuous.sub continuous_const).pow 2).mul
        hρ.continuous).measurable.ennreal_ofReal).aemeasurable
    have e1 : ∀ᵐ x : E, liminf (fun k => ENNReal.ofReal ((w (ψ k) x - m (ψ k)) ^ 2 * ρ x)) atTop =
        ENNReal.ofReal ((g x - c) ^ 2 * ρ x) := by
      filter_upwards [hae] with x hx
      refine Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
      exact (((hx.comp hψ.tendsto_atTop).sub hc).pow 2).mul_const _
    rw [lintegral_congr_ae e1] at hle
    have e2 : liminf (fun k => ∫⁻ x, ENNReal.ofReal ((w (ψ k) x - m (ψ k)) ^ 2 * ρ x))
        atTop = 0 := by
      refine Tendsto.liminf_eq ?_
      have : ∀ k, ∫⁻ x, ENNReal.ofReal ((w (ψ k) x - m (ψ k)) ^ 2 * ρ x) =
          ENNReal.ofReal (∫ x, (w (ψ k) x - m (ψ k)) ^ 2 * ρ x) := by
        intro k
        rw [ofReal_integral_eq_lintegral_ofReal]
        · have : ∀ x, (w (ψ k) x - m (ψ k)) ^ 2 * ρ x = w (ψ k) x ^ 2 * ρ x -
              2 * m (ψ k) * (w (ψ k) x * ρ x) + m (ψ k) ^ 2 * ρ x := fun x => by ring
          simp_rw [this]
          exact ((hwi2 _).sub ((hwi _).const_mul _)).add (hint.const_mul _)
        · exact ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (hpos x).le
      simp_rw [this]
      have := (ENNReal.continuous_ofReal.tendsto _).comp (hvar.comp hψ.tendsto_atTop)
      rw [ENNReal.ofReal_zero] at this
      exact this
    rw [e2] at hle
    exact le_antisymm hle bot_le
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal ((g x - c) ^ 2 * ρ x)) volume :=
    (((hgm.aemeasurable.sub_const c).pow_const 2).mul hρ.continuous.aemeasurable).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff' hmeas).mp hF] with x hx
  have h2 : (g x - c) ^ 2 * ρ x ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  have h3 := hpos x
  have h4 : (g x - c) ^ 2 = 0 := by nlinarith [sq_nonneg (g x - c)]
  exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h4)

/-- the weighted measure -/
private noncomputable def wm (ρ : E → ℝ) : Measure E :=
  volume.withDensity fun x => ENNReal.ofReal (ρ x)

private lemma wm_int (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) (F : E → ℝ) :
    ∫ x, F x ∂wm ρ = ∫ x, F x * ρ x := by
  unfold wm
  rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  congr 1; ext x
  rw [ENNReal.toReal_ofReal (hpos x).le, smul_eq_mul, mul_comm]

private lemma wm_integrable (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x) (F : E → ℝ) :
    Integrable F (wm ρ) ↔ Integrable fun x => F x * ρ x := by
  unfold wm
  rw [integrable_withDensity_iff hρ.measurable.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hpos _).le]

private lemma KU_add (hρ : ContDiff ℝ ∞ ρ) {U W : E → ℝ} (hU : TF U) (hW : TF W) (x : E) :
    KU ρ (fun y => U y + W y) x = KU ρ U x + KU ρ W x := by
  rw [KU_eq hρ hU.1, KU_eq hρ hW.1, KU_eq hρ (hU.add hW).1]
  have e (i) : pd i (fun y => U y + W y) = fun y => pd i U y + pd i W y :=
    funext fun y => pd_add hU.1 hW.1 i y
  have e2 (i) (x : E) : pd i (fun y => pd i U y + pd i W y) x =
      pd i (pd i U) x + pd i (pd i W) x := pd_add (pd_smooth hU.1 i) (pd_smooth hW.1 i) i x
  simp only [e, e2, Finset.sum_add_distrib, mul_add]
  ring

private lemma KU_smul (hρ : ContDiff ℝ ∞ ρ) {U : E → ℝ} (hU : TF U) (c : ℝ) (x : E) :
    KU ρ (fun y => c * U y) x = c * KU ρ U x := by
  have e {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (i) :
      pd i (fun y => c * F y) = fun y => c * pd i F y := by
    ext y; unfold pd; rw [fderiv_const_mul (sdiff hF y)]; simp
  rw [KU_eq hρ hU.1, KU_eq hρ (contDiff_const.mul hU.1)]
  simp only [e hU.1, e (pd_smooth hU.1 _), Finset.mul_sum, mul_add]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

private theorem solve (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ x, 0 < ρ x) (hint : Integrable ρ)
    (h1 : ∫ x, ρ x = 1) {CP : ℝ} (hCP : 0 ≤ CP)
    (hP : ∀ U, TF U → ∫ x, (U x - ∫ y, U y * ρ y) ^ 2 * ρ x ≤ CP * ∑ i, ∫ x, pd i U x ^ 2 * ρ x)
    (hfm : Continuous f) (hf2 : Integrable fun x => f x ^ 2 * ρ x)
    (hf0 : ∫ x, f x * ρ x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, TF U ∧ ∫ x, (KU ρ U x / ρ x + f x) ^ 2 * ρ x < ε ^ 2 := by
  have hρc := hρ.continuous
  set ν := wm ρ with hν
  have hac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hac' : volume ≪ ν := by
    refine withDensity_absolutelyContinuous' hρc.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => ?_)
    exact (ENNReal.ofReal_pos.mpr (hpos x)).ne'
  have hLc {U : E → ℝ} (hU : TF U) : Continuous fun x => KU ρ U x / ρ x :=
    (hU.KU hρ).1.continuous.div hρc fun x => (hpos x).ne'
  have hLp {U : E → ℝ} (hU : TF U) : MemLp (fun x => KU ρ U x / ρ x) 2 ν := by
    rw [memLp_two_iff_integrable_sq (hLc hU).aestronglyMeasurable, wm_integrable hρc hpos]
    have hq : ContDiff ℝ ∞ fun x => KU ρ U x / ρ x :=
      (hU.KU hρ).1.div hρ fun x => (hpos x).ne'
    refine ((hU.KU hρ).mul_left hq).int.congr (ae_of_all _ fun x => ?_)
    have := (hpos x).ne'
    field_simp
  have hfLp : MemLp (fun x => -f x) 2 ν := by
    have hfn : Continuous fun x => -f x := hfm.neg
    rw [memLp_two_iff_integrable_sq hfn.aestronglyMeasurable, wm_integrable hρc hpos]
    simpa only [neg_sq] using hf2
  let S : Submodule ℝ (Lp ℝ 2 ν) :=
    { carrier := {p | ∃ U, TF U ∧ p =ᵐ[ν] fun x => KU ρ U x / ρ x}
      add_mem' := by
        rintro p q ⟨U, hU, hp⟩ ⟨W, hW, hq⟩
        refine ⟨_, hU.add hW, ?_⟩
        filter_upwards [hp, hq, Lp.coeFn_add p q] with x h2 h3 h4
        rw [h4, Pi.add_apply, h2, h3, KU_add hρ hU hW, add_div]
      zero_mem' := by
        refine ⟨_, TF.zero, ?_⟩
        filter_upwards [Lp.coeFn_zero ℝ 2 ν] with x h2
        rw [h2]
        simp [KU, pd]
      smul_mem' := by
        rintro c p ⟨U, hU, hp⟩
        refine ⟨_, hU.mul_left (contDiff_const (c := c)), ?_⟩
        filter_upwards [hp, Lp.coeFn_smul c p] with x h2 h3
        rw [h3, Pi.smul_apply, h2, KU_smul hρ hU, smul_eq_mul, mul_div_assoc] }
  have hmem : hfLp.toLp _ ∈ S.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro g hg
    rw [Submodule.mem_orthogonal] at hg
    have hgm : AEStronglyMeasurable g volume := (Lp.aestronglyMeasurable g).mono_ac hac'
    have hg2 : Integrable fun x => g x ^ 2 * ρ x := by
      rw [← wm_integrable hρc hpos fun x => g x ^ 2]
      exact (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    have hweak : ∀ U, TF U → ∫ x, g x * KU ρ U x = 0 := by
      intro U hU
      have h2 := hg ((hLp hU).toLp _) ⟨U, hU, (hLp hU).coeFn_toLp⟩
      rw [L2.inner_def] at h2
      have h3 : ∫ x, g x * (KU ρ U x / ρ x) ∂ν = 0 := by
        rw [← h2]
        refine integral_congr_ae ?_
        filter_upwards [(hLp hU).coeFn_toLp] with x hx
        rw [hx]; simp
      rw [wm_int hρc hpos] at h3
      rw [← h3]
      congr 1; ext x
      have := (hpos x).ne'
      field_simp
    obtain ⟨c, hc⟩ := weak_const hρ hpos hint h1 hCP hP hgm hg2 hweak
    rw [L2.inner_def]
    have : ∫ x, c * -f x ∂ν = 0 := by
      rw [integral_const_mul, integral_neg, wm_int hρc hpos, hf0]; simp
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [hfLp.coeFn_toLp, hac.ae_le hc] with x h2 h3
    rw [h2, h3]; simp [mul_comm]
  obtain ⟨p, ⟨U, hU, hp⟩, hd⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨U, hU, ?_⟩
  have h2 : ∫ x, (KU ρ U x / ρ x + f x) ^ 2 * ρ x = ‖p - hfLp.toLp _‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← wm_int hρc hpos]
    refine integral_congr_ae ?_
    filter_upwards [hp, hfLp.coeFn_toLp, Lp.coeFn_sub p (hfLp.toLp _)] with x h3 h4 h5
    rw [h5, Pi.sub_apply, h3, h4]
    simp [sq]
  rw [h2]
  rw [dist_comm, dist_eq_norm] at hd
  exact pow_lt_pow_left₀ hd (norm_nonneg _) two_ne_zero

end

/-! ### The improved Lichnerowicz inequality

Bochner's inequality improves a Poincaré constant `C` to `(u + C) / (1 + C * s)`, so the best
constant is at most `√(u / s)`.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {ρ : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma quad {A M B : ℝ} (h : ∀ t : ℝ, 0 ≤ A - 2 * t * M + t ^ 2 * B) : M ^ 2 ≤ A * B := by
  have := discrim_le_zero (a := B) (b := -2 * M) (c := A) fun t => by
    have := h t
    linarith
  unfold discrim at this
  linarith

/-- Cauchy–Schwarz for finite families. -/
private lemma csw {ι : Type*} [Fintype ι] {ν : Measure E} {f g : ι → E → ℝ}
    (hf : ∀ i, Integrable (fun x => f i x ^ 2) ν) (hg : ∀ i, Integrable (fun x => g i x ^ 2) ν)
    (hfg : ∀ i, Integrable (fun x => f i x * g i x) ν) :
    (∑ i, ∫ x, f i x * g i x ∂ν) ^ 2 ≤
      (∑ i, ∫ x, f i x ^ 2 ∂ν) * ∑ i, ∫ x, g i x ^ 2 ∂ν := by
  refine quad fun t => ?_
  have : (∑ i, ∫ x, f i x ^ 2 ∂ν) - 2 * t * (∑ i, ∫ x, f i x * g i x ∂ν) +
      t ^ 2 * ∑ i, ∫ x, g i x ^ 2 ∂ν = ∑ i, ∫ x, (f i x - t * g i x) ^ 2 ∂ν := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : ∀ x, (f i x - t * g i x) ^ 2 = f i x ^ 2 - 2 * t * (f i x * g i x) +
        t ^ 2 * g i x ^ 2 := fun x => by ring
    simp_rw [e]
    have h2 : Integrable (fun x => f i x ^ 2 - 2 * t * (f i x * g i x)) ν :=
      (hf i).sub ((hfg i).const_mul _)
    rw [integral_add h2 ((hg i).const_mul _), integral_sub (hf i) ((hfg i).const_mul _),
      integral_const_mul, integral_const_mul]
  rw [this]
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _

private lemma int_sub_sq {P : Measure E} [IsProbabilityMeasure P] {F : E → ℝ} (h1 : Integrable F P)
    (h2 : Integrable (fun x => F x ^ 2) P) (β : ℝ) :
    ∫ x, (F x - β) ^ 2 ∂P = (∫ x, F x ^ 2 ∂P) - 2 * β * (∫ x, F x ∂P) + β ^ 2 := by
  have e : ∀ x, (F x - β) ^ 2 = F x ^ 2 - 2 * β * F x + β ^ 2 := fun x => by ring
  simp_rw [e]
  have h3 : Integrable (fun x => F x ^ 2 - 2 * β * F x) P := h2.sub (h1.const_mul _)
  rw [integral_add h3 (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul]
  simp

/-- The mean minimizes the second moment. -/
private lemma var_min {P : Measure E} [IsProbabilityMeasure P] {F : E → ℝ} (h1 : Integrable F P)
    (h2 : Integrable (fun x => F x ^ 2) P) (α : ℝ) :
    ∫ x, (F x - ∫ y, F y ∂P) ^ 2 ∂P ≤ ∫ x, (F x - α) ^ 2 ∂P := by
  rw [int_sub_sq h1 h2, int_sub_sq h1 h2]
  nlinarith [sq_nonneg ((∫ x, F x ∂P) - α)]

/-- Jensen's inequality for the square. -/
private lemma sq_int_le {P : Measure E} [IsProbabilityMeasure P] {F : E → ℝ} (h1 : Integrable F P)
    (h2 : Integrable (fun x => F x ^ 2) P) : (∫ x, F x ∂P) ^ 2 ≤ ∫ x, F x ^ 2 ∂P := by
  have h3 : 0 ≤ ∫ x, (F x - ∫ y, F y ∂P) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
  rw [int_sub_sq h1 h2] at h3
  linarith

private lemma mul_int_of_sq {ν : Measure E} {f g : E → ℝ} (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) (hf2 : Integrable (fun x => f x ^ 2) ν)
    (hg2 : Integrable (fun x => g x ^ 2) ν) : Integrable (fun x => f x * g x) ν :=
  ((memLp_two_iff_integrable_sq hf).mpr hf2).integrable_mul
    ((memLp_two_iff_integrable_sq hg).mpr hg2)

/-- Data for the static theory: a smooth, positive probability density with a uniformly convex
potential. -/
private structure Nice (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  pos : ∀ x, 0 < ρ x
  int : Integrable ρ
  one : ∫ x, ρ x = 1
  spos : 0 < s
  lc : ∀ x, ∀ b : Fin n → ℝ, ∑ i, ∑ j, pd i (fun y => pd j ρ y / ρ y) x * (b i * b j) ≤
      -s * ∑ i, b i ^ 2
  poin : ∀ U, TF U → ∫ x, (U x - ∫ y, U y * ρ y) ^ 2 * ρ x ≤ s⁻¹ * ∑ i, ∫ x, pd i U x ^ 2 * ρ x

variable {s : ℝ}

private lemma Nice.prob (h : Nice ρ s) : IsProbabilityMeasure (wm ρ) := by
  constructor
  unfold wm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.int (ae_of_all _ fun x => (h.pos x).le), h.one,
    ENNReal.ofReal_one]

private lemma Nice.int_TF (h : Nice ρ s) {W : E → ℝ} (hW : TF W) : Integrable W (wm ρ) := by
  rw [wm_integrable h.smooth.continuous h.pos]
  refine (hW.mul_left h.smooth).int.congr (ae_of_all _ fun x => ?_)
  dsimp only; ring

private lemma Nice.int_TF_sq (h : Nice ρ s) {W : E → ℝ} (hW : TF W) :
    Integrable (fun x => W x ^ 2) (wm ρ) := by
  simpa only [sq] using h.int_TF (hW.mul_left hW.1)

/-- An approximate solution `U` of the weighted Poisson equation with right-hand side `f`, with the
energy estimates that follow from Bochner's inequality. -/
private lemma poisson (h : Nice ρ s) {f : E → ℝ} (hfs : ContDiff ℝ ∞ f)
    (hf2 : Integrable (fun x => f x ^ 2) (wm ρ)) (hf0 : ∫ x, f x ∂wm ρ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U, TF U ∧ (∑ i, ∑ j, ∫ x, pd j (pd i U) x ^ 2 ∂wm ρ) + s * ∑ i, ∫ x, pd i U x ^ 2 ∂wm ρ ≤
        (√(∫ x, f x ^ 2 ∂wm ρ) + ε) ^ 2 ∧
      ∫ x, f x ^ 2 ∂wm ρ ≤ √(∫ x, f x ^ 2 ∂wm ρ) * ε + ∑ i, ∫ x, pd i f x * pd i U x ∂wm ρ ∧
      ∀ G, ContDiff ℝ ∞ G → Integrable (fun x => G x ^ 2) (wm ρ) → ∀ c,
        (∑ i, ∫ x, pd i G x * pd i U x ∂wm ρ) ^ 2 ≤
          (∫ x, (G x - c) ^ 2 ∂wm ρ) * (√(∫ x, f x ^ 2 ∂wm ρ) + ε) ^ 2 := by
  have hprob := h.prob
  have hρc := h.smooth.continuous
  have hpos := h.pos
  have hs := h.spos
  set ν := wm ρ with hν
  set V := ∫ x, f x ^ 2 ∂ν with hV
  have hV0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  obtain ⟨U, hU, hUε⟩ := solve h.smooth hpos h.int h.one (inv_nonneg.mpr hs.le) h.poin
    hfs.continuous ((wm_integrable hρc hpos _).mp hf2) (by rw [← wm_int hρc hpos, hf0]) hε
  set L : E → ℝ := fun x => KU ρ U x / ρ x with hL
  have hLs : ContDiff ℝ ∞ L := (hU.KU h.smooth).1.div h.smooth fun x => (hpos x).ne'
  have hLc : TF L := by
    have := (hU.KU h.smooth).mul_left (F := fun x => (ρ x)⁻¹)
      (h.smooth.inv fun x => (hpos x).ne')
    refine (funext fun x => ?_ : (fun x => (ρ x)⁻¹ * KU ρ U x) = L) ▸ this
    simp only [hL]; ring
  have hTi {W : E → ℝ} (hW : TF W) : Integrable W ν := h.int_TF hW
  have hTi2 {W : E → ℝ} (hW : TF W) : Integrable (fun x => W x ^ 2) ν := h.int_TF_sq hW
  rw [← wm_int hρc hpos fun x => (L x + f x) ^ 2] at hUε
  change ∫ x, (L x + f x) ^ 2 ∂ν < ε ^ 2 at hUε
  have hLK (G : E → ℝ) (hG : ContDiff ℝ ∞ G) : ∫ x, G x * L x ∂ν =
      -∑ i, ∫ x, pd i G x * pd i U x ∂ν := by
    rw [hν, wm_int hρc hpos]
    have : ∫ x, G x * L x * ρ x = ∫ x, G x * KU ρ U x := by
      congr 1; ext x
      simp only [hL]; have := (hpos x).ne'; field_simp
    rw [this, int_mul_KU h.smooth hG hU]
    congr 1
    simp_rw [wm_int hρc hpos]
    rw [← integral_finsetSum _ fun i _ => (wm_integrable hρc hpos _).mp
      (hTi ((hU.pd i).mul_left (pd_smooth hG i)))]
    simp_rw [Finset.sum_mul]
  have hsum : Integrable (fun x => (L x + f x) ^ 2) ν := by
    have := ((hTi2 hLc).add ((mul_int_of_sq hLs.continuous.aestronglyMeasurable
      hfs.continuous.aestronglyMeasurable (hTi2 hLc) hf2).const_mul 2)).add hf2
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]; ring
  set W := ∫ x, (L x + f x) ^ 2 ∂ν with hW
  have hW0 : 0 ≤ W := integral_nonneg fun x => sq_nonneg _
  have hWε : √W ≤ ε := by rw [Real.sqrt_le_left hε.le]; exact hUε.le
  have hfL := mul_int_of_sq hfs.continuous.aestronglyMeasurable
    hLs.continuous.aestronglyMeasurable hf2 (hTi2 hLc)
  have hfW : Integrable (fun x => f x * (L x + f x)) ν := mul_int_of_sq
    hfs.continuous.aestronglyMeasurable (hLs.continuous.add hfs.continuous).aestronglyMeasurable
    hf2 hsum
  have c1 := csw (ι := Unit) (ν := ν) (f := fun _ x => f x) (g := fun _ x => L x + f x)
    (fun _ => hf2) (fun _ => hsum) (fun _ => hfW)
  simp only [Finset.univ_unique, Finset.sum_singleton] at c1
  have c1' := Real.abs_le_sqrt c1
  rw [Real.sqrt_mul hV0] at c1'
  have hVW : √V * √W ≤ √V * ε := mul_le_mul_of_nonneg_left hWε (Real.sqrt_nonneg _)
  have e3 : ∫ x, f x * (L x + f x) ∂ν = (∫ x, f x * L x ∂ν) + V := by
    rw [hV, ← integral_add hfL hf2]
    congr 1; ext x; ring
  -- the energy of `L`
  have hℓ : ∫ x, L x ^ 2 ∂ν ≤ (√V + ε) ^ 2 := by
    have e4 : ∫ x, L x ^ 2 ∂ν = W + V - 2 * ∫ x, f x * (L x + f x) ∂ν := by
      have hsf : Integrable (fun x => (L x + f x) ^ 2 + f x ^ 2) ν := hsum.add hf2
      rw [hW, hV, ← integral_const_mul, ← integral_add hsum hf2,
        ← integral_sub hsf (hfW.const_mul 2)]
      congr 1; ext x; ring
    rw [e4]
    nlinarith [(abs_le.mp c1').1, Real.sq_sqrt hV0, Real.sq_sqrt hW0, Real.sqrt_nonneg W,
      Real.sqrt_nonneg V]
  refine ⟨U, hU, le_trans ?_ hℓ, ?_, fun G hG hG2 c => ?_⟩
  · have := bochner h.smooth hpos h.lc hU
    simp only [hν, wm_int hρc hpos]
    exact this
  · have : ∑ i, ∫ x, pd i f x * pd i U x ∂ν = V - ∫ x, f x * (L x + f x) ∂ν := by
      rw [e3, hLK f hfs]; ring
    rw [this]
    linarith [(abs_le.mp c1').2]
  · have hGi : Integrable G ν := ((memLp_two_iff_integrable_sq
      hG.continuous.aestronglyMeasurable).mpr hG2).integrable (by norm_num)
    have hGc : Integrable (fun x => (G x - c) ^ 2) ν := by
      have := (hG2.sub (hGi.const_mul (2 * c))).add (integrable_const (c ^ 2))
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hGcc : Continuous fun x => G x - c := hG.continuous.sub continuous_const
    have e1 : ∫ x, L x ∂ν = 0 := by
      have := hLK (fun _ => 1) contDiff_const
      simp only [one_mul] at this
      rw [this]
      simp [pd]
    have e2 : ∑ i, ∫ x, pd i G x * pd i U x ∂ν = -∫ x, (G x - c) * L x ∂ν := by
      simp_rw [sub_mul]
      rw [integral_sub (mul_int_of_sq hG.continuous.aestronglyMeasurable
        hLs.continuous.aestronglyMeasurable hG2 (hTi2 hLc)) ((hTi hLc).const_mul _),
        integral_const_mul, e1, hLK G hG]
      ring
    have c2 := csw (ι := Unit) (ν := ν) (f := fun _ x => G x - c) (g := fun _ => L)
      (fun _ => hGc) (fun _ => hTi2 hLc) (fun _ => mul_int_of_sq hGcc.aestronglyMeasurable
        hLs.continuous.aestronglyMeasurable hGc (hTi2 hLc))
    simp only [Finset.univ_unique, Finset.sum_singleton] at c2
    rw [e2, neg_sq]
    exact c2.trans (mul_le_mul_of_nonneg_left hℓ (integral_nonneg fun x => sq_nonneg _))

/-- One step of the bootstrap: a Poincaré constant `C` on test functions improves to
`(u + C) / (1 + C s)` on all smooth functions with finite energy. -/
private lemma boot (h : Nice ρ s) {u C : ℝ} (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hP : ∀ U, TF U → ∫ x, (U x - ∫ y, U y ∂wm ρ) ^ 2 ∂wm ρ ≤
      C * ∑ i, ∫ x, pd i U x ^ 2 ∂wm ρ)
    (h2 : Integrable (fun x => ‖x‖ ^ 2) (wm ρ))
    (hcov : ∀ b : E, ∫ x, (⟪b, x⟫ - ∫ y, ⟪b, y⟫ ∂wm ρ) ^ 2 ∂wm ρ ≤ u * ‖b‖ ^ 2)
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (hF2 : Integrable (fun x => F x ^ 2) (wm ρ))
    (hdF : ∀ i, Integrable (fun x => pd i F x ^ 2) (wm ρ)) :
    ∫ x, (F x - ∫ y, F y ∂wm ρ) ^ 2 ∂wm ρ ≤
      (u + C) / (1 + C * s) * ∑ i, ∫ x, pd i F x ^ 2 ∂wm ρ := by
  have hprob := h.prob
  have hρc := h.smooth.continuous
  have hpos := h.pos
  have hs := h.spos
  set ν := wm ρ with hν
  have hFi : Integrable F ν := ((memLp_two_iff_integrable_sq
    hF.continuous.aestronglyMeasurable).mpr hF2).integrable (by norm_num)
  set m := ∫ y, F y ∂ν with hm
  set f : E → ℝ := fun x => F x - m with hf
  have hfs : ContDiff ℝ ∞ f := hF.sub contDiff_const
  have hf2 : Integrable (fun x => f x ^ 2) ν := by
    have := (hF2.sub (hFi.const_mul (2 * m))).add (integrable_const (m ^ 2))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hf]; ring
  have hf0 : ∫ x, f x ∂ν = 0 := by
    rw [hf, integral_sub hFi (integrable_const _)]; simp [hm]
  set V := ∫ x, f x ^ 2 ∂ν with hV
  set Γ := ∑ i, ∫ x, pd i F x ^ 2 ∂ν with hΓ
  have hV0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
  set κ := (u + C) / (1 + C * s) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hpd (i) (x) : pd i f x = pd i F x := by
    unfold pd; rw [hf, fderiv_sub_const]
  -- the main estimate up to `ε`
  have key : ∀ ε > 0, V ≤ √V * ε + √(Γ * κ) * (√V + ε) := by
    intro ε hε
    obtain ⟨U, hU, hB, hE, hG⟩ := poisson h hfs hf2 hf0 hε
    have hTi {W : E → ℝ} (hW : TF W) : Integrable W ν := h.int_TF hW
    have hTi2 {W : E → ℝ} (hW : TF W) : Integrable (fun x => W x ^ 2) ν := h.int_TF_sq hW
    set ℓ := (√V + ε) ^ 2 with hℓ
    set D₁ := ∑ i, ∫ x, pd i U x ^ 2 ∂ν with hD₁
    set D₂ := ∑ i, ∑ j, ∫ x, pd j (pd i U) x ^ 2 ∂ν with hD₂
    have hℓ0 : 0 ≤ ℓ := sq_nonneg _
    have hD10 : 0 ≤ D₁ := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
    -- the mean of the gradient
    have hmean : ∑ i, (∫ x, pd i U x ∂ν) ^ 2 ≤ u * ℓ := by
      set b : E := WithLp.toLp 2 fun i => ∫ x, pd i U x ∂ν with hb
      have hbn : ‖b‖ ^ 2 = ∑ i, (∫ x, pd i U x ∂ν) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
      have hlin : ContDiff ℝ ∞ fun x : E => ⟪b, x⟫ := contDiff_const.inner ℝ contDiff_id
      have hlini : Integrable (fun x => ⟪b, x⟫ ^ 2) ν := by
        refine (h2.const_mul (‖b‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b x) 2
      have hpdb (i) (x : E) : pd i (fun x : E => ⟪b, x⟫) x = b i := by
        unfold pd
        have : HasFDerivAt (fun x : E => ⟪b, x⟫) (innerSL ℝ b) x := (innerSL ℝ b).hasFDerivAt
        rw [this.fderiv]
        simp [EuclideanSpace.inner_single_right]
      have h3 := hG _ hlin hlini (∫ y, ⟪b, y⟫ ∂ν)
      have e2 : ∑ i, ∫ x, pd i (fun x : E => ⟪b, x⟫) x * pd i U x ∂ν = ‖b‖ ^ 2 := by
        rw [hbn]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [hpdb, integral_const_mul]
        simp [hb, sq]
      rw [e2] at h3
      have h4 : (‖b‖ ^ 2) ^ 2 ≤ (u * ‖b‖ ^ 2) * ℓ :=
        h3.trans (mul_le_mul_of_nonneg_right (hcov b) hℓ0)
      rw [← hbn]
      rcases (sq_nonneg ‖b‖).eq_or_lt with h5 | h5
      · rw [← h5]; positivity
      · have : ‖b‖ ^ 2 * ‖b‖ ^ 2 ≤ (u * ℓ) * ‖b‖ ^ 2 := by nlinarith
        exact le_of_mul_le_mul_right this h5
    have hD1 : D₁ ≤ κ * ℓ := by
      have h3 (i) : ∫ x, pd i U x ^ 2 ∂ν ≤ C * (∑ j, ∫ x, pd j (pd i U) x ^ 2 ∂ν) +
          (∫ x, pd i U x ∂ν) ^ 2 := by
        have h4 := hP _ (hU.pd i)
        have h5 : ∫ x, (pd i U x - ∫ y, pd i U y ∂ν) ^ 2 ∂ν =
            (∫ x, pd i U x ^ 2 ∂ν) - (∫ x, pd i U x ∂ν) ^ 2 := by
          rw [int_sub_sq (hTi (hU.pd i)) (hTi2 (hU.pd i))]; ring
        linarith
      have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h3 i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
      have h5 : D₁ ≤ C * D₂ + u * ℓ := h4.trans (by linarith [hmean])
      have h6 : C * D₂ ≤ C * (ℓ - s * D₁) := mul_le_mul_of_nonneg_left (by linarith) hC
      rw [hκ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    have c4 := csw (ν := ν) (f := fun i x => pd i F x) (g := fun i x => pd i U x) hdF
      (fun i => hTi2 (hU.pd i)) (fun i => hTi ((hU.pd i).mul_left (pd_smooth hF i)))
    simp_rw [hpd] at hE
    have c5 : ∑ i, ∫ x, pd i F x * pd i U x ∂ν ≤ √(Γ * κ) * (√V + ε) := by
      refine (Real.le_sqrt_of_sq_le c4).trans ?_
      calc √(Γ * D₁) ≤ √(Γ * κ * ℓ) := by
            apply Real.sqrt_le_sqrt
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hD1 hΓ0
        _ = √(Γ * κ) * (√V + ε) := by
            rw [Real.sqrt_mul (by positivity), hℓ, Real.sqrt_sq (by positivity)]
    linarith
  -- let `ε → 0`
  have hlim : V ≤ √(Γ * κ) * √V := by
    have hc : Continuous fun ε : ℝ => √V * ε + √(Γ * κ) * (√V + ε) := by fun_prop
    have := ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0))
      (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)
    simpa using this
  rcases hV0.eq_or_lt with h5 | h5
  · change V ≤ _
    rw [← h5]; positivity
  · have hsV := Real.sqrt_pos.mpr h5
    have : √V * √V ≤ √(Γ * κ) * √V := by rw [Real.mul_self_sqrt hV0]; exact hlim
    have h6 : √V ≤ √(Γ * κ) := le_of_mul_le_mul_right this hsV
    have h7 : V ≤ Γ * κ := (Real.sqrt_le_sqrt_iff (by positivity)).mp h6
    change V ≤ _
    linarith

/-- **Improved Lichnerowicz inequality.** -/
private theorem lichnerowicz (h : Nice ρ s) {u : ℝ} (hu : 0 ≤ u)
    (h2 : Integrable (fun x => ‖x‖ ^ 2) (wm ρ))
    (hcov : ∀ b : E, ∫ x, (⟪b, x⟫ - ∫ y, ⟪b, y⟫ ∂wm ρ) ^ 2 ∂wm ρ ≤ u * ‖b‖ ^ 2)
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (hF2 : Integrable (fun x => F x ^ 2) (wm ρ))
    (hdF : ∀ i, Integrable (fun x => pd i F x ^ 2) (wm ρ)) :
    ∫ x, (F x - ∫ y, F y ∂wm ρ) ^ 2 ∂wm ρ ≤ √(u / s) * ∑ i, ∫ x, pd i F x ^ 2 ∂wm ρ := by
  have hs := h.spos
  have hρc := h.smooth.continuous
  let S : Set ℝ := {C | 0 ≤ C ∧ ∀ U, TF U → ∫ x, (U x - ∫ y, U y ∂wm ρ) ^ 2 ∂wm ρ ≤
      C * ∑ i, ∫ x, pd i U x ^ 2 ∂wm ρ}
  have hTi2 {W : E → ℝ} (hW : TF W) : Integrable (fun x => W x ^ 2) (wm ρ) := h.int_TF_sq hW
  have hne : s⁻¹ ∈ S := ⟨inv_nonneg.mpr hs.le, fun U hU => by
    simp only [wm_int hρc h.pos]; exact h.poin U hU⟩
  have hbd : BddBelow S := ⟨0, fun C hC => hC.1⟩
  set C₀ := sInf S with hC₀
  have hC0 : 0 ≤ C₀ := le_csInf ⟨_, hne⟩ fun C hC => hC.1
  have hmem : C₀ ∈ S := by
    refine ⟨hC0, fun U hU => ?_⟩
    have hG : 0 ≤ ∑ i, ∫ x, pd i U x ^ 2 ∂wm ρ :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨C, hC, hlt⟩ := exists_lt_of_csInf_lt (s := S) ⟨_, hne⟩
      (show sInf S < C₀ + ε / (1 + ∑ i, ∫ x, pd i U x ^ 2 ∂wm ρ) by
        rw [← hC₀]; linarith [show 0 < ε / (1 + ∑ i, ∫ x, pd i U x ^ 2 ∂wm ρ) by positivity])
    refine (hC.2 U hU).trans ((mul_le_mul_of_nonneg_right hlt.le hG).trans ?_)
    rw [add_mul]
    have : ε / (1 + ∑ i, ∫ x, pd i U x ^ 2 ∂wm ρ) * (∑ i, ∫ x, pd i U x ^ 2 ∂wm ρ) ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hboot : (u + C₀) / (1 + C₀ * s) ∈ S :=
    ⟨by positivity, fun U hU => boot h hC0 hu hmem.2 h2 hcov hU.1 (hTi2 hU)
      fun i => hTi2 (hU.pd i)⟩
  have hle : C₀ ≤ (u + C₀) / (1 + C₀ * s) := csInf_le hbd hboot
  rw [le_div_iff₀ (by positivity)] at hle
  have hsq : C₀ ^ 2 ≤ u / s := by
    rw [le_div_iff₀ hs]; nlinarith
  have hC1 : C₀ ≤ √(u / s) := Real.le_sqrt_of_sq_le hsq
  set C := √(u / s) with hCdef
  have hCS : ∀ U, TF U → ∫ x, (U x - ∫ y, U y ∂wm ρ) ^ 2 ∂wm ρ ≤
      C * ∑ i, ∫ x, pd i U x ^ 2 ∂wm ρ := fun U hU =>
    (hmem.2 U hU).trans (mul_le_mul_of_nonneg_right hC1
      (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _))
  have hfin := boot h (Real.sqrt_nonneg _) hu hCS h2 hcov hF hF2 hdF
  have e : (u + C) / (1 + C * s) = C := by
    have hc2 : C * C * s = u := by
      rw [Real.mul_self_sqrt (by positivity)]; field_simp
    have : 0 ≤ C := Real.sqrt_nonneg _
    rw [div_eq_iff (by positivity)]
    linarith
  rw [← hCdef, e] at hfin
  exact hfin

end

/-! ### Uniformly log-concave smooth densities

A density `ρ` for which `ρ * exp (s * ‖x‖ ^ 2 / 2)` is log-concave satisfies the hypotheses of the
static part.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {ρ : EuclideanSpace ℝ (Fin n) → ℝ} {s t : ℝ}

/-- symmetric first difference of a test function -/
private lemma tf_sym_diff {U : E → ℝ} (hU : TF U) : ∃ C, 0 ≤ C ∧ ∀ z w,
    U (z + w) - U (z - w) ≤ 2 * ⟪(WithLp.toLp 2 fun i => pd i U z : E), w⟫ + C * ‖w‖ ^ 2 := by
  have hf : ContDiff ℝ 1 (fderiv ℝ U) :=
    (hU.1.fderiv_right (m := ∞) (by simp)).of_le (by exact_mod_cast le_top)
  obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport (hU.2.fderiv (𝕜 := ℝ)) one_ne_zero
  have hT (z w : E) : ‖U (z + w) - U z - fderiv ℝ U z w‖ ≤ L * ‖w‖ * ‖w‖ := by
    have := (convex_closedBall z ‖w‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := U)
      (φ := fderiv ℝ U z) (C := L * ‖w‖) (x := z) (y := z + w)
      (fun x _ => sdiff hU.1 x) (fun x hx => by
        have h1 := hL.dist_le_mul x z
        rw [dist_eq_norm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) L.2))
      (Metric.mem_closedBall_self (norm_nonneg _)) (by simp [Metric.mem_closedBall])
    simpa using this
  refine ⟨2 * L, by positivity, fun z w => ?_⟩
  have hD : ⟪(WithLp.toLp 2 fun i => pd i U z : E), w⟫ = fderiv ℝ U z w := by
    have hw : w = ∑ i, w i • (EuclideanSpace.single i (1 : ℝ) : E) := by
      have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
      simpa using this.symm
    conv_rhs => rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [pd]
  have h1 := (abs_le.mp (hT z w)).2
  have h2 := (abs_le.mp (hT z (-w))).1
  rw [norm_neg, map_neg, ← sub_eq_add_neg] at h2
  rw [hD]
  nlinarith

private lemma tf_grad_norm {U : E → ℝ} (z : E) :
    ‖(WithLp.toLp 2 fun i => pd i U z : E)‖ ^ 2 = ∑ i, pd i U z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]

private lemma tf_grad_cont {U : E → ℝ} (hU : TF U) :
    Continuous fun z => (WithLp.toLp 2 fun i => pd i U z : E) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (hU.pd i).1.continuous)

private lemma tf_bdd {U : E → ℝ} (hU : TF U) : ∃ B, ∀ x, |U x| ≤ B :=
  hU.1.continuous.bounded_above_of_compact_support hU.2

/-- Poincaré inequality for test functions under a measure with the midpoint bound. -/
private lemma poin_TF {ν : Measure E} [IsProbabilityMeasure ν] (hs : 0 < s) (hν : MidpointBound ν s)
    {U : E → ℝ} (hU : TF U) :
    ∫ x, (U x - ∫ y, U y ∂ν) ^ 2 ∂ν ≤ s⁻¹ * ∑ i, ∫ x, pd i U x ^ 2 ∂ν := by
  obtain ⟨C, -, hexp⟩ := tf_sym_diff hU
  obtain ⟨B, hB⟩ := tf_bdd hU
  have hGs : HasCompactSupport fun z => (WithLp.toLp 2 fun i => pd i U z : E) := by
    refine (hU.2.fderiv (𝕜 := ℝ)).mono' ?_
    intro x hx
    refine subset_tsupport _ fun h => hx ?_
    ext i; simp [pd, h]
  obtain ⟨B', hB'⟩ := (tf_grad_cont hU).bounded_above_of_compact_support hGs
  have hbi {F : E → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ x, |F x| ≤ M) : Integrable F ν :=
    (integrable_const M).mono' hF.aestronglyMeasurable (ae_of_all _ fun x => hM x)
  have hUc := hU.1.continuous
  have h := poincare_of_midpoint hs hν hUc (tf_grad_cont hU) hB' hexp
    (hbi hUc hB) (hbi (M := B ^ 2) (hUc.pow 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2)
    fun τ => hbi (M := exp (|τ| * B)) (by fun_prop) fun x => by
      rw [abs_of_pos (exp_pos _)]
      apply exp_le_exp.mpr
      calc τ * U x ≤ |τ * U x| := le_abs_self _
        _ = |τ| * |U x| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  simp_rw [tf_grad_norm] at h
  rw [integral_finsetSum _ fun i _ => by
    obtain ⟨b, hb⟩ := tf_bdd (hU.pd i)
    exact hbi (M := b ^ 2) ((hU.pd i).1.continuous.pow 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2] at h
  rwa [inv_mul_eq_div]

/-- Uniform log-concavity gives the static data. -/
private theorem nice_of_lc (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ x, 0 < ρ x) (hint : Integrable ρ)
    (h1 : ∫ x, ρ x = 1) (hs : 0 < s)
    (hlc : IsLogConcaveDensity fun x => ρ x * exp (s * ‖x‖ ^ 2 / 2)) : Nice ρ s := by
  have hρc := hρ.continuous
  refine ⟨hρ, hpos, hint, h1, hs, fun x b => ?_, fun U hU => ?_⟩
  · -- second derivative of the concave function `log ρ + s |x|²/2` along `b`
    set v : E := WithLp.toLp 2 b with hv
    have hθ (j) : ContDiff ℝ ∞ (fun x => pd j ρ x / ρ x) :=
      (pd_smooth hρ j).div hρ fun x => (hpos x).ne'
    let Φ (h : ℝ) : ℝ := log (ρ (x + h • v)) + s * ‖x + h • v‖ ^ 2 / 2
    let Φ' (h : ℝ) : ℝ := (∑ j, b j * (pd j ρ (x + h • v) / ρ (x + h • v))) +
      s * (⟪x, v⟫ + h * ‖v‖ ^ 2)
    have hline (h : ℝ) : HasDerivAt (fun h : ℝ => x + h • v) v h := by
      simpa using ((hasDerivAt_id h).smul_const v).const_add x
    have hdir {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (h : ℝ) :
        HasDerivAt (fun h : ℝ => F (x + h • v)) (∑ j, b j * pd j F (x + h • v)) h := by
      have h2 := ((sdiff hF (x + h • v)).hasFDerivAt).comp_hasDerivAt h (hline h)
      refine h2.congr_deriv ?_
      have hw : v = ∑ i, b i • (EuclideanSpace.single i (1 : ℝ) : E) := by
        have := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
        simpa [hv] using this.symm
      conv_lhs => rw [hw, map_sum]
      simp only [map_smul, smul_eq_mul, pd, ← hw]
    have hnorm (h : ℝ) : ‖x + h • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * h * ⟪x, v⟫ + h ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, norm_eq_abs, sq_abs]; ring
    have hΦ (h : ℝ) : HasDerivAt Φ (Φ' h) h := by
      have h2 := (hdir hρ h).log (hpos _).ne'
      have h3 : HasDerivAt (fun h : ℝ => s * ‖x + h • v‖ ^ 2 / 2)
          (s * (⟪x, v⟫ + h * ‖v‖ ^ 2)) h := by
        simp_rw [hnorm]
        refine ((((((hasDerivAt_id' h).const_mul 2).mul_const ⟪x, v⟫).const_add (‖x‖ ^ 2)).add
          ((hasDerivAt_pow 2 h).mul_const (‖v‖ ^ 2))).const_mul s).div_const 2 |>.congr_deriv ?_
        push_cast; ring
      refine (h2.add h3).congr_deriv ?_
      simp only [Φ', Finset.sum_div, mul_div_assoc]
    have hΦ' : HasDerivAt Φ' ((∑ j, b j * ∑ i, b i * pd i (fun y => pd j ρ y / ρ y) x) +
        s * ‖v‖ ^ 2) 0 := by
      have h2 : HasDerivAt (fun h : ℝ => ∑ j, b j * (pd j ρ (x + h • v) / ρ (x + h • v)))
          (∑ j, b j * ∑ i, b i * pd i (fun y => pd j ρ y / ρ y) x) 0 := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        have := (hdir (hθ j) 0).const_mul (b j)
        simpa using this
      refine (h2.add ((((hasDerivAt_id' (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add
        ⟪x, v⟫).const_mul s)).congr_deriv ?_
      ring
    have hJ := J2.of_deriv hΦ hΦ'
    set β := (∑ j, b j * ∑ i, b i * pd i (fun y => pd j ρ y / ρ y) x) + s * ‖v‖ ^ 2 with hβ
    -- midpoint concavity
    have hmid (h : ℝ) : Φ h + Φ (-h) ≤ 2 * Φ 0 := by
      have h2 := hlc.2.2 (x + h • v) (x + (-h) • v) (1 / 2) (by norm_num) (by norm_num)
      have h3 : (1 - 1 / 2 : ℝ) • (x + h • v) + (1 / 2 : ℝ) • (x + (-h) • v) = x := by
        module
      rw [h3] at h2
      simp only [Real.rpow_eq_pow] at h2
      set P := ρ (x + h • v) * exp (s * ‖x + h • v‖ ^ 2 / 2) with hP
      set Q := ρ (x + (-h) • v) * exp (s * ‖x + (-h) • v‖ ^ 2 / 2) with hQ
      have hP0 : 0 < P := mul_pos (hpos _) (exp_pos _)
      have hQ0 : 0 < Q := mul_pos (hpos _) (exp_pos _)
      have h4 := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hP0 _)
        (Real.rpow_pos_of_pos hQ0 _)) h2
      rw [Real.log_mul (Real.rpow_pos_of_pos hP0 _).ne' (Real.rpow_pos_of_pos hQ0 _).ne',
        Real.log_rpow hP0, Real.log_rpow hQ0] at h4
      have e1 : log P = Φ h := by rw [hP, Real.log_mul (hpos _).ne' (exp_pos _).ne', log_exp]
      have e2 : log Q = Φ (-h) := by rw [hQ, Real.log_mul (hpos _).ne' (exp_pos _).ne', log_exp]
      have e3 : log (ρ x * exp (s * ‖x‖ ^ 2 / 2)) = Φ 0 := by
        rw [Real.log_mul (hpos _).ne' (exp_pos _).ne', log_exp]; simp [Φ]
      rw [e1, e2, e3] at h4
      linarith
    have hβ0 : β ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hJ (ε / 2) (by positivity))
      have a1 := hball (y := δ / 2) (by simp [abs_of_pos hδ]; linarith)
      have a2 := hball (y := -(δ / 2)) (by simp [abs_of_pos hδ]; linarith)
      have a3 := hmid (δ / 2)
      have h2 : 0 < (δ / 2) ^ 2 := by positivity
      have a1' := (abs_le.mp a1).1
      have a2' := (abs_le.mp a2).1
      have : β * (δ / 2) ^ 2 ≤ ε * (δ / 2) ^ 2 := by nlinarith
      linarith [le_of_mul_le_mul_right this h2]
    have hvn : ‖v‖ ^ 2 = ∑ i, b i ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
    rw [hvn] at hβ
    have : ∑ i, ∑ j, pd i (fun y => pd j ρ y / ρ y) x * (b i * b j) =
        ∑ j, b j * ∑ i, b i * pd i (fun y => pd j ρ y / ρ y) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    linarith
  · -- Poincaré from the midpoint bound
    set P : E → ℝ := fun x => ρ x * exp (s * ‖x‖ ^ 2 / 2) with hP
    have hm := hlc.midpointBound_tilted (μ := volume.withDensity fun x => ENNReal.ofReal (P x))
      rfl 0 s
    have hPc : Continuous P := by fun_prop
    have hP0 (x) : 0 < P x := mul_pos (hpos _) (exp_pos _)
    have e1 (x : E) : exp (shellTilt 0 s x) * P x = ρ x := by
      simp only [shellTilt, hP, inner_zero_left, zero_sub]
      rw [mul_comm (ρ x), ← mul_assoc, ← exp_add]
      simp
    have e2 : ∫ x, exp (shellTilt 0 s x)
        ∂volume.withDensity (fun x => ENNReal.ofReal (P x)) = 1 := by
      change ∫ x, _ ∂wm P = 1
      rw [wm_int hPc hP0]
      simp_rw [e1]; exact h1
    have e3 : (volume.withDensity fun x => ENNReal.ofReal (P x)).tilted (shellTilt 0 s) = wm ρ := by
      unfold Measure.tilted wm
      rw [e2, ← withDensity_mul _ hPc.measurable.ennreal_ofReal (by
        unfold shellTilt; fun_prop)]
      congr 1; ext x
      simp only [Pi.mul_apply, div_one]
      rw [← ENNReal.ofReal_mul (hP0 x).le, mul_comm, e1]
    rw [e3] at hm
    have : IsProbabilityMeasure (wm ρ) := by
      constructor
      unfold wm
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (hpos x).le), h1,
        ENNReal.ofReal_one]
    have := poin_TF hs hm hU
    simpa only [wm_int hρc hpos] using this

end

/-! ### Gaussian convolution of a compactly supported measure

For `t > 0`, `sm t m` is the density of the sum of a random vector with law `m` and an independent
centred Gaussian vector with covariance `1 / t`.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {s t : ℝ}

private lemma pow_four_le (ht : 0 < t) (z : E) :
    ‖z‖ ^ 4 * exp (-t * ‖z‖ ^ 2 / 2) ≤ 32 / t ^ 2 * exp (-t / 4 * ‖z‖ ^ 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := t * ‖z‖ ^ 2 / 4) (by positivity)
  have h2 : (t * ‖z‖ ^ 2 / 4) ^ 2 / 2 ≤ exp (t * ‖z‖ ^ 2 / 4) := by
    have : 0 ≤ t * ‖z‖ ^ 2 / 4 := by positivity
    linarith
  have h3 : ‖z‖ ^ 4 ≤ 32 / t ^ 2 * exp (t * ‖z‖ ^ 2 / 4) := by
    calc ‖z‖ ^ 4 = 32 / t ^ 2 * ((t * ‖z‖ ^ 2 / 4) ^ 2 / 2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc _ ≤ 32 / t ^ 2 * exp (t * ‖z‖ ^ 2 / 4) * exp (-t * ‖z‖ ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

private lemma gauss_int (ht : 0 < t) : Integrable fun z : E => exp (-t * ‖z‖ ^ 2) := by
  have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (t : ℂ))
    (by simpa using ht) 0 0).re
  refine this.congr (ae_of_all _ fun z => ?_)
  simp only [zero_mul, add_zero]
  change (Complex.exp _).re = _
  rw [show -(t : ℂ) * (‖z‖ : ℂ) ^ 2 = ((-t * ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_ofReal_re]

/-- unnormalized Gaussian -/
private noncomputable def g0 (t : ℝ) (z : E) : ℝ := exp (-t * ‖z‖ ^ 2 / 2)

private lemma g0_cont (t : ℝ) : Continuous (g0 t : E → ℝ) := by unfold g0; fun_prop
private lemma g0_pos (t : ℝ) (z : E) : 0 < g0 t z := exp_pos _

private lemma g0_int (ht : 0 < t) : Integrable (g0 t : E → ℝ) := by
  refine (gauss_int (n := n) (half_pos ht)).congr (ae_of_all _ fun z => ?_)
  unfold g0; dsimp only; congr 1; ring

private lemma g0_int4 (ht : 0 < t) : Integrable fun z : E => ‖z‖ ^ 4 * g0 t z := by
  refine ((gauss_int (n := n) (t := t / 4) (by positivity)).const_mul (32 / t ^ 2)).mono'
    ((by have := g0_cont (n := n) t; fun_prop : Continuous _).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (g0_pos t z).le)]
  refine (pow_four_le ht z).trans (le_of_eq ?_)
  congr 2; ring

/-- The integral of the unnormalized Gaussian. -/
private noncomputable def Zt (n : ℕ) (t : ℝ) : ℝ := ∫ z : EuclideanSpace ℝ (Fin n), g0 t z

private lemma Zt_pos (ht : 0 < t) : 0 < Zt n t := by
  unfold Zt
  exact integral_exp_pos (f := fun z : E => -t * ‖z‖ ^ 2 / 2) (g0_int ht)

/-- normalized Gaussian density for `t > 0` -/
private noncomputable def gd1 (t : ℝ) (z : E) : ℝ := (Zt n t)⁻¹ * g0 t z

private lemma gd1_cont (t : ℝ) : Continuous (gd1 t : E → ℝ) := continuous_const.mul (g0_cont t)
private lemma gd1_pos (ht : 0 < t) (z : E) : 0 < gd1 t z :=
  mul_pos (inv_pos.mpr (Zt_pos ht)) (g0_pos t z)
private lemma gd1_int (ht : 0 < t) : Integrable (gd1 t : E → ℝ) := (g0_int ht).const_mul _
private lemma gd1_one (ht : 0 < t) : ∫ z : E, gd1 t z = 1 := by
  unfold gd1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (Zt_pos ht).ne'

private lemma wm_prob {ρ : E → ℝ} (hpos : ∀ x, 0 < ρ x) (hint : Integrable ρ) (h1 : ∫ x, ρ x = 1) :
    IsProbabilityMeasure (wm ρ) := by
  constructor
  unfold wm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => (hpos x).le), h1,
    ENNReal.ofReal_one]

/-- the Gaussian measure for `t > 0` -/
private noncomputable def gm (n : ℕ) (t : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) := wm (gd1 t)

private lemma gm_prob (ht : 0 < t) : IsProbabilityMeasure (gm n t) :=
  wm_prob (gd1_pos ht) (gd1_int ht) (gd1_one ht)

private lemma gm_int4 (ht : 0 < t) : Integrable (fun z : E => ‖z‖ ^ 4) (gm n t) := by
  unfold gm
  rw [wm_integrable (gd1_cont t) (gd1_pos ht)]
  refine ((g0_int4 ht).const_mul (Zt n t)⁻¹).congr (ae_of_all _ fun z => ?_)
  unfold gd1; dsimp only; ring

private lemma gm_int_of_le (ht : 0 < t) {F : E → ℝ} (hF : Continuous F) {A : ℝ}
    (hA : ∀ z, |F z| ≤ A * (1 + ‖z‖ ^ 4)) : Integrable F (gm n t) := by
  have := gm_prob (n := n) ht
  exact (((integrable_const 1).add (gm_int4 ht)).const_mul A).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun z => by simpa using hA z)

private lemma gm_mean (ht : 0 < t) (b : E) : ∫ z, ⟪b, z⟫ ∂gm n t = 0 := by
  unfold gm
  rw [wm_int (gd1_cont t) (gd1_pos ht)]
  have h := integral_neg_eq_self (fun z : E => ⟪b, z⟫ * gd1 t z) volume
  have e : ∀ z : E, ⟪b, -z⟫ * gd1 t (-z) = -(⟪b, z⟫ * gd1 t z) := fun z => by
    simp [gd1, g0, inner_neg_right]
  simp_rw [e, integral_neg] at h
  linarith

private lemma abs_le_four (x : ℝ) : x ^ 2 ≤ 1 + x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 1)]

private lemma gm_second (ht : 0 < t) (b : E) : ∫ z, ⟪b, z⟫ ^ 2 ∂gm n t = ‖b‖ ^ 2 / t := by
  have h2 : Integrable (fun z : E => ⟪b, z⟫ ^ 2) (gm n t) := by
    refine gm_int_of_le ht (by fun_prop) (A := ‖b‖ ^ 2) fun z => ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |⟪b, z⟫| ^ 2 ≤ (‖b‖ * ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b z) 2
      _ = ‖b‖ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le_four ‖z‖) (sq_nonneg _)
  have h2' : Integrable fun z : E => ⟪b, z⟫ ^ 2 * gd1 t z :=
    (wm_integrable (gd1_cont t) (gd1_pos ht) _).mp h2
  have hgs : ContDiff ℝ ∞ (gd1 t : E → ℝ) := by
    unfold gd1 g0
    exact contDiff_const.mul (((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 2).exp)
  have hls : ContDiff ℝ ∞ fun z : E => ⟪b, z⟫ := contDiff_const.inner ℝ contDiff_id
  have hd (z : E) : fderiv ℝ (gd1 t : E → ℝ) z b = -t * ⟪b, z⟫ * gd1 t z := by
    have h3 : HasFDerivAt (fun z : E => ‖z‖ ^ 2) (2 • (innerSL ℝ z)) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have h4 : HasFDerivAt (gd1 t : E → ℝ) ((Zt n t)⁻¹ • (exp (-t * ‖z‖ ^ 2 / 2) •
        ((2 : ℝ)⁻¹ • ((-t) • (2 • innerSL ℝ z))))) z := by
      have h5 := ((h3.const_mul (-t)).mul_const (2 : ℝ)⁻¹).exp.const_mul (Zt n t)⁻¹
      simp only [← div_eq_mul_inv] at h5
      exact h5
    rw [h4.fderiv]
    simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      real_inner_comm b z, gd1, g0]
    push_cast; ring
  have hd2 (z : E) : fderiv ℝ (fun z : E => ⟪b, z⟫) z b = ‖b‖ ^ 2 := by
    have : HasFDerivAt (fun x : E => ⟪b, x⟫) (innerSL ℝ b) z := (innerSL ℝ b).hasFDerivAt
    rw [this.fderiv]; simp
  have hgli : Integrable fun z : E => ⟪b, z⟫ * gd1 t z := by
    refine (wm_integrable (gd1_cont t) (gd1_pos ht) _).mp ?_
    refine gm_int_of_le ht (by fun_prop) (A := ‖b‖) fun z => ?_
    refine (abs_real_inner_le_norm b z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    nlinarith [abs_le_four ‖z‖, sq_nonneg (‖z‖ - 1), norm_nonneg z,
      pow_nonneg (norm_nonneg z) 4]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E))
    (f := fun z : E => ⟪b, z⟫) (g := gd1 t) (v := b)
    (by simp_rw [hd2]; exact (gd1_int ht).const_mul _)
    (by
      simp_rw [hd]
      refine (h2'.const_mul (-t)).congr (ae_of_all _ fun z => ?_)
      dsimp only; ring) hgli
    (fun z _ => sdiff hls z) (fun z _ => sdiff hgs z)
  simp_rw [hd, hd2, integral_const_mul, gd1_one ht, mul_one] at h
  have e : ∀ z : E, ⟪b, z⟫ * (-t * ⟪b, z⟫ * gd1 t z) = -t * (⟪b, z⟫ ^ 2 * gd1 t z) :=
    fun z => by ring
  simp_rw [e, integral_const_mul] at h
  unfold gm
  rw [wm_int (gd1_cont t) (gd1_pos ht), eq_div_iff ht.ne']
  linarith

/-- the smoothed density -/
private noncomputable def sm (t : ℝ) (m : Measure (EuclideanSpace ℝ (Fin n))) (x : E) : ℝ :=
  ∫ y, gd1 t (x - y) ∂m

variable {m : Measure (EuclideanSpace ℝ (Fin n))} {R : ℝ}

section
variable [IsFiniteMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
include hm

/-- Laplace transforms of compactly supported measures are smooth. -/
private lemma laplace_smooth (k : ℕ) : ∀ {f : E → ℝ}, Continuous f →
    ContDiff ℝ k fun x => ∫ y, exp (t * ⟪x, y⟫) * f y ∂m := by
  have hder {f : E → ℝ} (hf : Continuous f) (x : E) :
      HasFDerivAt (fun x => ∫ y, exp (t * ⟪x, y⟫) * f y ∂m)
        (∫ y, (exp (t * ⟪x, y⟫) * f y * t) • innerSL ℝ y ∂m) x := by
    have hG : Continuous fun p : E × E => (exp (t * ⟪p.1, p.2⟫) * f p.2 * t) • innerSL ℝ p.2 := by
      fun_prop
    obtain ⟨M, hM⟩ := ((isCompact_closedBall x 1).prod (isCompact_closedBall (0 : E) R)
      ).exists_bound_of_continuousOn hG.continuousOn
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => M)
      (F' := fun x y => (exp (t * ⟪x, y⟫) * f y * t) • innerSL ℝ y)
      (Metric.closedBall_mem_nhds x one_pos)
      (Eventually.of_forall fun x => (by fun_prop : Continuous _).aestronglyMeasurable)
      (cint hm (by fun_prop)) (by fun_prop : Continuous _).aestronglyMeasurable ?_
      (integrable_const M) (ae_of_all _ fun y z _ => ?_)
    · filter_upwards [hm] with y hy using fun z hz => hM (z, y) ⟨hz, hy⟩
    · have h1 : HasFDerivAt (fun x : E => ⟪x, y⟫) (innerSL ℝ y) z := by
        have : HasFDerivAt (fun x : E => ⟪y, x⟫) (innerSL ℝ y) z := (innerSL ℝ y).hasFDerivAt
        simpa only [real_inner_comm] using this
      refine ((h1.const_mul t).exp.mul_const (f y)).congr_fderiv ?_
      ext v; simp; ring
  induction k with
  | zero =>
    intro f hf
    simp only [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (hder hf x).continuousAt
  | succ k ih =>
    intro f hf
    push_cast
    rw [contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (hder hf x).differentiableAt, fun h => by simp at h, fun v => ?_⟩
    have := ih (f := fun y => t * ⟪y, v⟫ * f y) (by fun_prop)
    convert this using 2 with x
    rw [(hder hf x).fderiv, ContinuousLinearMap.integral_apply]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul]
      ring
    · have hG : Continuous fun y : E => (exp (t * ⟪x, y⟫) * f y * t) • innerSL ℝ y := by fun_prop
      have hi := hG.continuousOn.integrableOn_compact (μ := m) (isCompact_closedBall 0 R)
      rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi

omit [IsFiniteMeasure m] hm in
private lemma sm_eq (x : E) : sm t m x = (Zt n t)⁻¹ * exp (-t * ‖x‖ ^ 2 / 2) *
    ∫ y, exp (t * ⟪x, y⟫) * exp (-t * ‖y‖ ^ 2 / 2) ∂m := by
  unfold sm gd1 g0
  rw [integral_const_mul (Zt n t)⁻¹, mul_assoc,
    ← integral_const_mul (exp (-t * ‖x‖ ^ 2 / 2))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← exp_add, ← exp_add, norm_sub_sq_real]
  congr 1; ring

private lemma sm_smooth : ContDiff ℝ ∞ (sm t m) := by
  have h : ContDiff ℝ ∞ fun x : E => ∫ y, exp (t * ⟪x, y⟫) * exp (-t * ‖y‖ ^ 2 / 2) ∂m :=
    contDiff_infty.mpr fun k => laplace_smooth hm k (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun x : E => (Zt n t)⁻¹ * exp (-t * ‖x‖ ^ 2 / 2) :=
    contDiff_const.mul (((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const 2).exp)
  rw [show sm t m = fun x => _ from funext sm_eq]
  exact h2.mul h

private lemma sm_pos [NeZero m] (ht : 0 < t) (x : E) : 0 < sm t m x := by
  rw [sm_eq]
  refine mul_pos (mul_pos (inv_pos.mpr (Zt_pos ht)) (exp_pos _)) ?_
  simp_rw [← exp_add]
  exact integral_exp_pos (cint hm (by fun_prop))

end

/-- The smoothed density is the density of the sum with an independent Gaussian. -/
private lemma sm_conv [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (ht : 0 < t) :
    wm (sm t m) = (m.prod (gm n t)).map fun p => p.1 + p.2 := by
  have := gm_prob (n := n) ht
  have hgmeas : Measurable fun z : E => ENNReal.ofReal (gd1 t z) :=
    (gd1_cont t).measurable.ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop), lintegral_prod _ (by fun_prop)]
  have e1 (y : E) : ∫⁻ z, F (y + z) ∂gm n t = ∫⁻ x, F x * ENNReal.ofReal (gd1 t (x - y)) := by
    unfold gm wm
    rw [lintegral_withDensity_eq_lintegral_mul _ hgmeas (by fun_prop)]
    rw [← lintegral_add_left_eq_self (fun x => F x * ENNReal.ofReal (gd1 t (x - y))) y]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, add_sub_cancel_left, mul_comm]
  simp_rw [e1]
  have hF2 : Measurable fun p : E × E => F p.2 * ENNReal.ofReal (gd1 t (p.2 - p.1)) := by
    refine (hF.comp measurable_snd).mul (hgmeas.comp (measurable_snd.sub measurable_fst))
  rw [lintegral_lintegral_swap hF2.aemeasurable]
  unfold wm
  rw [lintegral_withDensity_eq_lintegral_mul _
    (sm_smooth (t := t) hm).continuous.measurable.ennreal_ofReal hF]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  have hc : Continuous fun y : E => gd1 t (x - y) := (gd1_cont t).comp (by fun_prop)
  rw [lintegral_const_mul _ hc.measurable.ennreal_ofReal, mul_comm]
  congr 1
  unfold sm
  exact ofReal_integral_eq_lintegral_ofReal (cint hm hc) (ae_of_all _ fun y => (gd1_pos ht _).le)

end

/-! ### The variance of quadratic forms

The improved Lichnerowicz inequality for the smoothed law, applied to a quadratic form, gives a
bound for the original law in the limit of vanishing smoothing.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {s t R : ℝ} {m : Measure (EuclideanSpace ℝ (Fin n))}

/-- the uniform convexity parameter after smoothing -/
private noncomputable def st (s t : ℝ) : ℝ := s * t / (s + t)

private lemma st_pos (hs : 0 < s) (ht : 0 < t) : 0 < st s t := by unfold st; positivity

/-- integrals against the smoothed measure -/
private lemma sm_nice [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (hs : 0 < s)
    (ht : 0 < t)
    (hlc : IsLogConcaveDensity fun x => sm t m x * exp (st s t * ‖x‖ ^ 2 / 2)) :
    Nice (sm t m) (st s t) := by
  have := gm_prob (n := n) ht
  have hsm := sm_smooth (t := t) hm
  have hpos := sm_pos hm ht
  have hp : IsProbabilityMeasure (wm (sm t m)) := by
    rw [sm_conv hm ht]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h1 : ∫⁻ x, ENNReal.ofReal (sm t m x) = 1 := by
    have := hp.measure_univ
    unfold wm at this
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hint : Integrable (sm t m) := by
    refine ⟨hsm.continuous.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (hpos x).le), h1]
    exact ENNReal.one_lt_top
  refine nice_of_lc hsm hpos hint ?_ (st_pos hs ht) hlc
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (hpos x).le)
    hsm.continuous.aestronglyMeasurable, h1, ENNReal.toReal_one]

/-- functions of moderate growth are integrable on the product space -/
private lemma prod_int [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (ht : 0 < t)
    {F : E × E → ℝ} (hF : Continuous F) {A : ℝ}
    (hA : ∀ y ∈ Metric.closedBall (0 : E) R, ∀ z, |F (y, z)| ≤ A * (1 + ‖z‖ ^ 4)) :
    Integrable F (m.prod (gm n t)) := by
  have := gm_prob (n := n) ht
  have h1 : Integrable (fun p : E × E => A * (1 + ‖p.2‖ ^ 4)) (m.prod (gm n t)) :=
    (((integrable_const 1).add (gm_int4 ht)).const_mul A).comp_snd m
  refine h1.mono' hF.aestronglyMeasurable ?_
  have h2 : ∀ᵐ p ∂m.prod (gm n t), p.1 ∈ Metric.closedBall (0 : E) R :=
    Measure.quasiMeasurePreserving_fst.ae hm
  filter_upwards [h2] with p hp using hA _ hp _

/-- growth of the sum -/
private lemma four_add {R : ℝ} {y z : E} (hy : y ∈ Metric.closedBall (0 : E) R) :
    1 + ‖y + z‖ ^ 4 ≤ (1 + 8 * R ^ 4 + 8) * (1 + ‖z‖ ^ 4) := by
  have hy' : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall] using hy
  have hR : 0 ≤ R := (norm_nonneg y).trans hy'
  have h1 : ‖y + z‖ ≤ R + ‖z‖ := (norm_add_le _ _).trans (by linarith)
  have h2 : ‖y + z‖ ^ 4 ≤ (R + ‖z‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) h1 4
  have h3 : (R + ‖z‖) ^ 4 ≤ 8 * (R ^ 4 + ‖z‖ ^ 4) := by
    have hz := norm_nonneg z
    have e1 : (R + ‖z‖) ^ 2 ≤ 2 * (R ^ 2 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (R - ‖z‖)]
    calc (R + ‖z‖) ^ 4 = ((R + ‖z‖) ^ 2) ^ 2 := by ring
      _ ≤ (2 * (R ^ 2 + ‖z‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) e1 2
      _ ≤ _ := by nlinarith [sq_nonneg (R ^ 2 - ‖z‖ ^ 2)]
  have h4 : 0 ≤ R ^ 4 * ‖z‖ ^ 4 := by positivity
  have h5 : 0 ≤ ‖z‖ ^ 4 := by positivity
  nlinarith

private lemma sm_transfer [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (ht : 0 < t)
    {F : E → ℝ} (hF : Continuous F) {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ x, |F x| ≤ A * (1 + ‖x‖ ^ 4)) :
    Integrable F (wm (sm t m)) ∧ Integrable (fun p : E × E => F (p.1 + p.2)) (m.prod (gm n t)) ∧
    ∫ x, F x ∂wm (sm t m) = ∫ y, ∫ z, F (y + z) ∂gm n t ∂m := by
  have := gm_prob (n := n) ht
  have h1 : Integrable (fun p : E × E => F (p.1 + p.2)) (m.prod (gm n t)) := by
    refine prod_int hm ht (by fun_prop) (A := A * (1 + 8 * R ^ 4 + 8)) fun y hy z => ?_
    refine (hA _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (four_add hy) hA0
  have h2 : Integrable F ((m.prod (gm n t)).map fun p => p.1 + p.2) := by
    rw [integrable_map_measure hF.aestronglyMeasurable (by fun_prop)]
    exact h1
  refine ⟨by rwa [sm_conv hm ht], h1, ?_⟩
  rw [sm_conv hm ht, integral_map (by fun_prop) hF.aestronglyMeasurable, integral_prod _ h1]

/-- the linear forms attached to a matrix -/
private noncomputable def lf (q : Fin n → Fin n → ℝ) (i : Fin n) (x : E) : ℝ := ∑ j, q i j * x j

/-- quadratic form -/
private noncomputable def qdf (q : Fin n → Fin n → ℝ) (x : E) : ℝ := ∑ i, x i * lf q i x

private lemma lf_cont (q : Fin n → Fin n → ℝ) (i : Fin n) : Continuous (lf q i) := by
  unfold lf; fun_prop
private lemma qdf_cont (q : Fin n → Fin n → ℝ) : Continuous (qdf q) := by
  have := lf_cont q; unfold qdf; fun_prop

private lemma coord_le (x : E) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  rwa [Real.norm_eq_abs] at this

private lemma lf_le (q : Fin n → Fin n → ℝ) (i : Fin n) (x : E) : |lf q i x| ≤
    (∑ j, |q i j|) * ‖x‖ := by
  unfold lf
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (coord_le x j) (abs_nonneg _)

private lemma qdf_le (q : Fin n → Fin n → ℝ) (x : E) : |qdf q x| ≤
    (∑ i, ∑ j, |q i j|) * ‖x‖ ^ 2 := by
  unfold qdf
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  calc |x i| * |lf q i x| ≤ ‖x‖ * ((∑ j, |q i j|) * ‖x‖) :=
        mul_le_mul (coord_le x i) (lf_le q i x) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by ring

private lemma lf_add (q : Fin n → Fin n → ℝ) (i : Fin n) (x y : E) :
    lf q i (x + y) = lf q i x + lf q i y := by
  simp only [lf, PiLp.add_apply, mul_add, Finset.sum_add_distrib]

private lemma lf_inner (q : Fin n → Fin n → ℝ) (i : Fin n) (x : E) :
    lf q i x = ⟪(WithLp.toLp 2 (q i) : E), x⟫ := by
  simp only [lf, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

private lemma qdf_add {q : Fin n → Fin n → ℝ} (hq : ∀ i j, q i j = q j i) (x y : E) :
    qdf q (x + y) = qdf q x + 2 * ⟪(WithLp.toLp 2 fun i => lf q i x : E), y⟫ + qdf q y := by
  have e : ∑ i, x i * lf q i y = ∑ i, y i * lf q i x := by
    simp only [lf, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hq]; ring
  have e2 : ⟪(WithLp.toLp 2 fun i => lf q i x : E), y⟫ = ∑ i, y i * lf q i x := by
    simp [PiLp.inner_apply]
  rw [e2]
  simp only [qdf, lf_add, PiLp.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [e]; ring

private lemma pd_qdf {q : Fin n → Fin n → ℝ} (hq : ∀ i j, q i j = q j i) (i : Fin n) (x : E) :
    pd i (qdf q) x = 2 * lf q i x := by
  have hl (j) (x : E) :
      HasFDerivAt (lf q j) (∑ k, q j k • (EuclideanSpace.proj k : E →L[ℝ] ℝ)) x := by
    unfold lf
    refine HasFDerivAt.fun_sum fun k _ => ?_
    exact ((EuclideanSpace.proj k : E →L[ℝ] ℝ).hasFDerivAt).const_mul (q j k)
  have h : HasFDerivAt (qdf q) (∑ j, (x j • (∑ k, q j k • (EuclideanSpace.proj k : E →L[ℝ] ℝ)) +
      lf q j x • (EuclideanSpace.proj j : E →L[ℝ] ℝ))) x := by
    unfold qdf
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact ((EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt).mul (hl j x)
  unfold pd
  rw [h.fderiv]
  have hs (k : Fin n) : (EuclideanSpace.proj k : E →L[ℝ] ℝ) (EuclideanSpace.single i 1) =
      if k = i then 1 else 0 := by simp [EuclideanSpace.single, PiLp.single_apply]
  simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, hs, smul_eq_mul,
    Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have : ∑ j, x j * q j i = lf q i x := by
    unfold lf; exact Finset.sum_congr rfl fun j _ => by rw [hq]; ring
  rw [this]; ring

private lemma qdf_smooth (q : Fin n → Fin n → ℝ) : ContDiff ℝ ∞ (qdf q) := by
  unfold qdf lf
  have h (i : Fin n) : ContDiff ℝ ∞ fun x : E => x i := (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
  exact ContDiff.sum fun i _ => (h i).mul (ContDiff.sum fun j _ => contDiff_const.mul (h j))

private lemma lin_le_one (b x : E) : |⟪b, x⟫| ≤ ‖b‖ * (1 + ‖x‖ ^ 4) := by
  refine (abs_real_inner_le_norm b x).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  nlinarith [abs_le_four ‖x‖, sq_nonneg (‖x‖ - 1), norm_nonneg x, pow_nonneg (norm_nonneg x) 4]

private lemma lin_le_two (b x : E) : |⟪b, x⟫ ^ 2| ≤ ‖b‖ ^ 2 * (1 + ‖x‖ ^ 4) := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |⟪b, x⟫| ^ 2 ≤ (‖b‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm b x) 2
    _ = ‖b‖ ^ 2 * ‖x‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_le_four _) (sq_nonneg _)

private lemma gm_lin (ht : 0 < t) (b : E) : Integrable (fun z : E => ⟪b, z⟫) (gm n t) :=
  gm_int_of_le ht (by fun_prop) (lin_le_one b)

/-- Linear functions have the same mean after smoothing. -/
private lemma sm_first [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (ht : 0 < t)
    (b : E) : ∫ x, ⟪b, x⟫ ∂wm (sm t m) = ∫ y, ⟪b, y⟫ ∂m := by
  have := gm_prob (n := n) ht
  rw [(sm_transfer hm ht (by fun_prop) (norm_nonneg b) (lin_le_one b)).2.2]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [inner_add_right]
  rw [integral_add (integrable_const _) (gm_lin ht b), gm_mean ht]
  simp

/-- Second moments of linear functions after smoothing. -/
private lemma sm_second [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (ht : 0 < t)
    (b : E) : ∫ x, ⟪b, x⟫ ^ 2 ∂wm (sm t m) = ∫ y, ⟪b, y⟫ ^ 2 ∂m + ‖b‖ ^ 2 / t := by
  have := gm_prob (n := n) ht
  rw [(sm_transfer hm ht (by fun_prop) (sq_nonneg ‖b‖) (lin_le_two b)).2.2]
  have : ∀ y : E, ∫ z, ⟪b, y + z⟫ ^ 2 ∂gm n t = ⟪b, y⟫ ^ 2 + ‖b‖ ^ 2 / t := by
    intro y
    have e : ∀ z : E, ⟪b, y + z⟫ ^ 2 = ⟪b, y⟫ ^ 2 + 2 * ⟪b, y⟫ * ⟪b, z⟫ + ⟪b, z⟫ ^ 2 :=
      fun z => by rw [inner_add_right]; ring
    simp_rw [e]
    have h1 : Integrable (fun z : E => ⟪b, y⟫ ^ 2 + 2 * ⟪b, y⟫ * ⟪b, z⟫) (gm n t) :=
      (integrable_const _).add ((gm_lin ht b).const_mul _)
    rw [integral_add h1 (gm_int_of_le ht (by fun_prop) (lin_le_two b)),
      integral_add (integrable_const _) ((gm_lin ht b).const_mul _), integral_const_mul,
      gm_mean ht, gm_second ht]
    simp
  simp_rw [this]
  rw [integral_add (cint hm (by fun_prop)) (integrable_const _)]
  simp

/-- The variance of a linear function is at most its second moment after smoothing. -/
private lemma sm_var_le [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (ht : 0 < t)
    (b : E) : ∫ x, (⟪b, x⟫ - ∫ y, ⟪b, y⟫ ∂wm (sm t m)) ^ 2 ∂wm (sm t m) ≤
      ∫ y, ⟪b, y⟫ ^ 2 ∂m + ‖b‖ ^ 2 / t := by
  have := gm_prob (n := n) ht
  have hp : IsProbabilityMeasure (wm (sm t m)) := by
    rw [sm_conv hm ht]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have h1 := var_min (sm_transfer hm ht (by fun_prop) (norm_nonneg b) (lin_le_one b)).1
    (sm_transfer hm ht (by fun_prop) (sq_nonneg ‖b‖) (lin_le_two b)).1 0
  simp only [sub_zero] at h1
  rwa [sm_second hm ht b] at h1

/-- Smoothing increases the variance of a function `F` with `E F(y + Z) = F(y) + κ`. -/
private lemma sm_var_ge [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (ht : 0 < t)
    {F : E → ℝ} (hF : Continuous F) {A c κ : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, |(F x - c) ^ 2| ≤ A * (1 + ‖x‖ ^ 4))
    (hκ : ∀ y, ∫ z, (F (y + z) - c) ∂gm n t = F y - (c - κ)) :
    ∫ y, (F y - ∫ x, F x ∂m) ^ 2 ∂m ≤ ∫ x, (F x - c) ^ 2 ∂wm (sm t m) := by
  have hg := gm_prob (n := n) ht
  obtain ⟨-, i2, i3⟩ := sm_transfer hm ht (F := fun x => (F x - c) ^ 2)
    ((hF.sub continuous_const).pow 2) hA0 hA
  rw [i3]
  calc _ ≤ ∫ y, (F y - (c - κ)) ^ 2 ∂m := var_min (cint hm hF) (cint hm (hF.pow 2)) _
    _ ≤ _ := by
        refine integral_mono_ae (cint hm ((hF.sub continuous_const).pow 2)) i2.integral_prod_left ?_
        filter_upwards [i2.prod_right_ae] with y hy
        have hc : Continuous fun z => F (y + z) - c := (hF.comp (by fun_prop)).sub continuous_const
        have h1 := ((memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr hy).integrable
          (by norm_num)
        have h2 := sq_int_le h1 hy
        rwa [hκ y] at h2

/-- **Variance of quadratic forms** of a centred, uniformly log-concave, compactly supported
law. -/
private theorem quad_var [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (hs : 0 < s)
    (hlc : ∀ t > 0, IsLogConcaveDensity fun x => sm t m x * exp (st s t * ‖x‖ ^ 2 / 2)) {u : ℝ}
    (hu : 0 ≤ u) (hcov : ∀ b : E, ∫ y, ⟪b, y⟫ ^ 2 ∂m ≤ u * ‖b‖ ^ 2)
    {q : Fin n → Fin n → ℝ} (hq : ∀ i j, q i j = q j i) :
    ∫ y, (qdf q y - ∫ x, qdf q x ∂m) ^ 2 ∂m ≤ √(u / s) * (4 * ∑ i, ∫ y, lf q i y ^ 2 ∂m) := by
  set A := ∑ i, ∑ j, |q i j| with hA
  have hA0 : 0 ≤ A := by positivity
  set V := ∫ y, (qdf q y - ∫ x, qdf q x ∂m) ^ 2 ∂m with hV
  set b : Fin n → E := fun i => WithLp.toLp 2 (q i) with hb
  have key : ∀ t > 0, V ≤ √((u + 1 / t) / st s t) *
      (4 * ∑ i, (∫ y, lf q i y ^ 2 ∂m + ‖b i‖ ^ 2 / t)) := by
    intro t ht
    have hg := gm_prob (n := n) ht
    have hN := sm_nice hm hs ht (hlc t ht)
    set ν := wm (sm t m) with hν
    have x2 (x : E) : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 4 := abs_le_four _
    have hlow : V ≤ ∫ x, (qdf q x - ∫ y, qdf q y ∂ν) ^ 2 ∂ν := by
      set c := ∫ y, qdf q y ∂ν with hc
      have hgr : ∀ x : E, |(qdf q x - c) ^ 2| ≤ (2 * A ^ 2 + 2 * c ^ 2) * (1 + ‖x‖ ^ 4) := by
        intro x
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 := qdf_le q x
        have h2 : qdf q x ^ 2 ≤ (A * ‖x‖ ^ 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have h3 : 0 ≤ c ^ 2 * ‖x‖ ^ 4 := by positivity
        nlinarith [sq_nonneg (qdf q x + c), sq_nonneg A]
      refine sm_var_ge hm ht (qdf_cont q) (by positivity) hgr
        (κ := ∫ z, qdf q z ∂gm n t) fun y => ?_
      have hqi : Integrable (qdf q) (gm n t) :=
        gm_int_of_le ht (qdf_cont q) fun z => (qdf_le q z).trans
          (mul_le_mul_of_nonneg_left (x2 z) hA0)
      have e : ∀ z : E, qdf q (y + z) - c =
          (qdf q y - c) + 2 * ⟪(WithLp.toLp 2 fun i => lf q i y : E), z⟫ + qdf q z :=
        fun z => by rw [qdf_add hq]; ring
      simp_rw [e]
      have h1 : Integrable (fun z : E => (qdf q y - c) +
          2 * ⟪(WithLp.toLp 2 fun i => lf q i y : E), z⟫) (gm n t) :=
        (integrable_const _).add ((gm_lin ht _).const_mul _)
      rw [integral_add h1 hqi, integral_add (integrable_const _) ((gm_lin ht _).const_mul _),
        integral_const_mul, gm_mean ht]
      simp; ring
    -- apply the Lichnerowicz inequality
    have h2i : Integrable (fun x => ‖x‖ ^ 2) ν :=
      (sm_transfer hm ht (by fun_prop) zero_le_one fun x => by
        rw [abs_of_nonneg (sq_nonneg _), one_mul]; exact x2 x).1
    have hcovν : ∀ b : E, ∫ x, (⟪b, x⟫ - ∫ y, ⟪b, y⟫ ∂ν) ^ 2 ∂ν ≤ (u + 1 / t) * ‖b‖ ^ 2 := by
      intro b
      have h1 := sm_var_le hm ht b
      have h2 : (u + 1 / t) * ‖b‖ ^ 2 = u * ‖b‖ ^ 2 + ‖b‖ ^ 2 / t := by ring
      rw [h2]
      linarith [hcov b]
    have hF2 : Integrable (fun x => qdf q x ^ 2) ν :=
      (sm_transfer hm ht (F := fun x => qdf q x ^ 2) ((qdf_cont q).pow 2) (sq_nonneg A)
        fun x => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          calc |qdf q x| ^ 2 ≤ (A * ‖x‖ ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (qdf_le q x) 2
            _ = A ^ 2 * ‖x‖ ^ 4 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).1
    have hd2 (i) : (fun x => pd i (qdf q) x ^ 2) = fun x => 4 * ⟪b i, x⟫ ^ 2 := by
      ext x; rw [pd_qdf hq, lf_inner]; ring
    have hdF (i) : Integrable (fun x => pd i (qdf q) x ^ 2) ν := by
      rw [hd2]
      exact ((sm_transfer hm ht (F := fun x => ⟪b i, x⟫ ^ 2) (by fun_prop) (sq_nonneg ‖b i‖)
        (lin_le_two (b i))).1).const_mul 4
    have hL := lichnerowicz hN (u := u + 1 / t) (by positivity) h2i hcovν (qdf_smooth q) hF2 hdF
    refine hlow.trans (hL.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Real.sqrt_nonneg _)))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd2, integral_const_mul, sm_second hm ht]
    simp only [lf_inner, hb]
  -- let `t → ∞`
  have hlim : Tendsto (fun t => √((u + 1 / t) / st s t) *
      (4 * ∑ i, (∫ y, lf q i y ^ 2 ∂m + ‖b i‖ ^ 2 / t))) atTop
      (𝓝 (√((u + 0) / s) * (4 * ∑ i, (∫ y, lf q i y ^ 2 ∂m + 0)))) := by
    have h1 : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h2 : Tendsto (fun t => st s t) atTop (𝓝 s) := by
      have h3 : Tendsto (fun t : ℝ => s / (s * (1 / t) + 1)) atTop (𝓝 (s / (s * 0 + 1))) :=
        tendsto_const_nhds.div ((h1.const_mul s).add_const 1) (by simp)
      rw [mul_zero, zero_add, div_one] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      unfold st
      field_simp
    refine Tendsto.mul (Real.continuous_sqrt.tendsto _ |>.comp
      ((h1.const_add u).div h2 hs.ne')) (Tendsto.const_mul 4 (tendsto_finsetSum _ fun i _ => ?_))
    refine Tendsto.const_add _ ?_
    have := h1.const_mul (‖b i‖ ^ 2)
    rw [mul_zero] at this
    refine this.congr fun t => ?_
    rw [mul_one_div]
  have := ge_of_tendsto hlim (by filter_upwards [eventually_gt_atTop 0] with t ht using key t ht)
  simpa using this

end

/-! ### Third moments of the tilts

A linear map that shrinks the directions with eigenvalues above `v` preserves uniform
log-concavity and makes the covariance at most `v`; the bound for quadratic forms then controls
third moments.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {s t R : ℝ}

private lemma conv_sq (τ : ℝ) (x y : E) : (1 - τ) * ‖x‖ ^ 2 + τ * ‖y‖ ^ 2 -
    ‖(1 - τ) • x + τ • y‖ ^ 2 = τ * (1 - τ) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs]
  simp only [conj_trivial]
  ring

private lemma st_le (hs : 0 < s) (ht : 0 < t) (x w v : E) (hw : ‖w‖ ≤ ‖v‖) :
    st s t * ‖x‖ ^ 2 ≤ t * ‖x - w‖ ^ 2 + s * ‖v‖ ^ 2 := by
  have h1 : 0 ≤ ‖(s + t) • w - t • x‖ ^ 2 / (s + t) := by positivity
  have h2 : ‖(s + t) • w - t • x‖ ^ 2 / (s + t) =
      t * ‖x - w‖ ^ 2 + s * ‖w‖ ^ 2 - st s t * ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left,
      inner_smul_right, mul_pow, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs,
      real_inner_comm]
    simp only [conj_trivial, st]
    field_simp
    ring
  have h3 : ‖w‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  nlinarith

variable {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma map_ball [IsFiniteMeasure μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R) {T : E → E}
    (hT : Continuous T) (c : E) (s : ℝ) :
    ∃ R', ∀ᵐ y ∂(μ.tilted (shellTilt c s)).map T, y ∈ Metric.closedBall (0 : E) R' := by
  obtain ⟨R', hR'⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hT.continuousOn
  refine ⟨R', ?_⟩
  refine (ae_map_iff (p := fun y => y ∈ Metric.closedBall (0 : E) R') hT.aemeasurable
    measurableSet_closedBall).mpr ?_
  filter_upwards [tae ha c s] with x hx
  simpa [Metric.mem_closedBall] using hR' x hx

/-- Smoothing preserves uniform log-concavity, also after an affine contraction. -/
private lemma lc_map [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hp : IsLogConcaveDensity p) (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x))
    (c : E) (hs : 0 < s) (ht : 0 < t) {T : E → E} (hT : Continuous T)
    (hTa : ∀ x y, ∀ τ : ℝ, T ((1 - τ) • x + τ • y) = (1 - τ) • T x + τ • T y)
    (hTl : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖) :
    IsLogConcaveDensity fun x => sm t ((μ.tilted (shellTilt c s)).map T) x *
      exp (st s t * ‖x‖ ^ 2 / 2) := by
  have hpr := tprob ha c s
  obtain ⟨R', hR'⟩ := map_ball ha hT c s
  have hmp : IsProbabilityMeasure ((μ.tilted (shellTilt c s)).map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  set m := (μ.tilted (shellTilt c s)).map T with hm
  have hsmc := (sm_smooth (t := t) hR').continuous
  have hsmp := sm_pos hR' ht
  have hstc : Continuous (shellTilt c s : E → ℝ) := by unfold shellTilt; fun_prop
  set Z := ∫ y, exp (shellTilt c s y) ∂μ with hZ
  have hZ0 : 0 < Z := integral_exp_pos (cint ha (by fun_prop))
  let e (x y : E) : ℝ := -t * ‖x - T y‖ ^ 2 / 2 + st s t * ‖x‖ ^ 2 / 2 + shellTilt c s y
  let K (x y : E) : ℝ := (Zt n t)⁻¹ * Z⁻¹ * exp (e x y)
  have hκ : 0 < (Zt n t)⁻¹ * Z⁻¹ := mul_pos (inv_pos.mpr (Zt_pos ht)) (inv_pos.mpr hZ0)
  have hK0 (x y) : 0 ≤ K x y := (mul_pos hκ (exp_pos _)).le
  have hKc (x : E) : Continuous (K x) := by unfold K e; fun_prop
  have hP (x : E) : sm t m x * exp (st s t * ‖x‖ ^ 2 / 2) = ∫ y, K x y ∂μ := by
    unfold sm
    rw [hm, integral_map hT.aemeasurable (by
      have := gd1_cont (n := n) t
      exact (by fun_prop : Continuous fun y : E => gd1 t (x - y)).aestronglyMeasurable),
      integral_tilted, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [smul_eq_mul, K, e, gd1, g0, exp_add, ← hZ]
    ring
  have hP0 (x : E) : 0 ≤ ∫ y, K x y ∂μ := integral_nonneg (hK0 x)
  have hpm : Measurable fun x => ENNReal.ofReal (p x) := hp.1.ennreal_ofReal
  have hP' (x : E) : ENNReal.ofReal (∫ y, K x y ∂μ) =
      ∫⁻ y, ENNReal.ofReal (p y) * ENNReal.ofReal (K x y) := by
    rw [ofReal_integral_eq_lintegral_ofReal (cint ha (hKc x)) (ae_of_all _ (hK0 x))]
    nth_rewrite 1 [hd]
    rw [lintegral_withDensity_eq_lintegral_mul _ hpm (hKc x).measurable.ennreal_ofReal]
    rfl
  refine ⟨(hsmc.mul (by fun_prop)).measurable, fun x => (mul_pos (hsmp x) (exp_pos _)).le,
    fun x₀ x₁ τ h0 h1 => ?_⟩
  have h0' : 0 ≤ 1 - τ := by linarith
  simp only [hP, Real.rpow_eq_pow]
  -- the pointwise inequality of the exponents
  have hee (y₀ y₁ : E) : (1 - τ) * e x₀ y₀ + τ * e x₁ y₁ ≤
      e ((1 - τ) • x₀ + τ • x₁) ((1 - τ) • y₀ + τ • y₁) := by
    have q1 := conv_sq τ (x₀ - T y₀) (x₁ - T y₁)
    have q2 := conv_sq τ x₀ x₁
    have q3 := conv_sq τ y₀ y₁
    have e1 : (1 - τ) • (x₀ - T y₀) + τ • (x₁ - T y₁) =
        ((1 - τ) • x₀ + τ • x₁) - T ((1 - τ) • y₀ + τ • y₁) := by rw [hTa]; module
    have e2 : (x₀ - T y₀) - (x₁ - T y₁) = (x₀ - x₁) - (T y₀ - T y₁) := by abel
    rw [e1, e2] at q1
    have q4 := st_le hs ht (x₀ - x₁) (T y₀ - T y₁) (y₀ - y₁) (hTl _ _)
    have q5 := mul_le_mul_of_nonneg_left q4 (mul_nonneg h0.le h0')
    have q6 : ⟪c, (1 - τ) • y₀ + τ • y₁⟫ = (1 - τ) * ⟪c, y₀⟫ + τ * ⟪c, y₁⟫ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
    have r1 := congrArg (fun z => t / 2 * z) q1
    have r2 := congrArg (fun z => st s t / 2 * z) q2
    have r3 := congrArg (fun z => s / 2 * z) q3
    simp only [e, shellTilt]
    rw [q6]
    linarith
  have hKK (y₀ y₁ : E) : K x₀ y₀ ^ (1 - τ) * K x₁ y₁ ^ τ ≤
      K ((1 - τ) • x₀ + τ • x₁) ((1 - τ) • y₀ + τ • y₁) := by
    simp only [K]
    rw [Real.mul_rpow hκ.le (exp_pos _).le, Real.mul_rpow hκ.le (exp_pos _).le, ← Real.exp_mul,
      ← Real.exp_mul, mul_mul_mul_comm, ← Real.rpow_add hκ, sub_add_cancel, Real.rpow_one,
      ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hκ.le
    linarith [hee y₀ y₁]
  have hpl := MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted.prekopa_leindler h0 h1
    (hpm.mul (hKc x₀).measurable.ennreal_ofReal) (hpm.mul (hKc x₁).measurable.ennreal_ofReal)
    (hpm.mul (hKc ((1 - τ) • x₀ + τ • x₁)).measurable.ennreal_ofReal) (fun y₀ y₁ => by
      change (ENNReal.ofReal (p y₀) * ENNReal.ofReal (K x₀ y₀)) ^ (1 - τ) *
        (ENNReal.ofReal (p y₁) * ENNReal.ofReal (K x₁ y₁)) ^ τ ≤ _
      simp only [Pi.mul_apply]
      rw [ENNReal.mul_rpow_of_nonneg _ _ h0', ENNReal.mul_rpow_of_nonneg _ _ h0.le,
        mul_mul_mul_comm, ENNReal.ofReal_rpow_of_nonneg (hp.2.1 _) h0',
        ENNReal.ofReal_rpow_of_nonneg (hp.2.1 _) h0.le,
        ENNReal.ofReal_rpow_of_nonneg (hK0 _ _) h0', ENNReal.ofReal_rpow_of_nonneg (hK0 _ _) h0.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hp.2.1 _) _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hK0 _ _) _)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hp.2.2 _ _ _ h0 h1))
        (ENNReal.ofReal_le_ofReal (hKK _ _)))
  change (∫⁻ y, ENNReal.ofReal (p y) * ENNReal.ofReal (K x₀ y)) ^ (1 - τ) *
    (∫⁻ y, ENNReal.ofReal (p y) * ENNReal.ofReal (K x₁ y)) ^ τ ≤
    ∫⁻ y, ENNReal.ofReal (p y) * ENNReal.ofReal (K ((1 - τ) • x₀ + τ • x₁) y) at hpl
  rw [← hP', ← hP', ← hP', ENNReal.ofReal_rpow_of_nonneg (hP0 _) h0',
    ENNReal.ofReal_rpow_of_nonneg (hP0 _) h0.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hP0 _) _), ENNReal.ofReal_le_ofReal_iff (hP0 _)] at hpl
  exact hpl

/-- **Third moments.** In an eigenbasis of the covariance of a tilt, the third moments with two
indices of eigenvalue at most `v` are controlled by the improved Lichnerowicz inequality. -/
private theorem third_le [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
    (hp : IsLogConcaveDensity p) (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x))
    (c : E) (hs : 0 < s) (u : OrthonormalBasis (Fin n) ℝ E) {y : Fin n → E → ℝ} {a l : Fin n → ℝ}
    (hy : ∀ i x, y i x = ⟪u i, x⟫ - a i) (hy0 : ∀ i, mn μ (y i) c s = 0)
    (hl0 : ∀ i, 0 ≤ l i)
    (hyy : ∀ i j, mn μ (fun x => y i x * y j x) c s = if i = j then l i else 0)
    {v : ℝ} (hv : 0 < v) (k : Fin n) :
    ∑ i, ∑ j, (if l i ≤ v ∧ l j ≤ v then mn μ (fun x => y k x * (y i x * y j x)) c s else 0) ^ 2 ≤
      4 * √(v / s) * v * l k := by
  have hpr := tprob ha c s
  set P := μ.tilted (shellTilt c s) with hP
  have hyc (i) : Continuous (y i) := by
    rw [show y i = fun x => ⟪u i, x⟫ - a i from funext (hy i)]; fun_prop
  have hti {F : E → ℝ} (hF : Continuous F) : Integrable F P := tint ha hF c s
  let σ (i : Fin n) : ℝ := if l i ≤ v then 1 else √(v / l i)
  have hσ0 (i) : 0 ≤ σ i := by unfold σ; split_ifs <;> positivity
  have hσ1 (i) : σ i ≤ 1 := by
    unfold σ
    split_ifs with h
    · exact le_rfl
    · refine Real.sqrt_le_one.mpr ?_
      rw [div_le_one (hv.trans (not_le.mp h))]
      exact (not_le.mp h).le
  have hσl (i) : σ i ^ 2 * l i ≤ v := by
    unfold σ
    split_ifs with h
    · simpa using h
    · have hl := hv.trans (not_le.mp h)
      rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']
  let T (x : E) : E := WithLp.toLp 2 fun i => σ i * y i x
  have hT : Continuous T := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => continuous_const.mul (hyc i))
  have hTa (x z : E) (τ : ℝ) : T ((1 - τ) • x + τ • z) = (1 - τ) • T x + τ • T z := by
    ext i
    simp only [T, hy, inner_add_right, inner_smul_right, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hTl (x z : E) : ‖T x - T z‖ ≤ ‖x - z‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.real_norm_sq_eq, ← u.sum_sq_norm_inner_right (x - z)]
    refine Finset.sum_le_sum fun i _ => ?_
    have e1 : (T x - T z) i = σ i * ⟪u i, x - z⟫ := by
      simp only [T, hy, PiLp.sub_apply, inner_sub_right]; ring
    rw [e1, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hσ0 i) (hσ1 i))
  obtain ⟨R', hR'⟩ := map_ball ha hT c s
  rw [← hP] at hR'
  have hmp : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  set m := P.map T with hm
  have hmi (F : E → ℝ) (hF : Continuous F) : ∫ z, F z ∂m = ∫ x, F (T x) ∂P :=
    integral_map hT.aemeasurable hF.aestronglyMeasurable
  -- linear forms in the coordinates
  have hlin2 (b : Fin n → ℝ) : ∫ x, (∑ i, b i * (σ i * y i x)) ^ 2 ∂P =
      ∑ i, b i ^ 2 * (σ i ^ 2 * l i) := by
    have e1 : ∀ x, (∑ i, b i * (σ i * y i x)) ^ 2 =
        ∑ i, ∑ j, b i * σ i * (b j * σ j) * (y i x * y j x) := fun x => by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => hti (by fun_prop)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hti (by fun_prop)]
    have e2 : ∀ j, ∫ x, b i * σ i * (b j * σ j) * (y i x * y j x) ∂P =
        if i = j then b i * σ i * (b i * σ i) * l i else 0 := fun j => by
      rw [integral_const_mul]
      have := hyy i j
      unfold mn at this
      rw [← hP] at this
      rw [this]
      split_ifs with h
      · subst h; rfl
      · simp
    simp_rw [e2]
    simp
    ring
  have hin (b x : E) : ⟪b, T x⟫ = ∑ i, b i * (σ i * y i x) := by
    simp only [T, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  have hcov (b : E) : ∫ z, ⟪b, z⟫ ^ 2 ∂m ≤ v * ‖b‖ ^ 2 := by
    rw [hmi _ (by fun_prop)]
    simp_rw [hin]
    rw [hlin2, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm v]
    exact mul_le_mul_of_nonneg_left (hσl i) (sq_nonneg _)
  let q (i j : Fin n) : ℝ :=
    if l i ≤ v ∧ l j ≤ v then mn μ (fun x => y k x * (y i x * y j x)) c s else 0
  have hq (i j) : q i j = q j i := by
    simp only [q, and_comm (a := l i ≤ v)]
    congr 2; ext x; ring
  have hqσ (i j) : q i j * (σ i * σ j) = q i j := by
    simp only [q, σ]
    split_ifs with h1 h2 h3 h4 h5 <;> simp_all
  have hqσ' (i j) : q i j ^ 2 * (σ j ^ 2 * l j) ≤ v * q i j ^ 2 := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hσl j) (sq_nonneg _)
  have hquad := quad_var hR' hs (fun t ht => by
    have := lc_map ha hp hd c hs ht hT hTa hTl
    rwa [← hP] at this) hv.le hcov hq
  set N := ∑ i, ∑ j, q i j ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have hlf : ∑ i, ∫ z, lf q i z ^ 2 ∂m ≤ v * N := by
    rw [hN, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hmi (fun z => lf q i z ^ 2) ((lf_cont q i).pow 2)]
    have : ∀ x, lf q i (T x) = ∑ j, q i j * (σ j * y j x) := fun x => rfl
    simp_rw [this]
    rw [hlin2, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hqσ' i j
  -- pairing with the linear function
  have hqT (x : E) : qdf q (T x) = ∑ i, ∑ j, q i j * (y i x * y j x) := by
    have : qdf q (T x) = ∑ i, (σ i * y i x) * ∑ j, q i j * (σ j * y j x) := rfl
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hqσ i j
    calc _ = q i j * (σ i * σ j) * (y i x * y j x) := by ring
      _ = _ := by rw [this]
  have hNe : N = ∫ x, y k x * qdf q (T x) ∂P := by
    simp_rw [hqT, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hti (by fun_prop), hN]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hti (by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ∀ x, y k x * (q i j * (y i x * y j x)) = q i j * (y k x * (y i x * y j x)) :=
      fun x => by ring
    simp_rw [e1, integral_const_mul]
    have e2 : ∫ x, y k x * (y i x * y j x) ∂P = mn μ (fun x => y k x * (y i x * y j x)) c s := rfl
    rw [e2]
    simp only [q]
    split_ifs
    · ring
    · simp
  set M := ∫ z, qdf q z ∂m with hM
  have hqTc : Continuous fun x => qdf q (T x) := (qdf_cont q).comp hT
  have hNe2 : N = ∫ x, y k x * (qdf q (T x) - M) ∂P := by
    simp_rw [mul_sub]
    rw [integral_sub (hti (by fun_prop)) (hti (by fun_prop)), ← hNe, integral_mul_const]
    have := hy0 k
    unfold mn at this
    rw [← hP] at this
    rw [this]; simp
  have hcs := csw (ι := Unit) (ν := P) (f := fun _ => y k) (g := fun _ x => qdf q (T x) - M)
    (fun _ => hti (by fun_prop)) (fun _ => hti (by fun_prop)) (fun _ => hti (by fun_prop))
  simp only [Finset.univ_unique, Finset.sum_singleton] at hcs
  rw [← hNe2] at hcs
  have hlk : ∫ x, y k x ^ 2 ∂P = l k := by
    have := hyy k k
    simp only [ite_true, ← sq] at this
    exact this
  rw [hlk, ← hmi (fun z => (qdf q z - M) ^ 2) (((qdf_cont q).sub continuous_const).pow 2)] at hcs
  have h5 : N ^ 2 ≤ l k * (√(v / s) * (4 * (v * N))) := by
    refine hcs.trans (mul_le_mul_of_nonneg_left (hquad.trans ?_) (hl0 k))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlf (by norm_num))
      (Real.sqrt_nonneg _)
  change N ≤ _
  rcases hN0.eq_or_lt with h6 | h6
  · rw [← h6]
    have := hl0 k
    positivity
  · refine le_of_mul_le_mul_right ?_ h6
    calc N * N = N ^ 2 := by ring
      _ ≤ _ := h5
      _ = _ := by ring

end

/-! ### The covariance of the tilts and its spectrum

`cv μ c s` is the covariance form of the tilt, and `eb` and `lam` are an eigenbasis and its
eigenvalues.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {R : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}

/-- covariance form of a tilt -/
private noncomputable def cv (μ : Measure E) (c : E) (s : ℝ) (v w : E) : ℝ :=
  mn μ (fun x => ⟪v, x⟫ * ⟪w, x⟫) c s - mn μ (fun x => ⟪v, x⟫) c s * mn μ (fun x => ⟪w, x⟫) c s

variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
include ha

private lemma mn_abs_le {f : E → ℝ} {B : ℝ}
    (hB : ∀ x ∈ Metric.closedBall (0 : E) R, |f x| ≤ B) (c : E) (s : ℝ) : |mn μ f c s| ≤ B := by
  have := tprob ha c s
  have h := norm_integral_le_of_norm_le_const (μ := μ.tilted (shellTilt c s)) (f := f) (C := B) (by
    filter_upwards [tae ha c s] with x hx using hB x hx)
  simpa [mn] using h

private lemma mn_sum {ι : Type*} (S : Finset ι) {f : ι → E → ℝ} (hf : ∀ i, Continuous (f i)) (c : E)
    (s : ℝ) : mn μ (fun x => ∑ i ∈ S, f i x) c s = ∑ i ∈ S, mn μ (f i) c s :=
  integral_finsetSum _ fun i _ => tint ha (hf i) c s

omit [IsFiniteMeasure μ] [NeZero μ] ha in
private lemma mn_const_mul (r : ℝ) (f : E → ℝ) (c : E) (s : ℝ) :
    mn μ (fun x => r * f x) c s = r * mn μ f c s := integral_const_mul _ _

/-- the covariance in terms of centred functions -/
private lemma cov_centre {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : ℝ) (c : E)
    (s : ℝ) :
    mn μ (fun x => (f x - a) * (g x - b)) c s - mn μ (fun x => f x - a) c s *
      mn μ (fun x => g x - b) c s = mn μ (fun x => f x * g x) c s - mn μ f c s * mn μ g c s := by
  have := tprob ha c s
  have hi {F : E → ℝ} (hF : Continuous F) := tint ha hF c s
  have e1 : mn μ (fun x => f x - a) c s = mn μ f c s - a := by
    unfold mn; rw [integral_sub (hi hf) (integrable_const _)]; simp
  have e2 : mn μ (fun x => g x - b) c s = mn μ g c s - b := by
    unfold mn; rw [integral_sub (hi hg) (integrable_const _)]; simp
  have e3 : mn μ (fun x => (f x - a) * (g x - b)) c s =
      mn μ (fun x => f x * g x) c s - b * mn μ f c s - a * mn μ g c s + a * b := by
    unfold mn
    have : ∀ x, (f x - a) * (g x - b) = f x * g x - b * f x - a * g x + a * b := fun x => by ring
    simp_rw [this]
    have h1 : Integrable (fun x => f x * g x - b * f x) (μ.tilted (shellTilt c s)) :=
      hi (by fun_prop)
    have h2 : Integrable (fun x => f x * g x - b * f x - a * g x) (μ.tilted (shellTilt c s)) :=
      hi (by fun_prop)
    rw [integral_add h2 (integrable_const _), integral_sub h1 (hi (by fun_prop)),
      integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul, integral_const_mul]
    simp
  rw [e1, e2, e3]; ring

private lemma cv_cont (v w : E) : Continuous fun q : E × ℝ => cv μ q.1 q.2 v w := by
  unfold cv
  exact (mn_cont ha (by fun_prop)).sub ((mn_cont ha (by fun_prop)).mul (mn_cont ha (by fun_prop)))

/-- expansion of the covariance form in an orthonormal basis -/
private lemma cv_expand (c : E) (s : ℝ) {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℝ E)
    (v w : E) :
    cv μ c s v w = ∑ i, ∑ j, ⟪u i, v⟫ * ⟪u j, w⟫ * cv μ c s (u i) (u j) := by
  have hv (v x : E) : ⟪v, x⟫ = ∑ i, ⟪u i, v⟫ * ⟪u i, x⟫ := by
    rw [← u.sum_inner_mul_inner v x]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (u i) v]
  have e1 (v : E) : mn μ (fun x => ⟪v, x⟫) c s = ∑ i, ⟪u i, v⟫ * mn μ (fun x => ⟪u i, x⟫) c s := by
    rw [show (fun x : E => ⟪v, x⟫) = fun x => ∑ i, ⟪u i, v⟫ * ⟪u i, x⟫ from funext (hv v),
      mn_sum ha _ fun i => by fun_prop]
    simp_rw [mn_const_mul]
  have e2 : mn μ (fun x => ⟪v, x⟫ * ⟪w, x⟫) c s =
      ∑ i, ∑ j, ⟪u i, v⟫ * ⟪u j, w⟫ * mn μ (fun x => ⟪u i, x⟫ * ⟪u j, x⟫) c s := by
    have : (fun x : E => ⟪v, x⟫ * ⟪w, x⟫) = fun x => ∑ i, ∑ j,
        ⟪u i, v⟫ * ⟪u j, w⟫ * (⟪u i, x⟫ * ⟪u j, x⟫) := by
      ext x
      rw [hv v x, hv w x, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, mn_sum ha _ fun i => by fun_prop]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mn_sum ha _ fun j => by fun_prop]
    simp_rw [mn_const_mul]
  unfold cv
  rw [e1 v, e1 w, e2, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

omit ha in
/-- The distance between two covariance forms in the standard basis. -/
private noncomputable def cvd (μ : Measure E) (c₀ : E) (s₀ : ℝ) (q : E × ℝ) : ℝ :=
  ∑ i, ∑ j,
    |cv μ c₀ s₀ (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j) -
    cv μ q.1 q.2 (EuclideanSpace.basisFun (Fin n) ℝ i) (EuclideanSpace.basisFun (Fin n) ℝ j)|

private lemma cvd_tend (c₀ : E) (s₀ : ℝ) : Tendsto (cvd μ c₀ s₀) (𝓝 (c₀, s₀)) (𝓝 0) := by
  have hc : Continuous (cvd μ c₀ s₀) := continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_const.sub (cv_cont ha _ _)).abs
  have := hc.tendsto (c₀, s₀)
  rwa [show cvd μ c₀ s₀ (c₀, s₀) = 0 by simp [cvd]] at this

private lemma cvd_le (c₀ : E) (s₀ : ℝ) (q : E × ℝ) {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |cv μ c₀ s₀ v w - cv μ q.1 q.2 v w| ≤ cvd μ c₀ s₀ q := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  rw [cv_expand ha c₀ s₀ e v w, cv_expand ha q.1 q.2 e v w, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_mul]
  have h1 (i) {v : E} (hv : ‖v‖ = 1) : |⟪e i, v⟫| ≤ 1 := by
    have := abs_real_inner_le_norm (e i) v
    rwa [e.norm_eq_one, hv, mul_one] at this
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (abs_nonneg _) (h1 i hv)).trans (h1 j hw))

omit [IsFiniteMeasure μ] [NeZero μ] ha in
private lemma cv_symm (c : E) (s : ℝ) (v w : E) : cv μ c s v w = cv μ c s w v := by
  unfold cv
  rw [mul_comm (mn μ (fun x => ⟪v, x⟫) c s)]
  congr 2; ext x; ring

/-- An eigenbasis of the covariance form exists. -/
private lemma exists_eig (c : E) (s : ℝ) : ∃ (u : OrthonormalBasis (Fin n) ℝ E) (l : Fin n → ℝ),
    ∀ i j, cv μ c s (u i) (u j) = if i = j then l i else 0 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let A : Matrix (Fin n) (Fin n) ℝ := fun i j => cv μ c s (e i) (e j)
  have hA : A.IsHermitian := by
    ext i j
    exact cv_symm c s _ _
  refine ⟨hA.eigenvectorBasis, hA.eigenvalues, fun i j => ?_⟩
  rw [cv_expand ha c s e]
  have h := hA.mulVec_eigenvectorBasis j
  have h2 (a : Fin n) : ∑ b, A a b * (hA.eigenvectorBasis j) b =
      hA.eigenvalues j * (hA.eigenvectorBasis j) a := by
    have := congrFun h a
    simpa [Matrix.mulVec, dotProduct] using this
  have he (a : Fin n) (v : E) : ⟪e a, v⟫ = v a := by
    simp [e, EuclideanSpace.inner_single_left]
  calc _ = ∑ a, (hA.eigenvectorBasis i) a * ∑ b, A a b * (hA.eigenvectorBasis j) b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [he, he]; simp only [A]; ring
    _ = hA.eigenvalues j * ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis j⟫ := by
        simp_rw [h2]
        rw [PiLp.inner_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp; ring
    _ = _ := by
        rw [orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal]
        split_ifs with h
        · rw [h]; ring
        · simp

/-- the variance of a linear function under a tilt -/
private lemma cv_self (c : E) (s : ℝ) (v : E) :
    cv μ c s v v = ∫ x, (⟪v, x⟫ - mn μ (fun x => ⟪v, x⟫) c s) ^ 2 ∂μ.tilted (shellTilt c s) := by
  have := tprob ha c s
  set a := mn μ (fun x => ⟪v, x⟫) c s with haa
  have h := cov_centre ha (f := fun x : E => ⟪v, x⟫) (g := fun x => ⟪v, x⟫) (by fun_prop)
    (by fun_prop) a a c s
  have h0 : mn μ (fun x => ⟪v, x⟫ - a) c s = 0 := by
    unfold mn
    rw [integral_sub (tint ha (by fun_prop) c s) (integrable_const _)]
    simp [haa, mn]
  rw [h0, zero_mul, sub_zero] at h
  unfold cv
  rw [← h]
  simp only [mn, sq]

private lemma cv_nonneg (c : E) (s : ℝ) (v : E) : 0 ≤ cv μ c s v v := by
  rw [cv_self ha]; exact integral_nonneg fun x => sq_nonneg _

/-- the covariance of the tilt with parameter `s` is at most `1 / s` -/
private lemma cv_le (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x))
    (c : E) {s : ℝ} (hs : 0 < s) (v : E) : cv μ c s v v ≤ ‖v‖ ^ 2 / s := by
  have := tprob ha c s
  rw [cv_self ha]
  have h := poincare_of_midpoint hs (hp.midpointBound_tilted hd c s) (ψ := fun x => ⟪v, x⟫)
    (D := fun _ => v) (B := ‖v‖) (C := 0) (by fun_prop) continuous_const (fun _ => le_rfl)
    (fun z w => by rw [inner_add_right, inner_sub_right]; linarith)
    (tint ha (by fun_prop) c s) (tint ha (by fun_prop) c s)
    (fun τ => tint ha (by fun_prop) c s)
  simpa [mn] using h

/-- chosen orthonormal eigenbasis of `cv μ c s` -/
private noncomputable def eb (c : E) (s : ℝ) : OrthonormalBasis (Fin n) ℝ E :=
  (exists_eig ha c s).choose
/-- eigenvalues of `cv μ c s` along `eb ha c s` -/
private noncomputable def lam (c : E) (s : ℝ) : Fin n → ℝ := (exists_eig ha c s).choose_spec.choose

private lemma cv_eb (c : E) (s : ℝ) (i j : Fin n) :
    cv μ c s (eb ha c s i) (eb ha c s j) = if i = j then lam ha c s i else 0 :=
  (exists_eig ha c s).choose_spec.choose_spec i j

private lemma lam_eq (c : E) (s : ℝ) (i : Fin n) : lam ha c s i = cv μ c s (eb ha c s i)
    (eb ha c s i) := by
  rw [cv_eb, ite_eq_left rfl]

private lemma lam_nonneg (c : E) (s : ℝ) (i : Fin n) : 0 ≤ lam ha c s i := by
  rw [lam_eq]; exact cv_nonneg ha c s _

private lemma lam_le (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x)) (c : E) {s : ℝ} (hs : 0 < s)
    (i : Fin n) : lam ha c s i ≤ 1 / s := by
  rw [lam_eq]
  simpa using cv_le ha hp hd c hs (eb ha c s i)

/-- The trace potential at `(c', s')` compared with the one at `(c, s)`. -/
private lemma pot_upper {b : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (c c' : E) (s s' : ℝ) {ε C d : ℝ} (hC : 0 ≤ C)
    (hε : 0 ≤ ε)
    (hW : ∀ i j, |gw b κ (lam ha c' s' j) - gw b κ (lam ha c s i)| ≤
      ε + C * |lam ha c' s' j - lam ha c s i|)
    (hdd : ∑ i, ∑ k, |cv μ c' s' (eb ha c s i) (eb ha c s k) -
      cv μ c s (eb ha c s i) (eb ha c s k)| ≤ d) :
    ∑ j, gf b κ (lam ha c' s' j) ≤ ∑ i, gf b κ (lam ha c s i) +
      ∑ i, gd b κ (lam ha c s i) * (cv μ c' s' (eb ha c s i) (eb ha c s i) - lam ha c s i) +
      ∑ i, ∑ k, gw b κ (lam ha c s i) * (cv μ c' s' (eb ha c s i) (eb ha c s k) -
        cv μ c s (eb ha c s i) (eb ha c s k)) ^ 2 + d ^ 2 * (n * (ε + C * d)) / 2 := by
  have h := spec_upper (c := fun i j => ⟪eb ha c s i, eb ha c' s' j⟫)
    (D := fun i k => cv μ c' s' (eb ha c s i) (eb ha c s k) - cv μ c s (eb ha c s i) (eb ha c s k))
    (l := lam ha c s) (β := lam ha c' s') (f := gf b κ) (f' := gd b κ) (W := gw b κ)
    (fun i k => by
      have := (eb ha c' s').sum_inner_mul_inner (eb ha c s i) (eb ha c s k)
      rw [orthonormal_iff_ite.mp (eb ha c s).orthonormal] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (eb ha c' s' j) (eb ha c s k)])
    (fun j k => by
      have := (eb ha c s).sum_inner_mul_inner (eb ha c' s' j) (eb ha c' s' k)
      rw [orthonormal_iff_ite.mp (eb ha c' s').orthonormal] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (eb ha c s i) (eb ha c' s' j)])
    (fun i k => by
      rw [cv_expand ha c' s' (eb ha c' s') (eb ha c s i) (eb ha c s k), cv_eb ha c s]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [cv_eb ha c' s']
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [real_inner_comm (eb ha c s i), real_inner_comm (eb ha c s k)]; ring) hC
    (fun i j => gf_upper hκ (lam_nonneg ha c s i) (lam_nonneg ha c' s' j)) hW hε hdd
  rw [Fintype.card_fin] at h
  simpa only [cv_eb ha c s, ite_true] using h

end

/-! ### Expansions of the trace potential

The trace potential `pot` is the sum of the scalar potential over the eigenvalues of the
covariance.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma J2.tend2 {F : ℝ → ℝ} {a b : ℝ} (h : J2 F a b) :
    Tendsto (fun h => (F h - F 0 - a * h) / h ^ 2) (𝓝[≠] 0) (𝓝 (b / 2)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (h (ε / 2) (half_pos hε))
  refine ⟨δ, hδ, fun {x} hx hxd => ?_⟩
  have hx' : x ≠ 0 := hx
  have hx0 : 0 < x ^ 2 := by positivity
  have h1 := hb hxd
  rw [Real.dist_eq]
  have e : (F x - F 0 - a * x) / x ^ 2 - b / 2 = (F x - F 0 - a * x - b * x ^ 2 / 2) / x ^ 2 := by
    field_simp
  rw [e, abs_div, abs_of_pos hx0, div_lt_iff₀ hx0]
  nlinarith

private lemma J2.tend1 {F : ℝ → ℝ} {a b : ℝ} (h : J2 F a b) :
    Tendsto (fun h => (F h - F 0) / h) (𝓝[≠] 0) (𝓝 a) := by
  have h1 := h.tend2
  have h2 : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h3 := (h1.mul h2).add_const a
  rw [mul_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have : x ≠ 0 := hx
  field_simp
  ring

private lemma gw_diff_le {b : ℕ} {κ L x y : ℝ} (hκ : 0 ≤ κ) (hx : x ∈ Icc 0 L) (hy : y ∈ Icc 0 L) :
    |gw b κ y - gw b κ x| ≤ L ^ (b + 1) * (3 + b) ^ 2 := by
  have h {z : ℝ} (hz : z ∈ Icc 0 L) : gw b κ z ≤ L ^ (b + 1) * (3 + b) ^ 2 :=
    (gw_le_pow hκ hz.1).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hz.1 hz.2 _) (sq_nonneg _))
  exact abs_sub_le_of_nonneg_of_le (gw_nonneg hκ hy.1) (h hy) (gw_nonneg hκ hx.1) (h hx)

private lemma gd_le {b : ℕ} {κ L x : ℝ} (hκ : 0 ≤ κ) (hx : x ∈ Icc 0 L) :
    gd b κ x ≤ L ^ (b + 2) * (3 + b) := by
  have h0 := (qf_pos hκ x).le
  have h1 := qf_le_one hκ x
  unfold gd
  refine mul_le_mul ((mul_le_of_le_one_right (pow_nonneg hx.1 _) (pow_le_one₀ h0 h1)).trans
    (pow_le_pow_left₀ hx.1 hx.2 _)) ?_ (by positivity) (pow_nonneg (hx.1.trans hx.2) _)
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) b) h1]

private lemma gf_kappa {b : ℕ} {κ κ' L x : ℝ} (hκ : 0 ≤ κ) (hκ' : 0 ≤ κ') (hx : x ∈ Icc 0 L) :
    gf b κ x ≤ gf b κ' x + L ^ (b + 3) * (2 * b * √L) * |κ' - κ| := by
  have h0 := (qf_pos hκ x).le
  have h1 := qf_le_one hκ x
  have h0' := (qf_pos hκ' x).le
  have h1' := qf_le_one hκ' x
  have hL : 0 ≤ L := hx.1.trans hx.2
  have e : qf κ x - qf κ' x = (κ' - κ) * √x * (qf κ x * qf κ' x) := by
    unfold qf
    have := (qf_den_pos hκ x).ne'
    have := (qf_den_pos hκ' x).ne'
    field_simp
    ring
  have h2 : |qf κ x - qf κ' x| ≤ |κ' - κ| * √L := by
    rw [e, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg x),
      abs_of_nonneg (mul_nonneg h0 h0')]
    calc _ ≤ |κ' - κ| * √x * 1 :=
          mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left h0' h1).trans h1') (by positivity)
      _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx.2) (abs_nonneg _)
  have h3 : |qf κ x ^ (2 * b) - qf κ' x ^ (2 * b)| ≤ |qf κ x - qf κ' x| * (2 * b : ℕ) := by
    have := abs_pow_sub_pow_le (qf κ x) (qf κ' x) (2 * b)
    refine this.trans ?_
    have hm : max |qf κ x| |qf κ' x| ≤ 1 := by
      rw [abs_of_nonneg h0, abs_of_nonneg h0']; exact max_le h1 h1'
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hm)
  have h4 : qf κ x ^ (2 * b) - qf κ' x ^ (2 * b) ≤ (2 * b * √L) * |κ' - κ| := by
    refine (le_abs_self _).trans (h3.trans ?_)
    push_cast
    calc _ ≤ |κ' - κ| * √L * (2 * b) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by ring
  have h5 : 0 ≤ x ^ (b + 3) := pow_nonneg hx.1 _
  have h6 : x ^ (b + 3) ≤ L ^ (b + 3) := pow_le_pow_left₀ hx.1 hx.2 _
  have h7 : 0 ≤ (2 * b * √L) * |κ' - κ| := by positivity
  unfold gf
  calc x ^ (b + 3) * qf κ x ^ (2 * b) = x ^ (b + 3) * qf κ' x ^ (2 * b) +
        x ^ (b + 3) * (qf κ x ^ (2 * b) - qf κ' x ^ (2 * b)) := by ring
    _ ≤ x ^ (b + 3) * qf κ' x ^ (2 * b) + L ^ (b + 3) * ((2 * b * √L) * |κ' - κ|) := by
        have := (mul_le_mul_of_nonneg_left h4 h5).trans (mul_le_mul_of_nonneg_right h6 h7)
        linarith
    _ = _ := by ring

variable {R : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}
variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
include ha

/-- the trace potential -/
private noncomputable def pot (b : ℕ) (K : ℝ) (c : E) (s : ℝ) : ℝ :=
  ∑ i, gf b (K * √s) (lam ha c s i)

private lemma pot_nonneg {b : ℕ} {K : ℝ} (hK : 0 ≤ K) (c : E) (s : ℝ) : 0 ≤ pot ha b K c s :=
  Finset.sum_nonneg fun i _ => gf_nonneg (by positivity) (lam_nonneg ha c s i)

/-- upper second order expansion of the potential in space -/
private lemma pot_space {b : ℕ} {K s L : ℝ} (hK : 0 ≤ K) (c v : E) (hL : ∀ c' i, lam ha c' s i ≤ L)
    {T H : Fin n → Fin n → ℝ}
    (hJ : ∀ i k, J2 (fun h => cv μ (c + h • v) s (eb ha c s i) (eb ha c s k)) (T i k) (H i k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝 0, pot ha b K (c + h • v) s ≤ pot ha b K c s +
      (∑ i, gd b (K * √s) (lam ha c s i) * T i i) * h +
      (∑ i, gd b (K * √s) (lam ha c s i) * H i i +
        2 * ∑ i, ∑ k, gw b (K * √s) (lam ha c s i) * T i k ^ 2 + ε) * h ^ 2 / 2 := by
  have hκ : 0 ≤ K * √s := by positivity
  set κ := K * √s
  set S := ∑ i, ∑ k, |T i k| with hS
  have hS0 : 0 ≤ S := by positivity
  obtain ⟨C, hC, hW⟩ := lip_up_to (gw_cont (b := b) hκ) L
    (ε := ε / (4 * (S ^ 2 * n + 1))) (by positivity)
  set ε₀ := ε / (4 * (S ^ 2 * n + 1)) with hε₀
  have hε₀0 : 0 < ε₀ := by positivity
  let D (i k : Fin n) (h : ℝ) : ℝ := cv μ (c + h • v) s (eb ha c s i) (eb ha c s k) -
    cv μ c s (eb ha c s i) (eb ha c s k)
  have t1 (i k) : Tendsto (fun h => D i k h / h) (𝓝[≠] 0) (𝓝 (T i k)) := by
    have := (hJ i k).tend1
    simpa only [zero_smul, add_zero] using this
  have t2 (i k) : Tendsto (fun h => (D i k h - T i k * h) / h ^ 2) (𝓝[≠] 0) (𝓝 (H i k / 2)) := by
    have := (hJ i k).tend2
    simpa only [zero_smul, add_zero] using this
  have tid : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => |x|) (𝓝 0) (𝓝 |0|) := continuous_abs.tendsto 0
    rw [abs_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have tS : Tendsto (fun h => ∑ i, ∑ k, |D i k h / h|) (𝓝[≠] 0) (𝓝 S) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => (t1 i k).abs
  have hlim : Tendsto (fun h => ∑ i, gd b κ (lam ha c s i) * ((D i i h - T i i * h) / h ^ 2) +
      ∑ i, ∑ k, gw b κ (lam ha c s i) * (D i k h / h) ^ 2 +
      (∑ i, ∑ k, |D i k h / h|) ^ 2 * (n * (ε₀ + C * ((∑ i, ∑ k, |D i k h / h|) * |h|))) / 2)
      (𝓝[≠] 0) (𝓝 (∑ i, gd b κ (lam ha c s i) * (H i i / 2) +
        ∑ i, ∑ k, gw b κ (lam ha c s i) * T i k ^ 2 + S ^ 2 * (n * (ε₀ + C * (S * 0))) / 2)) := by
    refine ((tendsto_finsetSum _ fun i _ => (t2 i i).const_mul _).add
      (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
        ((t1 i k).pow 2).const_mul _)).add ?_
    exact ((tS.pow 2).mul ((((tS.mul tid).const_mul C).const_add ε₀).const_mul (n : ℝ))).div_const 2
  have hlt : ∑ i, gd b κ (lam ha c s i) * (H i i / 2) +
      ∑ i, ∑ k, gw b κ (lam ha c s i) * T i k ^ 2 + S ^ 2 * (n * (ε₀ + C * (S * 0))) / 2 <
      (∑ i, gd b κ (lam ha c s i) * H i i +
        2 * ∑ i, ∑ k, gw b κ (lam ha c s i) * T i k ^ 2 + ε) / 2 := by
    have e1 : ∑ i, gd b κ (lam ha c s i) * (H i i / 2) =
        (∑ i, gd b κ (lam ha c s i) * H i i) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : S ^ 2 * (n * (ε₀ + C * (S * 0))) ≤ ε / 4 := by
      rw [mul_zero, mul_zero, add_zero, hε₀, ← mul_assoc, mul_div_assoc', div_le_div_iff₀
        (by positivity) (by norm_num)]
      nlinarith [show 0 ≤ S ^ 2 * n by positivity]
    rw [e1]
    linarith
  have hev := hlim.eventually_lt_const hlt
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with h hh
  by_cases h0 : h = 0
  · subst h0; simp
  have hh := hh h0
  have hh2 : 0 < h ^ 2 := by positivity
  have hup := pot_upper ha hκ c (c + h • v) s s hC hε₀0.le
    (d := ∑ i, ∑ k, |D i k h|) (fun i j => hW _ ⟨lam_nonneg ha c s i, hL c i⟩ _
      ⟨lam_nonneg ha _ s j, hL _ j⟩) le_rfl
  have ed : ∑ i, ∑ k, |D i k h| = (∑ i, ∑ k, |D i k h / h|) * |h| := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr h0)]
  have hm := mul_lt_mul_of_pos_right hh hh2
  have e3 : (∑ i, gd b κ (lam ha c s i) * ((D i i h - T i i * h) / h ^ 2)) * h ^ 2 =
      ∑ i, gd b κ (lam ha c s i) * D i i h - (∑ i, gd b κ (lam ha c s i) * T i i) * h := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have e4 : (∑ i, ∑ k, gw b κ (lam ha c s i) * (D i k h / h) ^ 2) * h ^ 2 =
      ∑ i, ∑ k, gw b κ (lam ha c s i) * D i k h ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp
  have e5 : (∑ i, ∑ k, |D i k h / h|) ^ 2 * (n * (ε₀ + C * ((∑ i, ∑ k, |D i k h / h|) * |h|))) /
      2 * h ^ 2 = (∑ i, ∑ k, |D i k h|) ^ 2 * (n * (ε₀ + C * ∑ i, ∑ k, |D i k h|)) / 2 := by
    rw [ed, mul_pow, sq_abs]; ring
  rw [add_mul, add_mul, e3, e4, e5] at hm
  have e6 : ∀ i, cv μ (c + h • v) s (eb ha c s i) (eb ha c s i) - lam ha c s i = D i i h :=
    fun i => by simp only [D]; rw [lam_eq ha c s i]
  simp_rw [e6] at hup
  change pot ha b K (c + h • v) s ≤ pot ha b K c s + ∑ i, gd b κ (lam ha c s i) * D i i h +
    ∑ i, ∑ k, gw b κ (lam ha c s i) * D i k h ^ 2 + _ at hup
  linarith

omit [IsFiniteMeasure μ] [NeZero μ] ha in
private lemma qf_tend {κ : ℝ} (hκ : 0 ≤ κ) {f : ℝ → ℝ} {F : Filter ℝ} (hf : Tendsto f F (𝓝 κ))
    (x : ℝ) :
    Tendsto (fun t => qf (f t) x) F (𝓝 (qf κ x)) :=
  ((hf.mul_const _).const_add 1).inv₀ (qf_den_pos hκ x).ne'

omit [IsFiniteMeasure μ] [NeZero μ] ha in
private lemma gd_tend {b : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {f : ℝ → ℝ} {F : Filter ℝ}
    (hf : Tendsto f F (𝓝 κ))
    (x : ℝ) : Tendsto (fun t => gd b (f t) x) F (𝓝 (gd b κ x)) := by
  have h := qf_tend hκ hf x
  exact ((h.pow (2 * b)).const_mul (x ^ (b + 2))).mul ((h.const_mul (b : ℝ)).const_add 3)

omit [IsFiniteMeasure μ] [NeZero μ] ha in
private lemma gw_tend {b : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) {f : ℝ → ℝ} {F : Filter ℝ}
    (hf : Tendsto f F (𝓝 κ))
    (x : ℝ) : Tendsto (fun t => gw b (f t) x) F (𝓝 (gw b κ x)) := by
  have h := qf_tend hκ hf x
  exact ((h.pow (2 * b)).const_mul (x ^ (b + 1))).mul (((h.const_mul (b : ℝ)).const_add 3).pow 2)

omit [IsFiniteMeasure μ] [NeZero μ] ha in
/-- first order expansion of the upper bound of the potential, for abstract coefficients -/
private lemma time_aux {g d w : Fin n → ℝ → ℝ} {D : Fin n → Fin n → ℝ → ℝ} {G g₀ d₀ w₀ : Fin n → ℝ}
    {T : Fin n → Fin n → ℝ} {A ε : ℝ} (hε : 0 < ε)
    (hg : ∀ i, Tendsto (fun t => (g i t - g₀ i) / t) (𝓝[>] 0) (𝓝 (G i)))
    (hd : ∀ i, Tendsto (d i) (𝓝[>] 0) (𝓝 (d₀ i))) (hw : ∀ i, Tendsto (w i) (𝓝[>] 0) (𝓝 (w₀ i)))
    (hD : ∀ i k, Tendsto (fun t => D i k t / t) (𝓝[>] 0) (𝓝 (T i k))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∑ i, g i t + ∑ i, d i t * D i i t + ∑ i, ∑ k, w i t * D i k t ^ 2 +
      (∑ i, ∑ k, |D i k t|) ^ 2 * A ≤ ∑ i, g₀ i + (∑ i, G i + ∑ i, d₀ i * T i i + ε) * t := by
  have tid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have l1 : Tendsto (fun t => ∑ i, (g i t - g₀ i) / t) (𝓝[>] 0) (𝓝 (∑ i, G i)) :=
    tendsto_finsetSum _ fun i _ => hg i
  have l2 : Tendsto (fun t => ∑ i, d i t * (D i i t / t)) (𝓝[>] 0) (𝓝 (∑ i, d₀ i * T i i)) :=
    tendsto_finsetSum _ fun i _ => (hd i).mul (hD i i)
  have l3 : Tendsto (fun t => ∑ i, ∑ k, w i t * ((D i k t / t) ^ 2 * t)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t => ∑ i, ∑ k, w i t * ((D i k t / t) ^ 2 * t)) (𝓝[>] 0)
      (𝓝 (∑ i, ∑ k, w₀ i * (T i k ^ 2 * 0))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
        (hw i).mul (((hD i k).pow 2).mul tid)
    simpa using this
  have l4 : Tendsto (fun t => (∑ i, ∑ k, |D i k t / t|) ^ 2 * t * A) (𝓝[>] 0) (𝓝 0) := by
    have := (((tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun k _ =>
      (hD i k).abs).pow 2).mul tid).mul_const A
    simpa using this
  have hlim := ((l1.add l2).add l3).add l4
  rw [add_zero, add_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (show _ < ∑ i, G i +
    ∑ i, d₀ i * T i i + ε by linarith), self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  have hm := mul_lt_mul_of_pos_right ht ht0
  have e1 : (∑ i, (g i t - g₀ i) / t) * t = ∑ i, g i t - ∑ i, g₀ i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => div_mul_cancel₀ _ ht0.ne'
  have e2 : (∑ i, d i t * (D i i t / t)) * t = ∑ i, d i t * D i i t := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, div_mul_cancel₀ _ ht0.ne']
  have e3 : (∑ i, ∑ k, w i t * ((D i k t / t) ^ 2 * t)) * t =
      ∑ i, ∑ k, w i t * D i k t ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := ht0.ne'
    field_simp
  have e4 : (∑ i, ∑ k, |D i k t / t|) ^ 2 * t * A * t = (∑ i, ∑ k, |D i k t|) ^ 2 * A := by
    have ed : ∑ i, ∑ k, |D i k t| = (∑ i, ∑ k, |D i k t / t|) * t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [abs_div, abs_of_pos ht0, div_mul_cancel₀ _ ht0.ne']
    rw [ed]; ring
  rw [add_mul, add_mul, add_mul, e1, e2, e3, e4] at hm
  linarith

/-- upper first order expansion of the potential in time -/
private lemma pot_time {b : ℕ} {K s L : ℝ} (hK : 0 ≤ K) (hs : 0 < s) (hL0 : 0 ≤ L) (c : E)
    (hL : ∀ s' ≥ s, ∀ i, lam ha c s' i ≤ L) {T : Fin n → Fin n → ℝ}
    (hJ : ∀ i k, HasDerivAt (fun r => cv μ c r (eb ha c s i) (eb ha c s k)) (T i k) s)
    {G : Fin n → ℝ} (hG : ∀ i, HasDerivAt (fun r => gf b (K * √r) (lam ha c s i)) (G i) s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, pot ha b K c (s + t) ≤ pot ha b K c s +
      (∑ i, G i + ∑ i, gd b (K * √s) (lam ha c s i) * T i i + ε) * t := by
  have hsh {F : ℝ → ℝ} {F' : ℝ} (hF : HasDerivAt F F' s) :
      Tendsto (fun t => (F (s + t) - F s) / t) (𝓝[>] 0) (𝓝 F') := by
    have := hF.tendsto_slope_zero_right
    refine this.congr fun t => ?_
    rw [smul_eq_mul, inv_mul_eq_div]
  have hκ0 : 0 ≤ K * √s := by positivity
  have tsq : Tendsto (fun t : ℝ => K * √(s + t)) (𝓝[>] 0) (𝓝 (K * √s)) := by
    have : Tendsto (fun t : ℝ => K * √(s + t)) (𝓝 0) (𝓝 (K * √(s + 0))) :=
      (by fun_prop : Continuous fun t : ℝ => K * √(s + t)).tendsto 0
    rw [add_zero] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  obtain ⟨l, hl⟩ : ∃ l, l = lam ha c s := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Fin n → Fin n → ℝ → ℝ, F = fun i k r =>
    cv μ c r (eb ha c s i) (eb ha c s k) := ⟨_, rfl⟩
  have hJ' (i k) : HasDerivAt (F i k) (T i k) s := by rw [hF]; exact hJ i k
  rw [← hl] at hG
  have h1 (i) := hsh (hG i)
  have h2 (i k) := hsh (hJ' i k)
  have h3 (i) := gd_tend (b := b) hκ0 tsq (l i)
  have h4 (i) := gw_tend (b := b) hκ0 tsq (l i)
  have haux := time_aux (g := fun i t => gf b (K * √(s + t)) (l i))
    (d := fun i t => gd b (K * √(s + t)) (l i)) (w := fun i t => gw b (K * √(s + t)) (l i))
    (D := fun i k t => F i k (s + t) - F i k s) (G := G) (g₀ := fun i => gf b (K * √s) (l i))
    (d₀ := fun i => gd b (K * √s) (l i)) (w₀ := fun i => gw b (K * √s) (l i)) (T := T)
    (A := n * (L ^ (b + 1) * (3 + b) ^ 2) / 2) hε
    h1 h3 h4 h2
  subst hl hF
  filter_upwards [haux, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  have hκ : 0 ≤ K * √(s + t) := by positivity
  have hup := pot_upper ha (b := b) hκ c c s (s + t) (ε := L ^ (b + 1) * (3 + b) ^ 2) (C := 0)
    le_rfl (by positivity) (d := ∑ i, ∑ k, |cv μ c (s + t) (eb ha c s i) (eb ha c s k) -
      cv μ c s (eb ha c s i) (eb ha c s k)|) (fun i j => by
      rw [zero_mul, add_zero]
      exact gw_diff_le hκ ⟨lam_nonneg ha c s i, hL s le_rfl i⟩
        ⟨lam_nonneg ha _ _ j, hL _ (by linarith) j⟩) le_rfl
  rw [zero_mul, add_zero] at hup
  simp_rw [lam_eq ha c s] at hup ht ⊢
  unfold pot
  simp_rw [lam_eq ha c s]
  refine hup.trans (le_trans (le_of_eq ?_) ht)
  ring

/-- lower semicontinuity of the potential -/
private lemma pot_lsc {b : ℕ} {K s₀ L : ℝ} (hK : 0 ≤ K) (hL0 : 0 ≤ L) (c₀ : E)
    (hL : ∀ᶠ q : E × ℝ in 𝓝 (c₀, s₀), ∀ i, lam ha q.1 q.2 i ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : E × ℝ in 𝓝 (c₀, s₀), pot ha b K c₀ s₀ < pot ha b K q.1 q.2 + ε := by
  obtain ⟨η, hηe⟩ : ∃ η, η = cvd μ c₀ s₀ := ⟨_, rfl⟩
  have hη : Tendsto η (𝓝 (c₀, s₀)) (𝓝 0) := by rw [hηe]; exact cvd_tend ha c₀ s₀
  have hη0 (q) : 0 ≤ η q := by rw [hηe]; unfold cvd; positivity
  have hdiff (q : E × ℝ) (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
      |cv μ c₀ s₀ v w - cv μ q.1 q.2 v w| ≤ η q := by rw [hηe]; exact cvd_le ha c₀ s₀ q hv hw
  obtain ⟨M, hM⟩ : ∃ M, M = L ^ (b + 1) * (3 + b) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = L ^ (b + 2) * (3 + b) := ⟨_, rfl⟩
  have hM10 : 0 ≤ M₁ := by rw [hM₁]; positivity
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = L ^ (b + 3) * (2 * b * √L) := ⟨_, rfl⟩
  have hkc : Tendsto (fun q : E × ℝ => |K * √q.2 - K * √s₀|) (𝓝 (c₀, s₀)) (𝓝 0) := by
    have hc : Continuous fun q : E × ℝ => |K * √q.2 - K * √s₀| := by fun_prop
    have := hc.tendsto (c₀, s₀)
    simpa using this
  have hlim : Tendsto (fun q => n * (M₂ * |K * √q.2 - K * √s₀|) + n * (M₁ * η q) +
      n * (n * (M * η q ^ 2)) + (n * (n * η q)) ^ 2 * (n * M) / 2) (𝓝 (c₀, s₀)) (𝓝 0) := by
    have := ((((hkc.const_mul M₂).const_mul (n : ℝ)).add ((hη.const_mul M₁).const_mul (n : ℝ))).add
      (((hη.pow 2).const_mul M).const_mul (n : ℝ) |>.const_mul (n : ℝ))).add
      ((((hη.const_mul (n : ℝ)).const_mul (n : ℝ)).pow 2).mul_const (n * M) |>.div_const 2)
    simpa using this
  filter_upwards [hL, hlim.eventually_lt_const hε] with q hq hlt
  have hκ : 0 ≤ K * √s₀ := by positivity
  have hκ' : 0 ≤ K * √q.2 := by positivity
  have hq0 : ∀ i, lam ha c₀ s₀ i ≤ L := hL.self_of_nhds
  have hDb (i k) : |cv μ c₀ s₀ (eb ha q.1 q.2 i) (eb ha q.1 q.2 k) -
      cv μ q.1 q.2 (eb ha q.1 q.2 i) (eb ha q.1 q.2 k)| ≤ η q :=
    hdiff q _ _ ((eb ha q.1 q.2).norm_eq_one i) ((eb ha q.1 q.2).norm_eq_one k)
  have hup := pot_upper ha (b := b) hκ q.1 c₀ q.2 s₀ (ε := M) (C := 0) le_rfl hM0
    (d := n * (n * η q)) (fun i j => by
      rw [zero_mul, add_zero, hM]
      exact gw_diff_le hκ ⟨lam_nonneg ha _ _ i, hq i⟩ ⟨lam_nonneg ha _ _ j, hq0 j⟩)
    ((Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hDb i k).trans (by simp))
  rw [zero_mul, add_zero] at hup
  have b1 : ∑ i, gf b (K * √s₀) (lam ha q.1 q.2 i) ≤ pot ha b K q.1 q.2 +
      n * (M₂ * |K * √q.2 - K * √s₀|) := by
    unfold pot
    calc _ ≤ ∑ i, (gf b (K * √q.2) (lam ha q.1 q.2 i) + M₂ * |K * √q.2 - K * √s₀|) :=
          Finset.sum_le_sum fun i _ => by
            rw [hM₂]; exact gf_kappa hκ hκ' ⟨lam_nonneg ha _ _ i, hq i⟩
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have b2 : ∑ i, gd b (K * √s₀) (lam ha q.1 q.2 i) * (cv μ c₀ s₀ (eb ha q.1 q.2 i)
      (eb ha q.1 q.2 i) - lam ha q.1 q.2 i) ≤ n * (M₁ * η q) := by
    calc _ ≤ ∑ _i : Fin n, M₁ * η q := Finset.sum_le_sum fun i _ => by
          have h1 : gd b (K * √s₀) (lam ha q.1 q.2 i) ≤ M₁ := by
            rw [hM₁]; exact gd_le hκ ⟨lam_nonneg ha _ _ i, hq i⟩
          have h2 := (le_abs_self _).trans (hDb i i)
          rw [← lam_eq ha q.1 q.2 i] at h2
          exact (mul_le_mul_of_nonneg_left h2 (gd_nonneg hκ (lam_nonneg ha _ _ i))).trans
            (mul_le_mul_of_nonneg_right h1 (hη0 q))
      _ = _ := by simp
  have b3 : ∑ i, ∑ k, gw b (K * √s₀) (lam ha q.1 q.2 i) * (cv μ c₀ s₀ (eb ha q.1 q.2 i)
      (eb ha q.1 q.2 k) - cv μ q.1 q.2 (eb ha q.1 q.2 i) (eb ha q.1 q.2 k)) ^ 2 ≤
      n * (n * (M * η q ^ 2)) := by
    calc _ ≤ ∑ _i : Fin n, ∑ _k : Fin n, M * η q ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
            have h1 : gw b (K * √s₀) (lam ha q.1 q.2 i) ≤ M := by
              rw [hM]
              exact (gw_le_pow hκ (lam_nonneg ha _ _ i)).trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (lam_nonneg ha _ _ i) (hq i) _) (sq_nonneg _))
            rw [← sq_abs (cv μ c₀ s₀ _ _ - _)]
            exact mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) (hDb i k) 2) (sq_nonneg _) hM0
      _ = _ := by simp
  change pot ha b K c₀ s₀ ≤ _ at hup
  linarith

end

/-! ### The inequalities at a point

At a fixed tilt we bound the pairing term by Cauchy–Schwarz, and we bound the third moment terms
in the expansion of the potential by its dissipation.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {R : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}

/-- covariance of two functions under a tilt -/
private noncomputable def cf (μ : Measure E) (f g : E → ℝ) (c : E) (s : ℝ) : ℝ :=
  mn μ (fun x => f x * g x) c s - mn μ f c s * mn μ g c s

/-- centred function -/
private noncomputable def ce (μ : Measure E) (c : E) (s : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  f x - mn μ f c s

variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)

/-- centred coordinates in the eigenbasis -/
private noncomputable def yy (c : E) (s : ℝ) (i : Fin n) : E → ℝ :=
  ce μ c s fun x => ⟪eb ha c s i, x⟫

omit [IsFiniteMeasure μ] [NeZero μ] in
private lemma ce_cont {f : E → ℝ} (hf : Continuous f) (c : E) (s : ℝ) : Continuous
    (ce μ c s f) := by
  unfold ce; fun_prop

private lemma yy_cont (c : E) (s : ℝ) (i : Fin n) : Continuous (yy ha c s i) :=
  ce_cont (by fun_prop) c s

include ha

private lemma ce_mean {f : E → ℝ} (hf : Continuous f) (c : E) (s : ℝ) : mn μ
    (ce μ c s f) c s = 0 := by
  have := tprob ha c s
  unfold ce
  change ∫ x, (f x - mn μ f c s) ∂_ = 0
  rw [integral_sub (tint ha hf c s) (integrable_const _)]
  simp [mn]

private lemma cf_ce {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (c c' : E) (s s' : ℝ) :
    cf μ (ce μ c s f) (ce μ c s g) c' s' = cf μ f g c' s' :=
  cov_centre ha hf hg _ _ c' s'

/-- expansion of a covariance along an eigenvector -/
private lemma cf_line {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (c : E) (s : ℝ)
    (i : Fin n) :
    J2 (fun h => cf μ f g (c + h • eb ha c s i) s)
      (mn μ (fun x => yy ha c s i x * (ce μ c s f x * ce μ c s g x)) c s)
      (mn μ (fun x => yy ha c s i x ^ 2 * (ce μ c s f x * ce μ c s g x)) c s -
        mn μ (fun x => ce μ c s f x * ce μ c s g x) c s * mn μ (fun x => yy ha c s i x ^ 2) c s -
        2 * (mn μ (fun x => yy ha c s i x * ce μ c s f x) c s *
          mn μ (fun x => yy ha c s i x * ce μ c s g x) c s)) := by
  have := cov_J2 ha (ce_cont hf c s) (ce_cont hg c s) c (eb ha c s i) s (y := yy ha c s i)
    (fun x => rfl) (ce_mean ha (by fun_prop) c s) (ce_mean ha hf c s) (ce_mean ha hg c s)
  have e : (fun h : ℝ => cf μ f g (c + h • eb ha c s i) s) = fun h : ℝ =>
      cf μ (ce μ c s f) (ce μ c s g) (c + h • eb ha c s i) s :=
    funext fun h => (cf_ce ha hf hg c _ s s).symm
  rw [e]
  exact this

private lemma cf_time {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (c : E) (s : ℝ) :
    HasDerivAt (fun r => cf μ f g c r)
      (-(mn μ (fun x => ‖x‖ ^ 2 * (ce μ c s f x * ce μ c s g x)) c s -
        mn μ (fun x => ce μ c s f x * ce μ c s g x) c s * mn μ (fun x => ‖x‖ ^ 2) c s) / 2) s := by
  have := cov_time ha (ce_cont hf c s) (ce_cont hg c s) c s (ce_mean ha hf c s) (ce_mean ha hg c s)
  have e : (fun r => cf μ f g c r) = fun r => cf μ (ce μ c s f) (ce μ c s g) c r :=
    funext fun r => (cf_ce ha hf hg c c s r).symm
  rw [e]
  exact this

/-- the generator applied to a covariance -/
private lemma cf_op {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (c : E) (s : ℝ) :
    -(mn μ (fun x => ‖x‖ ^ 2 * (ce μ c s f x * ce μ c s g x)) c s -
        mn μ (fun x => ce μ c s f x * ce μ c s g x) c s * mn μ (fun x => ‖x‖ ^ 2) c s) / 2 +
      (∑ i, (mn μ (fun x => yy ha c s i x ^ 2 * (ce μ c s f x * ce μ c s g x)) c s -
        mn μ (fun x => ce μ c s f x * ce μ c s g x) c s * mn μ (fun x => yy ha c s i x ^ 2) c s -
        2 * (mn μ (fun x => yy ha c s i x * ce μ c s f x) c s *
          mn μ (fun x => yy ha c s i x * ce μ c s g x) c s))) / 2 +
      ∑ i, mn μ (fun x => ⟪eb ha c s i, x⟫) c s *
        mn μ (fun x => yy ha c s i x * (ce μ c s f x * ce μ c s g x)) c s =
      -∑ i, mn μ (fun x => yy ha c s i x * ce μ c s f x) c s *
          mn μ (fun x => yy ha c s i x * ce μ c s g x) c s := by
  have h := mn_sq_expand ha (f := fun x => ce μ c s f x * ce μ c s g x)
    ((ce_cont hf c s).mul (ce_cont hg c s)) c s (eb ha c s) (y := yy ha c s)
    (a := fun i => mn μ (fun x => ⟪eb ha c s i, x⟫) c s) (fun i x => rfl)
    (fun i => ce_mean ha (by fun_prop) c s)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- second moments of the centred eigencoordinates -/
private lemma yy_mul (c : E) (s : ℝ) (i j : Fin n) :
    mn μ (fun x => yy ha c s i x * yy ha c s j x) c s = if i = j then lam ha c s i else 0 := by
  have h := cf_ce ha (f := fun x => ⟪eb ha c s i, x⟫) (g := fun x => ⟪eb ha c s j, x⟫)
    (by fun_prop) (by fun_prop) c c s s
  have h2 := cv_eb ha c s i j
  unfold cf at h
  rw [ce_mean ha (by fun_prop) c s, zero_mul, sub_zero] at h
  rw [← h2]
  exact h

/-- pairing of the centred eigencoordinates with a linear function -/
private lemma yy_lin (c : E) (s : ℝ) (i : Fin n) (w : E) :
    mn μ (fun x => yy ha c s i x * ce μ c s (fun x => ⟪w, x⟫) x) c s =
      lam ha c s i * ⟪eb ha c s i, w⟫ := by
  have h := cf_ce ha (f := fun x => ⟪eb ha c s i, x⟫) (g := fun x => ⟪w, x⟫)
    (by fun_prop) (by fun_prop) c c s s
  unfold cf at h
  rw [ce_mean ha (by fun_prop) c s, zero_mul, sub_zero] at h
  have h2 : cv μ c s (eb ha c s i) w = lam ha c s i * ⟪eb ha c s i, w⟫ := by
    rw [cv_expand ha c s (eb ha c s)]
    simp_rw [cv_eb ha c s, orthonormal_iff_ite.mp (eb ha c s).orthonormal]
    simp
    ring
  rw [← h2]
  exact h

/-- **First inequality at a point**: the pairing term. -/
private lemma pair_le (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x))
    {φ : Fin n → E → ℝ} (hφ : ∀ i, TF (φ i)) (c : E) {s : ℝ} (hs : 0 < s)
    (e : OrthonormalBasis (Fin n) ℝ E) :
    (∑ i, ∑ k, mn μ (fun x => yy ha c s k x * ce μ c s (fun x => ⟪e i, x⟫) x) c s *
      mn μ (fun x => yy ha c s k x * ce μ c s (φ i) x) c s) ^ 2 ≤
      (∑ k, lam ha c s k ^ 3) * (s⁻¹ * mn μ (fun x => ∑ i, ∑ j, pd j (φ i) x ^ 2) c s) := by
  have hpr := tprob ha c s
  set P := μ.tilted (shellTilt c s) with hP
  have hφc (i) := (hφ i).1.continuous
  have hy := yy_cont ha c s
  have hti {F : E → ℝ} (hF : Continuous F) : Integrable F P := tint ha hF c s
  have hcφ (i) : Continuous (ce μ c s (φ i)) := ce_cont (hφc i) c s
  let G (i : Fin n) (x : E) : ℝ := ∑ k, lam ha c s k * ⟪eb ha c s k, e i⟫ * yy ha c s k x
  have hG (i) : Continuous (G i) := by unfold G; fun_prop
  have h1 (i) : ∑ k, mn μ (fun x => yy ha c s k x * ce μ c s (fun x => ⟪e i, x⟫) x) c s *
      mn μ (fun x => yy ha c s k x * ce μ c s (φ i) x) c s = ∫ x, G i x * ce μ c s (φ i) x ∂P := by
    have : ∀ x, G i x * ce μ c s (φ i) x = ∑ k, lam ha c s k * ⟪eb ha c s k, e i⟫ *
        (yy ha c s k x * ce μ c s (φ i) x) := fun x => by
      simp only [G, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [this]
    rw [integral_finsetSum _ fun k _ => hti (by fun_prop)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, yy_lin ha c s k (e i)]
    rfl
  simp_rw [h1]
  refine (csw (fun i => hti ((hG i).pow 2)) (fun i => hti ((hcφ i).pow 2))
    (fun i => hti ((hG i).mul (hcφ i)))).trans ?_
  refine mul_le_mul (le_of_eq ?_) ?_ (Finset.sum_nonneg fun i _ => integral_nonneg fun x =>
    sq_nonneg _) (Finset.sum_nonneg fun k _ => pow_nonneg (lam_nonneg ha c s k) 3)
  · have h2 (i) : ∫ x, G i x ^ 2 ∂P = ∑ k, lam ha c s k ^ 3 * ⟪eb ha c s k, e i⟫ ^ 2 := by
      have : ∀ x, G i x ^ 2 = ∑ k, ∑ m, lam ha c s k * ⟪eb ha c s k, e i⟫ *
          (lam ha c s m * ⟪eb ha c s m, e i⟫) * (yy ha c s k x * yy ha c s m x) := fun x => by
        simp only [G]
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun m _ => by ring
      simp_rw [this]
      rw [integral_finsetSum _ fun k _ => hti (by fun_prop)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun m _ => hti (by fun_prop)]
      have h3 (m) : ∫ x, lam ha c s k * ⟪eb ha c s k, e i⟫ *
          (lam ha c s m * ⟪eb ha c s m, e i⟫) * (yy ha c s k x * yy ha c s m x) ∂P =
          lam ha c s k * ⟪eb ha c s k, e i⟫ * (lam ha c s m * ⟪eb ha c s m, e i⟫) *
            if k = m then lam ha c s k else 0 := by
        rw [integral_const_mul, ← yy_mul ha c s k m]
        rfl
      simp_rw [h3]
      simp
      ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    have h4 := e.sum_sq_norm_inner_left (eb ha c s k)
    simp only [Real.norm_eq_abs, sq_abs, (eb ha c s).norm_eq_one, one_pow] at h4
    rw [h4, mul_one]
  · rw [mn_sum ha _ (f := fun i x => ∑ j, pd j (φ i) x ^ 2) fun i =>
      continuous_finsetSum _ fun j _ => ((hφ i).pd j).1.continuous.pow 2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mn_sum ha _ (f := fun j x => pd j (φ i) x ^ 2) fun j =>
      ((hφ i).pd j).1.continuous.pow 2]
    exact poin_TF hs (hp.midpointBound_tilted hd c s) (hφ i)

omit [IsFiniteMeasure μ] [NeZero μ] ha in
/-- assigning each triple to its largest index -/
private lemma triple_le {l W : Fin n → ℝ} {S : Fin n → Fin n → Fin n → ℝ}
    (hS : ∀ i j k, 0 ≤ S i j k)
    (h1 : ∀ i j k, S i j k = S j i k) (h2 : ∀ i j k, S i j k = S i k j)
    (hW0 : ∀ i, 0 ≤ W i) (hW : ∀ i j, l i ≤ l j → W i ≤ W j) :
    ∑ m, ∑ i, ∑ k, W i * S m i k ≤
      3 * ∑ m, W m * ∑ i, ∑ k, (if l i ≤ l m ∧ l k ≤ l m then S m i k else 0) := by
  let U (m i k : Fin n) : ℝ := W m * (if l i ≤ l m ∧ l k ≤ l m then S m i k else 0)
  have hU (m i k) : 0 ≤ U m i k := mul_nonneg (hW0 m) (by split_ifs; exacts [hS _ _ _, le_rfl])
  have key (m i k) : W i * S m i k ≤ U m i k + U i m k + U k m i := by
    have e2 : S i m k = S m i k := h1 i m k
    have e3 : S k m i = S m i k := by rw [h1 k m i, h2 m k i]
    rcases le_total (l i) (l m) with h | h <;> rcases le_total (l k) (l m) with h' | h' <;>
      rcases le_total (l i) (l k) with h'' | h''
    all_goals
      first
      | (have a : l i ≤ l m ∧ l k ≤ l m := ⟨by linarith, by linarith⟩
         have : U m i k = W m * S m i k := by simp only [U, ite_eq_left a]
         have := mul_le_mul_of_nonneg_right (hW i m a.1) (hS m i k)
         linarith [hU i m k, hU k m i])
      | (have a : l m ≤ l i ∧ l k ≤ l i := ⟨by linarith, by linarith⟩
         have : U i m k = W i * S m i k := by simp only [U, ite_eq_left a, e2]
         linarith [hU m i k, hU k m i])
      | (have a : l m ≤ l k ∧ l i ≤ l k := ⟨by linarith, by linarith⟩
         have : U k m i = W k * S m i k := by simp only [U, ite_eq_left a, e3]
         have := mul_le_mul_of_nonneg_right (hW i k a.2) (hS m i k)
         linarith [hU m i k, hU i m k])
  have hsum : ∑ m, ∑ i, ∑ k, U m i k = ∑ m, W m * ∑ i, ∑ k,
      (if l i ≤ l m ∧ l k ≤ l m then S m i k else 0) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have s2 : ∑ m, ∑ i, ∑ k, U i m k = ∑ m, ∑ i, ∑ k, U m i k := Finset.sum_comm
  have s3 : ∑ m, ∑ i, ∑ k, U k m i = ∑ m, ∑ i, ∑ k, U m i k := by
    calc _ = ∑ m, ∑ k, ∑ i, U k m i := Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc _ ≤ ∑ m, ∑ i, ∑ k, (U m i k + U i m k + U k m i) :=
        Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
          key m i k
    _ = 3 * ∑ m, ∑ i, ∑ k, U m i k := by
        simp only [Finset.sum_add_distrib]
        rw [s2, s3]; ring
    _ = _ := by rw [hsum]

/-- **Second inequality at a point**: dissipation of the potential. -/
private lemma diss_le (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x))
    {b : ℕ} (hb : 500 ≤ b) (c : E) {s : ℝ} (hs : 0 < s) :
    ∑ i, -(lam ha c s i ^ (b + 3) * qf (48 * b * √s) (lam ha c s i) ^ (2 * b) *
        (√(lam ha c s i) / √s) * (b * (48 * b) * qf (48 * b * √s) (lam ha c s i))) +
      ∑ m, ∑ i, ∑ k, gw b (48 * b * √s) (lam ha c s i) *
        mn μ (fun x => yy ha c s m x * (yy ha c s i x * yy ha c s k x)) c s ^ 2 ≤
      -(√s)⁻¹ * ∑ i, lam ha c s i ^ (b + 3) * √(lam ha c s i) *
        qf (48 * b * √s) (lam ha c s i) ^ (2 * b) := by
  have hκ : (0 : ℝ) ≤ 48 * b * √s := by positivity
  set l := lam ha c s with hl
  have hl0 := lam_nonneg ha c s
  have hl1 (i) : s * l i ≤ 1 := by
    have := lam_le ha hp hd c hs i
    rw [le_div_iff₀ hs] at this
    linarith
  set T : Fin n → Fin n → Fin n → ℝ := fun m i k =>
    mn μ (fun x => yy ha c s m x * (yy ha c s i x * yy ha c s k x)) c s with hT
  have t1 : ∑ m, ∑ i, ∑ k, gw b (48 * b * √s) (l i) * T m i k ^ 2 ≤
      3 * ∑ m, gw b (48 * b * √s) (l m) *
        ∑ i, ∑ k, (if l i ≤ l m ∧ l k ≤ l m then T m i k ^ 2 else 0) := by
    refine triple_le (l := l) (W := fun i => gw b (48 * b * √s) (l i))
      (S := fun m i k => T m i k ^ 2) (fun _ _ _ => sq_nonneg _) (fun i j k => ?_)
      (fun i j k => ?_) (fun i => gw_nonneg hκ (hl0 i)) (fun i j h => gw_mono hκ (hl0 i) h)
    · simp only [hT]; congr 2; ext x; ring
    · simp only [hT]; congr 2; ext x; ring
  have t2 (m) : gw b (48 * b * √s) (l m) *
      ∑ i, ∑ k, (if l i ≤ l m ∧ l k ≤ l m then T m i k ^ 2 else 0) ≤
      4 * (gw b (48 * b * √s) (l m) * (√(l m / s) * l m * l m)) := by
    rcases (hl0 m).eq_or_lt with h | h
    · have : gw b (48 * b * √s) (l m) = 0 := by
        rw [show l m = 0 from h.symm]; simp [gw]
      rw [this]; simp
    · have h3 := third_le ha hp hd c hs (eb ha c s) (y := yy ha c s) (l := l) (fun i x => rfl)
        (fun i => ce_mean ha (by fun_prop) c s) hl0 (yy_mul ha c s) h m
      have e : ∑ i, ∑ k, (if l i ≤ l m ∧ l k ≤ l m then T m i k ^ 2 else 0) =
          ∑ i, ∑ k, (if l i ≤ l m ∧ l k ≤ l m then T m i k else 0) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [e]
      calc _ ≤ gw b (48 * b * √s) (l m) * (4 * √(l m / s) * l m * l m) :=
            mul_le_mul_of_nonneg_left h3 (gw_nonneg hκ (hl0 m))
        _ = _ := by ring
  have t3 : ∑ m, ∑ i, ∑ k, gw b (48 * b * √s) (l i) * T m i k ^ 2 ≤
      ∑ m, 12 * (gw b (48 * b * √s) (l m) * (√(l m / s) * l m * l m)) := by
    refine t1.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => by linarith [t2 m]
  calc _ ≤ ∑ i, (-(l i ^ (b + 3) * qf (48 * b * √s) (l i) ^ (2 * b) * (√(l i) / √s) *
        (b * (48 * b) * qf (48 * b * √s) (l i))) +
        12 * (gw b (48 * b * √s) (l i) * (√(l i / s) * l i * l i))) := by
        rw [Finset.sum_add_distrib]; linarith
    _ ≤ ∑ i, -(√s)⁻¹ * (l i ^ (b + 3) * √(l i) * qf (48 * b * √s) (l i) ^ (2 * b)) :=
        Finset.sum_le_sum fun i _ => dissipation hb hs (hl0 i) (hl1 i)
    _ = _ := by rw [Finset.mul_sum]

end

/-! ### The subsolution property

We combine the expansions of the pairing, of the mean of the squared gradient and of the
potential.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {R : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}

private lemma J2.lower {F : ℝ → ℝ} {a b ε : ℝ} (h : J2 F a b) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝 0, F 0 + a * h + (b - ε) * h ^ 2 / 2 ≤ F h := by
  filter_upwards [h (ε / 2) (half_pos hε)] with x hx
  linarith [(abs_le.mp hx).1]

private lemma J2.upper {F : ℝ → ℝ} {a b ε : ℝ} (h : J2 F a b) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝 0, F h ≤ F 0 + a * h + (b + ε) * h ^ 2 / 2 := by
  filter_upwards [h (ε / 2) (half_pos hε)] with x hx
  linarith [(abs_le.mp hx).2]

private lemma J2.sum {ι : Type*} (S : Finset ι) {F : ι → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i, J2 (F i) (a i) (b i)) :
    J2 (fun x => ∑ i ∈ S, F i x) (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε hε
    refine Eventually.of_forall fun x => ?_
    simpa using mul_nonneg hε.le (sq_nonneg x)
  | insert i S hi ih =>
    intro ε hε
    filter_upwards [h i (ε / 2) (half_pos hε), ih (ε / 2) (half_pos hε)] with x h1 h2
    simp only [Finset.sum_insert hi]
    have e : F i x + ∑ j ∈ S, F j x - (F i 0 + ∑ j ∈ S, F j 0) - (a i + ∑ j ∈ S, a j) * x -
        (b i + ∑ j ∈ S, b j) * x ^ 2 / 2 = (F i x - F i 0 - a i * x - b i * x ^ 2 / 2) +
        (∑ j ∈ S, F j x - ∑ j ∈ S, F j 0 - (∑ j ∈ S, a j) * x - (∑ j ∈ S, b j) * x ^ 2 / 2) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith

private lemma deriv_lower {F : ℝ → ℝ} {F' s ε : ℝ} (h : HasDerivAt F F' s) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F s + (F' - ε) * t ≤ F (s + t) := by
  have h1 := h.tendsto_slope_zero_right
  filter_upwards [h1.eventually_const_lt (show F' - ε < F' by linarith), self_mem_nhdsWithin]
    with t ht ht0
  have ht0 : 0 < t := ht0
  rw [smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ ht0] at ht
  linarith

/-- the weight in time -/
private noncomputable def wt (s : ℝ) : ℝ := 3 - 2 * √s

private lemma wt_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt wt (-(√s)⁻¹) s := by
  have := ((Real.hasDerivAt_sqrt hs.ne').const_mul 2).const_sub 3
  refine this.congr_deriv ?_
  have := (Real.sqrt_pos.mpr hs).ne'
  field_simp

private lemma wt_ge {s : ℝ} (hs : s ≤ 1) : 1 ≤ wt s := by
  have := Real.sqrt_le_one.mpr hs; unfold wt; linarith

private lemma wt_le (s : ℝ) : wt s ≤ 3 := by have := Real.sqrt_nonneg s; unfold wt; linarith

private lemma wt_cont : Continuous wt := by unfold wt; fun_prop

variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)

/-- squared gradient -/
private noncomputable def gsq (φ : Fin n → E → ℝ) (x : E) : ℝ := ∑ i, ∑ j, pd j (φ i) x ^ 2

private lemma gsq_cont {φ : Fin n → E → ℝ} (hφ : ∀ i, TF (φ i)) : Continuous (gsq φ) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hφ i).pd j).1.continuous.pow 2

/-- the pairing -/
private noncomputable def pr (μ : Measure E) (φ : Fin n → E → ℝ) (c : E) (s : ℝ) : ℝ :=
  ∑ i, cf μ (fun x => ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i, x⟫) (φ i) c s

/-- the function to which the comparison principle is applied -/
private noncomputable def cmp (b : ℕ) (θ : ℝ) (φ : Fin n → E → ℝ) (c : E) (s : ℝ) : ℝ :=
  pr μ φ c s - (θ / 2 * (wt s * mn μ (gsq φ) c s) +
    (1 + 48 * (b : ℝ)) ^ (2 * b) / (2 * θ) * pot ha b (48 * b) c s + n / (2 * θ) * wt s)

include ha

/-- the sub-jet inequality -/
private lemma cmp_jet (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x))
    {φ : Fin n → E → ℝ} (hφ : ∀ i, TF (φ i)) {b : ℕ} (hb : 500 ≤ b) {θ : ℝ} (hθ : 0 < θ) (c : E)
    {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {d : E}
    (hdd : ∀ w : E, ⟪d, w⟫ = mn μ (fun x => ⟪w, x⟫) c s) :
    SubJet (cmp ha b θ φ) c s d := by
  have hφc (i) := (hφ i).1.continuous
  set e := EuclideanSpace.basisFun (Fin n) ℝ with he
  have hec (i) : Continuous fun x : E => ⟪e i, x⟫ := by fun_prop
  have hK : (0 : ℝ) ≤ 48 * b := by positivity
  have hgc := gsq_cont hφ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (1 + 48 * (b : ℝ)) ^ (2 * b) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨A₂, hA₂⟩ : ∃ A : ℝ, A = M / (2 * θ) := ⟨_, rfl⟩
  have hA₂0 : 0 < A₂ := by rw [hA₂]; positivity
  have hw1 := wt_ge hs1
  obtain ⟨A₁, hA₁⟩ : ∃ A : ℝ, A = θ / 2 * wt s := ⟨_, rfl⟩
  have hA₁0 : 0 < A₁ := by rw [hA₁]; positivity
  -- first and second order data
  let y := yy ha c s
  let Pq (l : Fin n) : ℝ := ∑ i, mn μ (fun x => y l x * (ce μ c s (fun x => ⟪e i, x⟫) x *
    ce μ c s (φ i) x)) c s
  let Hq (l : Fin n) : ℝ := ∑ i, (mn μ (fun x => y l x ^ 2 * (ce μ c s (fun x => ⟪e i, x⟫) x *
      ce μ c s (φ i) x)) c s - mn μ (fun x => ce μ c s (fun x => ⟪e i, x⟫) x *
      ce μ c s (φ i) x) c s * mn μ (fun x => y l x ^ 2) c s -
      2 * (mn μ (fun x => y l x * ce μ c s (fun x => ⟪e i, x⟫) x) c s *
        mn μ (fun x => y l x * ce μ c s (φ i) x) c s))
  let rq : ℝ := ∑ i, -(mn μ (fun x => ‖x‖ ^ 2 * (ce μ c s (fun x => ⟪e i, x⟫) x *
      ce μ c s (φ i) x)) c s - mn μ (fun x => ce μ c s (fun x => ⟪e i, x⟫) x *
      ce μ c s (φ i) x) c s * mn μ (fun x => ‖x‖ ^ 2) c s) / 2
  let Pn (l : Fin n) : ℝ := mn μ (fun x => y l x * gsq φ x) c s
  let Hn (l : Fin n) : ℝ := mn μ (fun x => y l x ^ 2 * gsq φ x) c s -
    mn μ (gsq φ) c s * mn μ (fun x => y l x ^ 2) c s
  let rn : ℝ := -(mn μ (fun x => ‖x‖ ^ 2 * gsq φ x) c s -
    mn μ (gsq φ) c s * mn μ (fun x => ‖x‖ ^ 2) c s) / 2
  let T (l i k : Fin n) : ℝ := mn μ (fun x => y l x * (y i x * y k x)) c s
  let H (l i k : Fin n) : ℝ := mn μ (fun x => y l x ^ 2 * (y i x * y k x)) c s -
    mn μ (fun x => y i x * y k x) c s * mn μ (fun x => y l x ^ 2) c s -
    2 * (mn μ (fun x => y l x * y i x) c s * mn μ (fun x => y l x * y k x) c s)
  let Tt (i k : Fin n) : ℝ := -(mn μ (fun x => ‖x‖ ^ 2 * (y i x * y k x)) c s -
    mn μ (fun x => y i x * y k x) c s * mn μ (fun x => ‖x‖ ^ 2) c s) / 2
  let G (i : Fin n) : ℝ := -(lam ha c s i ^ (b + 3) * qf (48 * b * √s) (lam ha c s i) ^ (2 * b) *
        (√(lam ha c s i) / √s) * (b * (48 * b) * qf (48 * b * √s) (lam ha c s i)))
  let gdl (i : Fin n) : ℝ := gd b (48 * b * √s) (lam ha c s i)
  let gwl (i : Fin n) : ℝ := gw b (48 * b * √s) (lam ha c s i)
  have jq (l) : J2 (fun h => pr μ φ (c + h • eb ha c s l) s) (Pq l) (Hq l) :=
    J2.sum _ fun i => cf_line ha (hec i) (hφc i) c s l
  have jn (l) : J2 (fun h => mn μ (gsq φ) (c + h • eb ha c s l) s) (Pn l) (Hn l) :=
    mn_J2 ha hgc c (eb ha c s l) s (y := y l) (fun x => rfl) (ce_mean ha (by fun_prop) c s)
  have jT (l i k) : J2 (fun h => cv μ (c + h • eb ha c s l) s (eb ha c s i) (eb ha c s k))
      (T l i k) (H l i k) :=
    cf_line ha (f := fun x => ⟪eb ha c s i, x⟫) (g := fun x => ⟪eb ha c s k, x⟫)
      (by fun_prop) (by fun_prop) c s l
  have dq : HasDerivAt (fun r => pr μ φ c r) rq s :=
    HasDerivAt.fun_sum fun i _ => cf_time ha (hec i) (hφc i) c s
  have dn : HasDerivAt (fun r => mn μ (gsq φ) c r) rn s := mn_time ha hgc c s
  have dT (i k) : HasDerivAt (fun r => cv μ c r (eb ha c s i) (eb ha c s k)) (Tt i k) s :=
    cf_time ha (f := fun x => ⟪eb ha c s i, x⟫) (g := fun x => ⟪eb ha c s k, x⟫)
      (by fun_prop) (by fun_prop) c s
  have hGd (i) : HasDerivAt (fun r => gf b (48 * b * √r) (lam ha c s i)) (G i) s :=
    gf_time hK hs _
  have hy (i) : Continuous (y i) := yy_cont ha c s i
  -- the generator identities
  have oq : rq + (∑ l, Hq l) / 2 + ∑ l, ⟪d, eb ha c s l⟫ * Pq l =
      -∑ i, ∑ l, mn μ (fun x => y l x * ce μ c s (fun x => ⟪e i, x⟫) x) c s *
        mn μ (fun x => y l x * ce μ c s (φ i) x) c s := by
    have e1 : ∑ l, Hq l = ∑ i, ∑ l, _ := Finset.sum_comm
    have e2 : ∑ l, ⟪d, eb ha c s l⟫ * Pq l = ∑ i, ∑ l, ⟪d, eb ha c s l⟫ *
        mn μ (fun x => y l x * (ce μ c s (fun x => ⟪e i, x⟫) x * ce μ c s (φ i) x)) c s := by
      simp only [Pq, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e1, e2, Finset.sum_div]
    simp only [rq]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hdd]
    exact cf_op ha (hec i) (hφc i) c s
  have on : rn + (∑ l, Hn l) / 2 + ∑ l, ⟪d, eb ha c s l⟫ * Pn l = 0 := by
    have := mn_sq_expand ha hgc c s (eb ha c s) (y := y)
      (a := fun i => mn μ (fun x => ⟪eb ha c s i, x⟫) c s) (fun i x => rfl)
      (fun i => ce_mean ha (by fun_prop) c s)
    simp only [rn, Hn, Pn, hdd]
    exact this
  have oT (i) : Tt i i + (∑ l, H l i i) / 2 + ∑ l, ⟪d, eb ha c s l⟫ * T l i i =
      -lam ha c s i ^ 2 := by
    have := cf_op ha (f := fun x => ⟪eb ha c s i, x⟫) (g := fun x => ⟪eb ha c s i, x⟫)
      (by fun_prop) (by fun_prop) c s
    simp only [Tt, H, T, hdd]
    refine this.trans ?_
    have h2 (l) : mn μ (fun x => yy ha c s l x * ce μ c s (fun x => ⟪eb ha c s i, x⟫) x) c s =
        if l = i then lam ha c s l else 0 := yy_mul ha c s l i
    simp_rw [h2]
    simp [sq]
  refine ⟨eb ha c s, fun l => Pq l - A₁ * Pn l - A₂ * ∑ i, gdl i * T l i i,
    fun l => Hq l - A₁ * Hn l - A₂ * (∑ i, gdl i * H l i i + 2 * ∑ i, ∑ k, gwl i * T l i k ^ 2),
    rq - θ / 2 * (-(√s)⁻¹ * mn μ (gsq φ) c s + wt s * rn) - n / (2 * θ) * -(√s)⁻¹ -
      A₂ * (∑ i, G i + ∑ i, gdl i * Tt i i), fun l ε hε => ?_, fun ε hε => ?_, ?_⟩
  · -- space
    obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε / (1 + A₁ + A₂) := ⟨_, rfl⟩
    have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
    have hεe : (1 + A₁ + A₂) * ε₁ = ε := by rw [hε₁]; field_simp
    have h1 := (jq l).lower hε₁0
    have h2 := (jn l).upper hε₁0
    have h3 := pot_space ha (b := b) hK c (eb ha c s l) (L := 1 / s)
      (fun c' i => lam_le ha hp hd c' hs i) (jT l) hε₁0
    filter_upwards [h1, h2, h3] with h h1 h2 h3
    simp only [zero_smul, add_zero] at h1 h2
    have h2' := mul_le_mul_of_nonneg_left h2 hA₁0.le
    have h3' := mul_le_mul_of_nonneg_left h3 hA₂0.le
    unfold cmp
    rw [← hM, ← hA₂, ← mul_assoc (θ / 2), ← mul_assoc (θ / 2), ← hA₁]
    simp only [gdl, gwl]
    nlinarith
  · -- time
    obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε / (1 + A₂) := ⟨_, rfl⟩
    have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
    have hεe : (1 + A₂) * ε₁ = ε := by rw [hε₁]; field_simp
    have hS := (dq.sub (((wt_deriv hs).mul dn).const_mul (θ / 2))).sub
      ((wt_deriv hs).const_mul (n / (2 * θ)))
    have h1 := deriv_lower hS hε₁0
    have h3 := pot_time ha (b := b) hK hs (L := 1 / s) (by positivity) c (fun s' hs' i =>
      (lam_le ha hp hd c (hs.trans_le hs') i).trans (one_div_le_one_div_of_le hs hs'))
      dT hGd hε₁0
    filter_upwards [h1, h3, self_mem_nhdsWithin] with t h1 h3 ht
    simp only [Pi.sub_apply, Pi.mul_apply] at h1
    have h3' := mul_le_mul_of_nonneg_left h3 hA₂0.le
    unfold cmp
    rw [← hM, ← hA₂]
    simp only [gdl]
    have h4 : ε * t = ε₁ * t + A₂ * (ε₁ * t) := by rw [← hεe]; ring
    linarith
  · -- the inequality
    have hpair := pair_le ha hp hd hφ c hs e
    have hdiss := diss_le ha hp hd hb c hs
    set N := mn μ (gsq φ) c s with hN
    have hN0 : 0 ≤ N := integral_nonneg fun x => by unfold gsq; positivity
    set L3 := ∑ k, lam ha c s k ^ 3 with hL3
    have hL30 : 0 ≤ L3 := Finset.sum_nonneg fun k _ => pow_nonneg (lam_nonneg ha c s k) 3
    set B := ∑ i, ∑ l, mn μ (fun x => y l x * ce μ c s (fun x => ⟪e i, x⟫) x) c s *
        mn μ (fun x => y l x * ce μ c s (φ i) x) c s with hB
    set X := ∑ i, lam ha c s i ^ (b + 3) * √(lam ha c s i) *
        qf (48 * b * √s) (lam ha c s i) ^ (2 * b) with hX
    have hσ := inv_pos.mpr (Real.sqrt_pos.mpr hs)
    set σ := (√s)⁻¹ with hσe
    have hσ2 : s⁻¹ = σ ^ 2 := by rw [hσe, inv_pow, Real.sq_sqrt hs.le]
    have hcube : L3 ≤ n + M * X := by
      rw [hL3, hX, Finset.mul_sum]
      calc _ ≤ ∑ i, (1 + M * (lam ha c s i ^ (b + 3) * √(lam ha c s i) *
          qf (48 * b * √s) (lam ha c s i) ^ (2 * b))) := Finset.sum_le_sum fun i _ => by
            rw [hM]
            refine cube_le hs (lam_nonneg ha c s i) ?_
            have := lam_le ha hp hd c hs i
            rw [le_div_iff₀ hs] at this
            linarith
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    have hB1 : B ≤ σ * (θ / 2 * N + L3 / (2 * θ)) := by
      have h1 : B ^ 2 ≤ (σ * (θ / 2 * N + L3 / (2 * θ))) ^ 2 := by
        refine hpair.trans ?_
        rw [hσ2, mul_pow]
        have h2 : L3 * N ≤ (θ / 2 * N + L3 / (2 * θ)) ^ 2 := by
          have h3 : (θ / 2 * N + L3 / (2 * θ)) ^ 2 - L3 * N = (θ / 2 * N - L3 / (2 * θ)) ^ 2 := by
            field_simp; ring
          linarith [sq_nonneg (θ / 2 * N - L3 / (2 * θ))]
        calc L3 * (σ ^ 2 * N) = σ ^ 2 * (L3 * N) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
    -- collect the generator
    have hgd0 : 0 ≤ ∑ i, gdl i * lam ha c s i ^ 2 := Finset.sum_nonneg fun i _ =>
      mul_nonneg (gd_nonneg (by positivity) (lam_nonneg ha c s i)) (sq_nonneg _)
    have hcol : ∑ i, gdl i * Tt i i + (∑ l, ∑ i, gdl i * H l i i) / 2 +
        ∑ l, ⟪d, eb ha c s l⟫ * ∑ i, gdl i * T l i i = -∑ i, gdl i * lam ha c s i ^ 2 := by
      have e1 : ∑ l, ∑ i, gdl i * H l i i = ∑ i, gdl i * ∑ l, H l i i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      have e2 : ∑ l, ⟪d, eb ha c s l⟫ * ∑ i, gdl i * T l i i =
          ∑ i, gdl i * ∑ l, ⟪d, eb ha c s l⟫ * T l i i := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [e1, e2, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_neg, ← oT i]; ring
    have s1 : ∑ l, (Hq l - A₁ * Hn l - A₂ * (∑ i, gdl i * H l i i +
        2 * ∑ i, ∑ k, gwl i * T l i k ^ 2)) = ∑ l, Hq l - A₁ * ∑ l, Hn l -
        A₂ * (∑ l, ∑ i, gdl i * H l i i + 2 * ∑ l, ∑ i, ∑ k, gwl i * T l i k ^ 2) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    have s2 : ∑ l, ⟪d, eb ha c s l⟫ * (Pq l - A₁ * Pn l - A₂ * ∑ i, gdl i * T l i i) =
        ∑ l, ⟪d, eb ha c s l⟫ * Pq l - A₁ * ∑ l, ⟪d, eb ha c s l⟫ * Pn l -
        A₂ * ∑ l, ⟪d, eb ha c s l⟫ * ∑ i, gdl i * T l i i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [s1, s2]
    have hd' : ∑ i, G i + ∑ l, ∑ i, ∑ k, gwl i * T l i k ^ 2 ≤ -σ * X := hdiss
    have h5 := mul_le_mul_of_nonneg_left hd' hA₂0.le
    have h6 := mul_nonneg hA₂0.le hgd0
    have h7 : L3 / (2 * θ) ≤ n / (2 * θ) + A₂ * X := by
      rw [hA₂, div_mul_eq_mul_div, ← add_div]
      exact div_le_div_of_nonneg_right hcube (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h7 hσ.le
    have on' : A₁ * (rn + (∑ l, Hn l) / 2 + ∑ l, ⟪d, eb ha c s l⟫ * Pn l) = 0 := by
      rw [on, mul_zero]
    have hcol' := congrArg (fun z => A₂ * z) hcol
    have e9 : θ / 2 * (wt s * rn) = A₁ * rn := by rw [hA₁]; ring
    have e10 : θ / 2 * (-σ * N + wt s * rn) = -(σ * (θ / 2 * N)) + A₁ * rn := by
      rw [mul_add, e9]; ring
    rw [e10]
    linarith

end

/-! ### The pairing bound

The comparison principle on `[s₁, 1]` and the limit `s₁ → 0` bound the pairing of the coordinates
with test functions.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {R : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n) → ℝ}
variable [IsFiniteMeasure μ] [NeZero μ] (ha : ∀ᵐ x ∂μ, x ∈ Metric.closedBall 0 R)
include ha

omit [IsFiniteMeasure μ] in
private lemma R_nonneg : 0 ≤ R := by
  obtain ⟨x, hx⟩ := ha.exists
  exact (norm_nonneg x).trans (by simpa [Metric.mem_closedBall] using hx)

/-- the mean vector -/
private lemma exists_mean (c : E) (s : ℝ) :
    ∃ d : E, ‖d‖ ≤ R ∧ ∀ w : E, ⟪d, w⟫ = mn μ (fun x => ⟪w, x⟫) c s := by
  let d : E := WithLp.toLp 2 fun i => mn μ (fun x : E => x i) c s
  have h (w : E) : ⟪d, w⟫ = mn μ (fun x => ⟪w, x⟫) c s := by
    have e : (fun x : E => ⟪w, x⟫) = fun x => ∑ i, w i * x i := by
      ext x; simp [PiLp.inner_apply, mul_comm]
    rw [e, mn_sum ha Finset.univ (f := fun i x => w i * x i) fun i => by fun_prop]
    simp_rw [mn_const_mul]
    simp [d, PiLp.inner_apply]
  refine ⟨d, ?_, h⟩
  have h1 := mn_abs_le ha (f := fun x => ⟪d, x⟫) (B := ‖d‖ * R) (fun x hx => by
    refine (abs_real_inner_le_norm d x).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa [Metric.mem_closedBall] using hx) c s
  rw [← h d, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  rcases (norm_nonneg d).eq_or_lt with h2 | h2
  · rw [← h2]; exact R_nonneg ha
  · nlinarith

/-- one-sided local upper bound for the covariance form near `(c₀, s₀)`, uniform over unit
vectors -/
private lemma cv_unif (c₀ : E) (s₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q : E × ℝ in 𝓝 (c₀, s₀),
    ∀ v : E, ‖v‖ = 1 → cv μ q.1 q.2 v v ≤ cv μ c₀ s₀ v v + ε := by
  filter_upwards [(cvd_tend ha c₀ s₀).eventually_lt_const hε] with q hq v hv
  linarith [(abs_le.mp (cvd_le ha c₀ s₀ q hv hv)).1]

private lemma pr_cont {φ : Fin n → E → ℝ} (hφ : ∀ i, TF (φ i)) :
    Continuous fun q : E × ℝ => pr μ φ q.1 q.2 := by
  unfold pr cf
  refine continuous_finsetSum _ fun i _ => ?_
  have := (hφ i).1.continuous
  exact (mn_cont ha (by fun_prop)).sub ((mn_cont ha (by fun_prop)).mul (mn_cont ha this))

private lemma pr_cont_time {φ : Fin n → E → ℝ} (hφ : ∀ i, TF (φ i)) (c : E) :
    Continuous fun s : ℝ => pr μ φ c s :=
  Continuous.comp (g := fun q : E × ℝ => pr μ φ q.1 q.2) (f := fun s : ℝ => (c, s))
    (pr_cont ha hφ) (by fun_prop)

private lemma mn_cont_time {f : E → ℝ} (hf : Continuous f) (c : E) : Continuous fun s :
    ℝ => mn μ f c s :=
  Continuous.comp (g := fun q : E × ℝ => mn μ f q.1 q.2) (f := fun s : ℝ => (c, s))
    (mn_cont ha hf) (by fun_prop)

private lemma pr_bdd {φ : Fin n → E → ℝ} (hφ : ∀ i, TF (φ i)) : ∃ A, ∀ c s, pr μ φ c s ≤ A := by
  have hR := R_nonneg ha
  choose B hB using fun i => tf_bdd (hφ i)
  refine ⟨∑ i, (R * B i + R * B i), fun c s => Finset.sum_le_sum fun i _ => ?_⟩
  have hφc := (hφ i).1.continuous
  have hx (x : E) (hx : x ∈ Metric.closedBall (0 : E) R) :
      |⟪(EuclideanSpace.basisFun (Fin n) ℝ) i, x⟫| ≤ R := by
    have := abs_real_inner_le_norm ((EuclideanSpace.basisFun (Fin n) ℝ) i) x
    rw [(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one, one_mul] at this
    exact this.trans (by simpa [Metric.mem_closedBall] using hx)
  have h1 := mn_abs_le ha (f := fun x => ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i, x⟫ * φ i x)
    (B := R * B i) (fun x hx' => by
      rw [abs_mul]; exact mul_le_mul (hx x hx') (hB i x) (abs_nonneg _) hR) c s
  have h2 := mn_abs_le ha (f := fun x => ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i, x⟫)
    hx c s
  have h3 := mn_abs_le ha (f := φ i) (fun x _ => hB i x) c s
  unfold cf
  have h4 : |mn μ (fun x => ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i, x⟫) c s * mn μ (φ i) c s| ≤
      R * B i := by
    rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) hR
  linarith [(abs_le.mp h1).2, (abs_le.mp h4).1]

/-- the bound at the final time -/
private lemma pr_end (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x))
    {φ : Fin n → E → ℝ} (hφ : ∀ i, TF (φ i)) (c : E) :
    pr μ φ c 1 ^ 2 ≤ n * mn μ (gsq φ) c 1 := by
  have hpr := tprob ha c 1
  set P := μ.tilted (shellTilt c 1) with hP
  set e := EuclideanSpace.basisFun (Fin n) ℝ with he
  have hφc (i) := (hφ i).1.continuous
  have hti {F : E → ℝ} (hF : Continuous F) : Integrable F P := tint ha hF c 1
  have c1 (i) : Continuous (ce μ c 1 fun x => ⟪e i, x⟫) := ce_cont (by fun_prop) c 1
  have c2 (i) : Continuous (ce μ c 1 (φ i)) := ce_cont (hφc i) c 1
  have h1 : pr μ φ c 1 = ∑ i, ∫ x, ce μ c 1 (fun x => ⟪e i, x⟫) x * ce μ c 1 (φ i) x ∂P := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := cf_ce ha (f := fun x => ⟪e i, x⟫) (g := φ i) (by fun_prop) (hφc i) c c 1 1
    rw [← h]
    unfold cf
    rw [ce_mean ha (by fun_prop) c 1, zero_mul, sub_zero]
    rfl
  rw [h1]
  refine (csw (fun i => hti ((c1 i).pow 2)) (fun i => hti ((c2 i).pow 2))
    (fun i => hti ((c1 i).mul (c2 i)))).trans ?_
  refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
    (Nat.cast_nonneg n)
  · calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h2 := cv_le ha hp hd c one_pos (e i)
          rw [cv_self ha, e.norm_eq_one] at h2
          rw [one_pow, div_one] at h2
          exact h2
      _ = n := by simp
  · unfold gsq
    rw [mn_sum ha _ (f := fun i x => ∑ j, pd j (φ i) x ^ 2) fun i =>
      continuous_finsetSum _ fun j _ => ((hφ i).pd j).1.continuous.pow 2]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mn_sum ha _ (f := fun j x => pd j (φ i) x ^ 2) fun j =>
      ((hφ i).pd j).1.continuous.pow 2]
    have := poin_TF one_pos (hp.midpointBound_tilted hd c 1) (hφ i)
    rw [inv_one, one_mul] at this
    exact this

private lemma cmp_usc (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x)) {φ : Fin n → E → ℝ}
    (hφ : ∀ i, TF (φ i)) (b : ℕ) {θ : ℝ} (hθ : 0 < θ) {s₁ : ℝ} (hs₁ : 0 < s₁) :
    UpperSemicontinuousOn (fun q : E × ℝ => cmp ha b θ φ q.1 q.2) (univ ×ˢ Icc s₁ 1) := by
  rintro ⟨c₀, s₀⟩ ⟨-, hs₀⟩ y hy
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
  have hs₀' : 0 < s₀ := hs₁.trans_le hs₀.1
  obtain ⟨A₂, hA₂⟩ : ∃ A : ℝ, A = (1 + 48 * (b : ℝ)) ^ (2 * b) / (2 * θ) := ⟨_, rfl⟩
  have hA₂0 : 0 < A₂ := by rw [hA₂]; positivity
  have hc : Continuous fun q : E × ℝ => pr μ φ q.1 q.2 - (θ / 2 * (wt q.2 * mn μ (gsq φ) q.1 q.2) +
      n / (2 * θ) * wt q.2) := by
    have h1 := pr_cont ha hφ
    have h2 := mn_cont ha (gsq_cont hφ)
    have h3 := wt_cont
    fun_prop
  have hdec (q : E × ℝ) : cmp ha b θ φ q.1 q.2 = (pr μ φ q.1 q.2 -
      (θ / 2 * (wt q.2 * mn μ (gsq φ) q.1 q.2) + n / (2 * θ) * wt q.2)) -
      A₂ * pot ha b (48 * b) q.1 q.2 := by unfold cmp; rw [← hA₂]; ring
  dsimp only at hy ⊢
  obtain ⟨ε, hε⟩ : ∃ ε, ε = y - cmp ha b θ φ c₀ s₀ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by linarith
  have hL : ∀ᶠ q : E × ℝ in 𝓝 (c₀, s₀), ∀ i, lam ha q.1 q.2 i ≤ 1 / (s₀ / 2) := by
    have h1 : ∀ᶠ q : E × ℝ in 𝓝 (c₀, s₀), s₀ / 2 < q.2 :=
      continuous_snd.continuousAt.eventually_const_lt (by simp only; linarith)
    filter_upwards [h1] with q hq i
    exact (lam_le ha hp hd q.1 ((half_pos hs₀').trans hq) i).trans
      (one_div_le_one_div_of_le (half_pos hs₀') hq.le)
  have h2 := pot_lsc ha (b := b) (K := 48 * b) (by positivity) (by positivity) c₀ hL
    (ε := ε / (2 * A₂)) (by positivity)
  have h3 := hc.continuousAt (x := (c₀, s₀)) |>.eventually_lt_const
    (show _ < (pr μ φ c₀ s₀ - (θ / 2 * (wt s₀ * mn μ (gsq φ) c₀ s₀) +
      n / (2 * θ) * wt s₀)) + ε / 2 by linarith)
  filter_upwards [h2, h3] with q h2 h3
  have h4 := mul_lt_mul_of_pos_left h2 hA₂0
  have h5 : A₂ * (ε / (2 * A₂)) = ε / 2 := by field_simp
  have h6 := hdec (c₀, s₀)
  dsimp only at h6
  rw [hdec q]
  rw [mul_add, h5] at h4
  linarith

private lemma cmp_nonpos (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x)) {φ : Fin n → E → ℝ}
    (hφ : ∀ i, TF (φ i)) {b : ℕ} (hb : 500 ≤ b) {θ : ℝ} (hθ : 0 < θ) {s₁ : ℝ} (h1 : 0 < s₁)
    (h2 : s₁ ≤ 1) : cmp ha b θ φ 0 s₁ ≤ 0 := by
  obtain ⟨A, hA⟩ := pr_bdd ha hφ
  have hN0 (c s) : 0 ≤ mn μ (gsq φ) c s := integral_nonneg fun x => by unfold gsq; positivity
  have hcmp (c : E) (s : ℝ) (hs : s ≤ 1) : cmp ha b θ φ c s ≤ pr μ φ c s := by
    have h1 := wt_ge hs
    have h2 := pot_nonneg ha (b := b) (K := 48 * b) (by positivity) c s
    have h3 := hN0 c s
    unfold cmp
    have : 0 ≤ θ / 2 * (wt s * mn μ (gsq φ) c s) +
      (1 + 48 * (b : ℝ)) ^ (2 * b) / (2 * θ) * pot ha b (48 * b) c s + n / (2 * θ) * wt s := by
      positivity
    linarith
  refine compare h2 (R_nonneg ha) (cmp_usc ha hp hd hφ b hθ h1) (A := A)
    (fun c s hs => (hcmp c s hs.2).trans (hA c s)) (fun c => ?_) (fun c s hs _ => ?_) 0
  · have h3 := pr_end ha hp hd hφ c
    have h4 := pot_nonneg ha (b := b) (K := 48 * b) (by positivity) c 1
    have h5 := hN0 c 1
    have hw : wt 1 = 1 := by unfold wt; norm_num
    have h6 : pr μ φ c 1 ≤ θ / 2 * mn μ (gsq φ) c 1 + n / (2 * θ) := by
      refine (abs_le_of_sq_le_sq' (h3.trans ?_) (by positivity)).2
      have h7 : (θ / 2 * mn μ (gsq φ) c 1 + n / (2 * θ)) ^ 2 - n * mn μ (gsq φ) c 1 =
          (θ / 2 * mn μ (gsq φ) c 1 - n / (2 * θ)) ^ 2 := by field_simp; ring
      linarith [sq_nonneg (θ / 2 * mn μ (gsq φ) c 1 - n / (2 * θ))]
    have h7 : 0 ≤ (1 + 48 * (b : ℝ)) ^ (2 * b) / (2 * θ) * pot ha b (48 * b) c 1 := by positivity
    unfold cmp
    rw [hw, one_mul, mul_one]
    linarith
  · obtain ⟨d, hd1, hd2⟩ := exists_mean ha c s
    exact ⟨d, hd1, cmp_jet ha hp hd hφ hb hθ c (h1.trans_le hs.1) hs.2.le hd2⟩

/-- **The pairing bound.** -/
private theorem pairing (hp : IsLogConcaveDensity p)
    (hd : μ = volume.withDensity fun x => ENNReal.ofReal (p x))
    (h0 : ∀ v : E, ‖v‖ = 1 → cv μ 0 0 v v ≤ 2) {φ : Fin n → E → ℝ} (hφ : ∀ i, TF (φ i)) {b : ℕ}
    (hb : 500 ≤ b) {θ : ℝ} (hθ : 0 < θ) :
    pr μ φ 0 0 ≤ 3 * θ / 2 * mn μ (gsq φ) 0 0 +
      ((1 + 48 * (b : ℝ)) ^ (2 * b) * 3 ^ (b + 3) + 3) * n / (2 * θ) := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (1 + 48 * (b : ℝ)) ^ (2 * b) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 3 ^ (b + 3) := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hN0 (c s) : 0 ≤ mn μ (gsq φ) c s := integral_nonneg fun x => by unfold gsq; positivity
  have key (s₁ : ℝ) (h1 : 0 < s₁) (h2 : s₁ ≤ 1) : pr μ φ 0 s₁ ≤
      θ / 2 * (wt s₁ * mn μ (gsq φ) 0 s₁) + M / (2 * θ) * pot ha b (48 * b) 0 s₁ +
        n / (2 * θ) * wt s₁ := by
    have := cmp_nonpos ha hp hd hφ hb hθ h1 h2
    unfold cmp at this
    rw [hM]
    linarith
  rw [← hM, ← hT]
  -- let the initial time tend to zero
  have hsl : Tendsto (fun s : ℝ => ((0 : E), s)) (𝓝[>] 0) (𝓝 ((0 : E), (0 : ℝ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have c1 := pr_cont_time ha hφ 0
  have c2 := mn_cont_time ha (gsq_cont hφ) 0
  have l1 := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (c1.tendsto 0)
  have l2 := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (c2.tendsto 0)
  have hlam := hsl.eventually (cv_unif ha 0 0 one_pos)
  refine le_of_tendsto_of_tendsto l1 ((l2.const_mul (3 * θ / 2)).add_const _) ?_
  filter_upwards [hlam, self_mem_nhdsWithin, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)]
    with s h1 hs0 hs1
  have hk := key s hs1.1 hs1.2
  have hs0 : 0 < s := hs0
  have hpot : pot ha b (48 * b) 0 s ≤ n * T := by
    unfold pot
    calc _ ≤ ∑ _i : Fin n, T := Finset.sum_le_sum fun i _ => by
          have h2 := h1 (eb ha 0 s i) ((eb ha 0 s).norm_eq_one i)
          have h3 := h0 (eb ha 0 s i) ((eb ha 0 s).norm_eq_one i)
          have h4 : lam ha 0 s i ≤ 3 := by rw [lam_eq]; linarith
          rw [hT]
          exact (gf_le_pow (by positivity) (lam_nonneg ha 0 s i)).trans
            (pow_le_pow_left₀ (lam_nonneg ha 0 s i) h4 _)
      _ = _ := by simp
  have hw := wt_le s
  have h5 : θ / 2 * (wt s * mn μ (gsq φ) 0 s) ≤ θ / 2 * (3 * mn μ (gsq φ) 0 s) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (hN0 _ _)) (by positivity)
  have h6 : (n : ℝ) / (2 * θ) * wt s ≤ n / (2 * θ) * 3 :=
    mul_le_mul_of_nonneg_left hw (by positivity)
  have h7 : M / (2 * θ) * pot ha b (48 * b) 0 s ≤ M / (2 * θ) * (n * T) :=
    mul_le_mul_of_nonneg_left hpot (by positivity)
  have e : (M * T + 3) * n / (2 * θ) = M / (2 * θ) * (n * T) + n / (2 * θ) * 3 := by ring
  rw [e]
  linarith

end

/-! ### From the pairing bound to the squared radius

We extend the pairing bound to smooth laws with full support by truncation, and combine it with
the approximate solution of the Poisson equation for the centred squared radius.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {ρ p : EuclideanSpace ℝ (Fin n) → ℝ} {s : ℝ}

/-- the universal constant in the pairing bound -/
private noncomputable def C₁ : ℝ := (1 + 48 * ((500 : ℕ) : ℝ)) ^ (2 * 500) * 3 ^ (500 + 3) + 3

private lemma C₁_pos : 0 < C₁ := by unfold C₁; positivity

private lemma lc_indicator (hp : IsLogConcaveDensity p) {S : Set E} (hS : MeasurableSet S)
    (hc : Convex ℝ S) : IsLogConcaveDensity (S.indicator p) := by
  have h0 (x : E) : 0 ≤ S.indicator p x := indicator_nonneg (fun _ _ => hp.2.1 _) _
  refine ⟨hp.1.indicator hS, h0, fun x y t ht ht' => ?_⟩
  simp only [Real.rpow_eq_pow]
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hy,
        indicator_of_mem (hc hx hy (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t))]
      exact hp.2.2 x y t ht ht'
    · rw [indicator_of_notMem hy, Real.zero_rpow ht.ne', mul_zero]; exact h0 _
  · rw [indicator_of_notMem hx, Real.zero_rpow (sub_pos.mpr ht').ne', zero_mul]; exact h0 _

private lemma lc_of_mul_exp (hs : 0 ≤ s) (hρ : Continuous ρ) (hpos : ∀ x, 0 < ρ x)
    (h : IsLogConcaveDensity fun x => ρ x * exp (s * ‖x‖ ^ 2 / 2)) : IsLogConcaveDensity ρ := by
  refine ⟨hρ.measurable, fun x => (hpos x).le, fun x y t ht ht' => ?_⟩
  have h1 := h.2.2 x y t ht ht'
  simp only [Real.rpow_eq_pow] at h1 ⊢
  rw [Real.mul_rpow (hpos _).le (exp_pos _).le, Real.mul_rpow (hpos _).le (exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul, mul_mul_mul_comm, ← exp_add] at h1
  have h2 := conv_sq t x y
  have h3 : 0 ≤ t * (1 - t) * ‖x - y‖ ^ 2 :=
    mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht'.le)) (sq_nonneg _)
  have h4 : exp (s * ‖(1 - t) • x + t • y‖ ^ 2 / 2) ≤
      exp (s * ‖x‖ ^ 2 / 2 * (1 - t) + s * ‖y‖ ^ 2 / 2 * t) := by
    apply exp_le_exp.mpr
    have := mul_nonneg hs h3
    rw [← h2] at this
    linarith
  have h5 := h1.trans (mul_le_mul_of_nonneg_left h4 (hpos _).le)
  exact le_of_mul_le_mul_right h5 (exp_pos _)

/-- The pairing bound for a law with full support, by truncation to balls. -/
private lemma pairing_full (h : Nice ρ s) (hlc : IsLogConcaveDensity ρ)
    (h2 : Integrable (fun x => ‖x‖ ^ 2) (wm ρ))
    (hcov : ∀ v : E, ‖v‖ = 1 → ∫ x, (⟪v, x⟫ - ∫ y, ⟪v, y⟫ ∂wm ρ) ^ 2 ∂wm ρ ≤ 3 / 2)
    {φ : Fin n → E → ℝ} (hφ : ∀ i, TF (φ i)) {θ : ℝ} (hθ : 0 < θ) :
    ∑ i, (∫ x, ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i, x⟫ * φ i x ∂wm ρ -
      (∫ x, ⟪(EuclideanSpace.basisFun (Fin n) ℝ) i, x⟫ ∂wm ρ) * ∫ x, φ i x ∂wm ρ) ≤
      3 * θ / 2 * ∫ x, gsq φ x ∂wm ρ + C₁ * n / (2 * θ) := by
  have hprob := h.prob
  have hρc := h.smooth.continuous
  set ν := wm ρ with hν
  set e := EuclideanSpace.basisFun (Fin n) ℝ with he
  let B (j : ℕ) : Set E := Metric.closedBall 0 (j : ℝ)
  have hBm (j) : MeasurableSet (B j) := measurableSet_closedBall
  have hlim {f : E → ℝ} (hf : Integrable f ν) :
      Tendsto (fun j => ∫ x in B j, f x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
    have h := tendsto_setIntegral_of_monotone (s := B) hBm
      (fun _ _ h => Metric.closedBall_subset_closedBall (by exact_mod_cast h)) hf.integrableOn
    rwa [show ⋃ j, B j = univ from Metric.iUnion_closedBall_nat _, setIntegral_univ] at h
  let z (j : ℕ) : ℝ := ∫ _x in B j, (1 : ℝ) ∂ν
  have hz : Tendsto z atTop (𝓝 1) := by
    have := hlim (integrable_const (1 : ℝ))
    rwa [show ∫ _x : E, (1 : ℝ) ∂ν = 1 by simp] at this
  -- integrability
  have hTi {W : E → ℝ} (hW : TF W) : Integrable W ν := h.int_TF hW
  have hlin2 (v : E) : Integrable (fun x => ⟪v, x⟫ ^ 2) ν := by
    refine (h2.const_mul (‖v‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) 2
  have hlin1 (v : E) : Integrable (fun x => ⟪v, x⟫) ν := ((memLp_two_iff_integrable_sq
    (by fun_prop : Continuous _).aestronglyMeasurable).mpr (hlin2 v)).integrable (by norm_num)
  have hxφ (i) : Integrable (fun x => ⟪e i, x⟫ * φ i x) ν :=
    hTi ((hφ i).mul_left (contDiff_const.inner ℝ contDiff_id))
  have hg : Integrable (gsq φ) ν := by
    unfold gsq
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
      simpa only [sq] using hTi (((hφ i).pd j).mul_left ((hφ i).pd j).1)
  -- means under the truncated law
  have hmn (j : ℕ) (f : E → ℝ) : mn (ν.restrict (B j)) f 0 0 = (∫ x in B j, f x ∂ν) / z j := by
    rw [mn_eq]
    have hs0 : shellTilt (0 : E) 0 = fun _ => 0 := by ext; simp [shellTilt]
    simp only [rawM, hs0, exp_zero, one_mul, z]
  have hdens (j : ℕ) : ν.restrict (B j) =
      volume.withDensity fun x => ENNReal.ofReal ((B j).indicator ρ x) := by
    rw [hν, wm, restrict_withDensity (hBm j), ← withDensity_indicator (hBm j)]
    exact congrArg (Measure.withDensity (volume : Measure E))
      (indicator_comp_of_zero (s := B j) (f := ρ) ENNReal.ofReal_zero)
  have hkey : ∀ᶠ j in atTop, ∑ i, ((∫ x in B j, ⟪e i, x⟫ * φ i x ∂ν) / z j -
      (∫ x in B j, ⟪e i, x⟫ ∂ν) / z j * ((∫ x in B j, φ i x ∂ν) / z j)) ≤
      3 * θ / 2 * ((∫ x in B j, gsq φ x ∂ν) / z j) + C₁ * n / (2 * θ) := by
    filter_upwards [hz.eventually_const_lt (show (3 / 4 : ℝ) < 1 by norm_num)] with j hj
    have hj0 : 0 < z j := by linarith
    have hne : NeZero (ν.restrict (B j)) := ⟨fun h => by
      have : z j = 0 := by
        change ∫ _x, (1 : ℝ) ∂(ν.restrict (B j)) = 0
        rw [h]; simp
      linarith⟩
    have hball : ∀ᵐ x ∂ν.restrict (B j), x ∈ Metric.closedBall (0 : E) (j : ℝ) :=
      ae_restrict_mem (hBm j)
    have h3 := pairing hball (lc_indicator hlc (hBm j) (convex_closedBall _ _)) (hdens j)
      (fun v hv => ?_) hφ (b := 500) le_rfl hθ
    · unfold pr cf at h3
      simp only [hmn] at h3
      unfold C₁
      exact h3
    · -- the covariance of the truncated law
      rw [cv_self hball]
      have hpr := tprob hball 0 0
      set α := ∫ y, ⟪v, y⟫ ∂ν with hα
      set P := (ν.restrict (B j)).tilted (shellTilt 0 0) with hP
      set m := mn (ν.restrict (B j)) (fun x => ⟪v, x⟫) 0 0 with hm
      have hi {F : E → ℝ} (hF : Continuous F) : Integrable F P := tint hball hF 0 0
      have h4 : ∫ x, (⟪v, x⟫ - m) ^ 2 ∂P ≤ ∫ x, (⟪v, x⟫ - α) ^ 2 ∂P :=
        var_min (hi (by fun_prop)) (hi (by fun_prop)) α
      refine h4.trans ?_
      have h5 := hmn j fun x => (⟪v, x⟫ - α) ^ 2
      unfold mn at h5
      rw [h5, div_le_iff₀ hj0]
      have h6 : ∫ x in B j, (⟪v, x⟫ - α) ^ 2 ∂ν ≤ ∫ x, (⟪v, x⟫ - α) ^ 2 ∂ν := by
        refine setIntegral_le_integral ?_ (ae_of_all _ fun x => sq_nonneg _)
        have := ((hlin2 v).sub ((hlin1 v).const_mul (2 * α))).add (integrable_const (α ^ 2))
        refine this.congr (ae_of_all _ fun x => ?_)
        simp only [Pi.add_apply, Pi.sub_apply]; ring
      linarith [hcov v hv]
  have hdiv {f : E → ℝ} (hf : Integrable f ν) :
      Tendsto (fun j => (∫ x in B j, f x ∂ν) / z j) atTop (𝓝 (∫ x, f x ∂ν)) := by
    have := (hlim hf).div hz one_ne_zero
    rwa [div_one] at this
  exact le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => (hdiv (hxφ i)).sub
    ((hdiv (hlin1 (e i))).mul (hdiv (hTi (hφ i))))) (((hdiv hg).const_mul _).add_const _) hkey

/-- **Variance of the squared radius** for a smooth law. -/
private lemma var_nice (h : Nice ρ s) (hlc : IsLogConcaveDensity ρ)
    (h4 : ∀ F : E → ℝ, Continuous F → (∃ A, ∀ x, |F x| ≤ A * (1 + ‖x‖ ^ 4)) → Integrable F (wm ρ))
    (hcov : ∀ v : E, ‖v‖ = 1 → ∫ x, (⟪v, x⟫ - ∫ y, ⟪v, y⟫ ∂wm ρ) ^ 2 ∂wm ρ ≤ 3 / 2)
    {a : E} (haa : ∀ w : E, ⟪a, w⟫ = ∫ x, ⟪w, x⟫ ∂wm ρ) :
    ∫ x, (‖x - a‖ ^ 2 - ∫ y, ‖y - a‖ ^ 2 ∂wm ρ) ^ 2 ∂wm ρ ≤ 12 * C₁ * n := by
  have hprob := h.prob
  have hρc := h.smooth.continuous
  set ν := wm ρ with hν
  set e := EuclideanSpace.basisFun (Fin n) ℝ with he
  have x2 (x : E) : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 4 := abs_le_four _
  have hq (x : E) : ‖x - a‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
    have h1 := norm_sub_le x a
    nlinarith [norm_nonneg (x - a), sq_nonneg (‖x‖ - ‖a‖), norm_nonneg x, norm_nonneg a]
  have hN2 : Integrable (fun x => ‖x‖ ^ 2) ν := h4 _ (by fun_prop) ⟨1, fun x => by
    rw [abs_of_nonneg (sq_nonneg _), one_mul]; exact x2 x⟩
  have hd2 : Integrable (fun x => ‖x - a‖ ^ 2) ν := h4 _ (by fun_prop) ⟨2 + 2 * ‖a‖ ^ 2, fun x => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := hq x
    have h1 := x2 x
    nlinarith [mul_nonneg (sq_nonneg ‖a‖) (pow_nonneg (norm_nonneg x) 4)]⟩
  set c := ∫ y, ‖y - a‖ ^ 2 ∂ν with hc
  set f : E → ℝ := fun x => ‖x - a‖ ^ 2 - c with hf
  have hfs : ContDiff ℝ ∞ f := ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  have hf2 : Integrable (fun x => f x ^ 2) ν := by
    refine h4 _ (hfs.continuous.pow 2) ⟨16 + 16 * ‖a‖ ^ 4 + 2 * c ^ 2, fun x => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := hq x
    have h5 : (‖x - a‖ ^ 2) ^ 2 ≤ (2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h6 : f x ^ 2 ≤ 2 * (‖x - a‖ ^ 2) ^ 2 + 2 * c ^ 2 := by
      simp only [hf]; nlinarith [sq_nonneg (‖x - a‖ ^ 2 + c)]
    have h7 : (2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2) ^ 2 ≤ 8 * ‖x‖ ^ 4 + 8 * ‖a‖ ^ 4 := by
      nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖a‖ ^ 2)]
    have h8 : 0 ≤ ‖x‖ ^ 4 := by positivity
    have h9 : 0 ≤ ‖a‖ ^ 4 * ‖x‖ ^ 4 := by positivity
    have h10 : 0 ≤ c ^ 2 * ‖x‖ ^ 4 := by positivity
    have h11 : 0 ≤ ‖a‖ ^ 4 := by positivity
    nlinarith
  have hf0 : ∫ x, f x ∂ν = 0 := by
    rw [hf, integral_sub hd2 (integrable_const _)]; simp [hc]
  have hpd (i) (x : E) : pd i f x = 2 * (⟪e i, x⟫ - ⟪a, e i⟫) := by
    have h1 : HasFDerivAt f (2 • (innerSL ℝ (x - a)).comp (ContinuousLinearMap.id ℝ E)) x := by
      have := ((hasFDerivAt_id x).sub_const a).norm_sq.sub_const c
      exact this
    unfold pd
    rw [h1.fderiv]
    have h2 : (EuclideanSpace.single i (1 : ℝ) : E) = e i := by simp [e]
    simp only [h2, _root_.smul_apply, ContinuousLinearMap.comp_id, innerSL_apply_apply,
      nsmul_eq_mul, inner_sub_left, real_inner_comm (e i) x]
    push_cast; ring
  set V := ∫ x, f x ^ 2 ∂ν with hV
  have hV0 : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  have hTi {W : E → ℝ} (hW : TF W) : Integrable W ν := h.int_TF hW
  have hlin (v : E) : ContDiff ℝ ∞ fun x : E => ⟪v, x⟫ := contDiff_const.inner ℝ contDiff_id
  obtain ⟨K, hK⟩ : ∃ K, K = C₁ * n / (2 * (1 / 6)) := ⟨_, rfl⟩
  have key : ∀ ε > 0, V ≤ √V * ε + 2 * (3 * (1 / 6) / 2 * (√V + ε) ^ 2 + K) := by
    intro ε hε
    obtain ⟨U, hU, hB, hE, -⟩ := poisson h hfs hf2 hf0 hε
    have hD : ∑ i, ∑ j, ∫ x, pd j (pd i U) x ^ 2 ∂ν ≤ (√V + ε) ^ 2 := by
      have : 0 ≤ s * ∑ i, ∫ x, pd i U x ^ 2 ∂ν := mul_nonneg h.spos.le
        (Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg _)
      linarith
    have h5 := pairing_full h hlc hN2 hcov (φ := fun i => pd i U) (fun i => hU.pd i)
      (θ := 1 / 6) (by norm_num)
    have h6 : ∫ x, gsq (fun i => pd i U) x ∂ν = ∑ i, ∑ j, ∫ x, pd j (pd i U) x ^ 2 ∂ν := by
      unfold gsq
      have h7 (i j) : Integrable (fun x => pd j (pd i U) x ^ 2) ν := by
        simpa only [sq] using hTi (((hU.pd i).pd j).mul_left ((hU.pd i).pd j).1)
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h7 i j]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h7 i j
    rw [h6] at h5
    have h8 : ∑ i, ∫ x, pd i f x * pd i U x ∂ν = 2 * ∑ i, (∫ x, ⟪e i, x⟫ * pd i U x ∂ν -
        (∫ x, ⟪e i, x⟫ ∂ν) * ∫ x, pd i U x ∂ν) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : ∀ x, pd i f x * pd i U x = 2 * (⟪e i, x⟫ * pd i U x) -
          2 * ⟪a, e i⟫ * pd i U x := fun x => by rw [hpd]; ring
      simp_rw [e1]
      rw [integral_sub ((hTi ((hU.pd i).mul_left (hlin (e i)))).const_mul 2)
        ((hTi (hU.pd i)).const_mul _), integral_const_mul, integral_const_mul, haa]
      ring
    rw [h8] at hE
    rw [← hK] at h5
    have h9 : 3 * (1 / 6 : ℝ) / 2 * ∑ i, ∑ j, ∫ x, pd j (pd i U) x ^ 2 ∂ν ≤
        3 * (1 / 6) / 2 * (√V + ε) ^ 2 := mul_le_mul_of_nonneg_left hD (by norm_num)
    linarith
  have hlim : V ≤ √V * 0 + 2 * (3 * (1 / 6) / 2 * (√V + 0) ^ 2 + K) := by
    have hc : Continuous fun ε : ℝ => √V * ε + 2 * (3 * (1 / 6) / 2 * (√V + ε) ^ 2 + K) := by
      fun_prop
    refine ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε
  have hsq := Real.sq_sqrt hV0
  change V ≤ _
  rw [add_zero, mul_zero, hsq] at hlim
  have hK' : 12 * C₁ * n = 4 * K := by rw [hK]; ring
  rw [hK']
  linarith

end

/-! ### Isotropic log-concave laws

We damp and truncate an isotropic log-concave law, smooth it, and pass to the limit with Fatou's
lemma.
-/

section

open Real Set Filter Topology Finset
open scoped RealInnerProductSpace ContDiff ENNReal
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
variable {s R t : ℝ} {m : Measure (EuclideanSpace ℝ (Fin n))}

/-- The variance bound for the squared radius of a compactly supported law. -/
private lemma var_compact [IsProbabilityMeasure m] (hm : ∀ᵐ y ∂m, y ∈ Metric.closedBall 0 R)
    (hs : 0 < s)
    (hlc : IsLogConcaveDensity fun x => sm 4 m x * exp (st s 4 * ‖x‖ ^ 2 / 2))
    (hcov : ∀ v : E, ‖v‖ = 1 → ∫ y, ⟪v, y⟫ ^ 2 ∂m ≤ 5 / 4) {a : E}
    (haa : ∀ w : E, ⟪a, w⟫ = ∫ y, ⟪w, y⟫ ∂m) :
    ∫ y, (‖y - a‖ ^ 2 - ∫ z, ‖z - a‖ ^ 2 ∂m) ^ 2 ∂m ≤ 12 * C₁ * n := by
  have h4p : (0 : ℝ) < 4 := by norm_num
  have hg := gm_prob (n := n) h4p
  have hN := sm_nice hm hs h4p hlc
  have hνp := hN.prob
  have hlc' := lc_of_mul_exp (st_pos hs h4p).le hN.smooth.continuous hN.pos hlc
  set ν := wm (sm 4 m) with hν
  have hcovν (v : E) (hv : ‖v‖ = 1) :
      ∫ x, (⟪v, x⟫ - ∫ y, ⟪v, y⟫ ∂ν) ^ 2 ∂ν ≤ 3 / 2 := by
    have h1 := sm_var_le hm h4p v
    rw [hv] at h1
    linarith [hcov v hv]
  have hvar := var_nice hN hlc' (fun F hF ⟨A, hA⟩ => (sm_transfer hm h4p hF
    (by simpa using (abs_nonneg _).trans (hA 0)) hA).1) hcovν (a := a)
    (fun w => (haa w).trans (sm_first hm h4p w).symm)
  refine le_trans ?_ hvar
  set c := ∫ y, ‖y - a‖ ^ 2 ∂ν with hc
  have hd (x : E) : ‖x - a‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
    have h1 := norm_sub_le x a
    nlinarith [norm_nonneg (x - a), sq_nonneg (‖x‖ - ‖a‖), norm_nonneg x, norm_nonneg a]
  have hgr : ∀ x : E,
      |(‖x - a‖ ^ 2 - c) ^ 2| ≤ (16 + 16 * ‖a‖ ^ 4 + 2 * c ^ 2) * (1 + ‖x‖ ^ 4) := by
    intro x
    rw [abs_of_nonneg (sq_nonneg _)]
    have h5 : (‖x - a‖ ^ 2) ^ 2 ≤ (2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (hd x) 2
    have h6 : (‖x - a‖ ^ 2 - c) ^ 2 ≤ 2 * (‖x - a‖ ^ 2) ^ 2 + 2 * c ^ 2 := by
      nlinarith [sq_nonneg (‖x - a‖ ^ 2 + c)]
    have h7 : (2 * ‖x‖ ^ 2 + 2 * ‖a‖ ^ 2) ^ 2 ≤ 8 * ‖x‖ ^ 4 + 8 * ‖a‖ ^ 4 := by
      nlinarith [sq_nonneg (‖x‖ ^ 2 - ‖a‖ ^ 2)]
    have h8 : 0 ≤ ‖x‖ ^ 4 := by positivity
    have h9 : 0 ≤ ‖a‖ ^ 4 * ‖x‖ ^ 4 := by positivity
    have h10 : 0 ≤ c ^ 2 * ‖x‖ ^ 4 := by positivity
    have h11 : 0 ≤ ‖a‖ ^ 4 := by positivity
    nlinarith
  refine sm_var_ge hm h4p (F := fun x => ‖x - a‖ ^ 2) (by fun_prop) (by positivity) hgr
    (κ := ∫ z : E, ‖z‖ ^ 2 ∂gm n 4) fun y => ?_
  have hzi : Integrable (fun z : E => ‖z‖ ^ 2) (gm n 4) :=
    gm_int_of_le h4p (by fun_prop) (A := 1) fun z => by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]; exact abs_le_four _
  have e : ∀ z : E, ‖y + z - a‖ ^ 2 - c = (‖y - a‖ ^ 2 - c) + 2 * ⟪y - a, z⟫ + ‖z‖ ^ 2 :=
    fun z => by
      rw [show y + z - a = (y - a) + z by abel, norm_add_sq_real]; ring
  simp_rw [e]
  have h1 : Integrable (fun z : E => (‖y - a‖ ^ 2 - c) + 2 * ⟪y - a, z⟫) (gm n 4) :=
    (integrable_const _).add ((gm_lin h4p _).const_mul _)
  rw [integral_add h1 hzi, integral_add (integrable_const _) ((gm_lin h4p _).const_mul _),
    integral_const_mul, gm_mean h4p]
  simp; ring

/-- **Main estimate**: the variance of the squared radius of an isotropic log-concave law. -/
private theorem radius_sq_le {μ : Measure E} (hμ : IsIsotropicLogConcave μ) :
    ∫⁻ x, ENNReal.ofReal ((‖x‖ ^ 2 - n) ^ 2) ∂μ ≤ ENNReal.ofReal (12 * C₁ * n) := by
  obtain ⟨hprob, ⟨p, hp, hd⟩, hmean, hcov⟩ := hμ
  set e := EuclideanSpace.basisFun (Fin n) ℝ with he
  have hii (i : Fin n) : Integrable (fun x => (x i) ^ 2) μ := by
    simpa only [sq] using (hcov i i).1
  have hi2 : Integrable (fun x => ‖x‖ ^ 2) μ := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    exact integrable_finsetSum _ fun i _ => hii i
  have hm2 : ∫ x, ‖x‖ ^ 2 ∂μ = n := by
    simp_rw [EuclideanSpace.real_norm_sq_eq]
    rw [integral_finsetSum _ fun i _ => hii i]
    simp [sq, fun i => (hcov i i).2]
  have hlin (v x : E) : ⟪v, x⟫ = ∑ i, v i * x i := by simp [PiLp.inner_apply, mul_comm]
  have hsec (v : E) : Integrable (fun x => ⟪v, x⟫ ^ 2) μ ∧ ∫ x, ⟪v, x⟫ ^ 2 ∂μ = ‖v‖ ^ 2 := by
    have e1 : (fun x : E => ⟪v, x⟫ ^ 2) = fun x => ∑ i, ∑ j, v i * v j * (x i * x j) := by
      ext x
      rw [hlin, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h1 (i j) : Integrable (fun x : E => v i * v j * (x i * x j)) μ := (hcov i j).1.const_mul _
    rw [e1]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j, ?_⟩
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h1 i j]
    simp_rw [integral_const_mul, (hcov i _).2]
    simp [sq]
  -- the truncated and damped laws
  let B (k : ℕ) : Set E := Metric.closedBall 0 (k : ℝ)
  have hBm (k) : MeasurableSet (B k) := measurableSet_closedBall
  let σ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hσ (k) : 0 < σ k := by positivity
  let w (k : ℕ) (x : E) : ℝ := (B k).indicator (fun x => exp (shellTilt 0 (σ k) x)) x
  have hsh (k) (x : E) : shellTilt 0 (σ k) x ≤ 0 := by
    simp only [shellTilt, inner_zero_left, zero_sub, neg_nonpos]
    have := hσ k; positivity
  have hshc (k) : Continuous (shellTilt 0 (σ k) : E → ℝ) := by unfold shellTilt; fun_prop
  have hw0 (k) (x) : 0 ≤ w k x := indicator_nonneg (fun _ _ => (exp_pos _).le) _
  have hw1 (k) (x) : w k x ≤ 1 := indicator_le_self' (fun _ _ => (exp_pos _).le) x |>.trans
    (exp_le_one_iff.mpr (hsh k x))
  have hwm (k) : Measurable (w k) := ((hshc k).measurable.exp).indicator (hBm k)
  have hwl (x : E) : Tendsto (fun k => w k x) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k => exp (shellTilt 0 (σ k) x)) atTop (𝓝 1) := by
      have h2 : Tendsto σ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h3 : Tendsto (fun k => shellTilt 0 (σ k) x) atTop (𝓝 0) := by
        have := ((h2.mul_const (‖x‖ ^ 2)).div_const 2).neg
        simp only [zero_mul, zero_div, neg_zero] at this
        refine this.congr fun k => ?_
        simp only [shellTilt, inner_zero_left, zero_sub]
      have := (continuous_exp.tendsto 0).comp h3
      rwa [exp_zero] at this
    refine h1.congr' ?_
    obtain ⟨K, hK⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop K] with k hk
    have : x ∈ B k := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hK.trans (by exact_mod_cast hk)
    simp only [w, indicator_of_mem this]
  have hlim {f : E → ℝ} (hf : Integrable f μ) :
      Tendsto (fun k => ∫ x, w k x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun k => (hwm k).aestronglyMeasurable.mul hf.1) hf.norm (fun k => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 k x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw1 k x)
    · have := (hwl x).mul_const (f x)
      rwa [one_mul] at this
  let z (k : ℕ) : ℝ := ∫ x, w k x * 1 ∂μ
  have hz : Tendsto z atTop (𝓝 1) := by
    have := hlim (integrable_const (1 : ℝ))
    rwa [show ∫ _x : E, (1 : ℝ) ∂μ = 1 by simp] at this
  have hraw (k : ℕ) (f : E → ℝ) : rawM (μ.restrict (B k)) f 0 (σ k) = ∫ x, w k x * f x ∂μ := by
    unfold rawM
    rw [← integral_indicator (hBm k)]
    congr 1; ext x
    simp only [w]
    by_cases hx : x ∈ B k <;> simp [hx]
  have hmn (k : ℕ) (f : E → ℝ) : mn (μ.restrict (B k)) f 0 (σ k) = (∫ x, w k x * f x ∂μ) / z k := by
    rw [mn_eq, hraw, hraw]
  have hdiv {f : E → ℝ} (hf : Integrable f μ) :
      Tendsto (fun k => (∫ x, w k x * f x ∂μ) / z k) atTop (𝓝 (∫ x, f x ∂μ)) := by
    have := (hlim hf).div hz one_ne_zero
    rwa [div_one] at this
  -- means and second moments of the damped laws
  let a (k : ℕ) : E := WithLp.toLp 2 fun i => (∫ x, w k x * x i ∂μ) / z k
  have hal : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => fun i => (∫ x, w k x * x i ∂μ) / z k) atTop
        (𝓝 (0 : Fin n → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro i
      have := hdiv (hmean i).1
      rwa [(hmean i).2] at this
    have := ((PiLp.continuous_toLp 2 _).tendsto (0 : Fin n → ℝ)).comp h1
    exact this
  let τ (k : ℕ) : ℝ := (∫ x, w k x * ‖x - a k‖ ^ 2 ∂μ) / z k
  have hwint (k) {f : E → ℝ} (hf : Integrable f μ) : Integrable (fun x => w k x * f x) μ := by
    refine hf.norm.mono' ((hwm k).aestronglyMeasurable.mul hf.1) (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hw0 k x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw1 k x)
  have hzpos : ∀ᶠ k in atTop, 4 / 5 < z k := hz.eventually_const_lt (by norm_num)
  have hma (k : ℕ) (v : E) : ⟪a k, v⟫ = (∫ x, w k x * ⟪v, x⟫ ∂μ) / z k := by
    have e1 : ∀ x, w k x * ⟪v, x⟫ = ∑ i, v i * (w k x * x i) := fun x => by
      rw [hlin, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => (hwint k (hmean i).1).const_mul _]
    simp_rw [integral_const_mul]
    rw [hlin, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [a]; ring
  have hτ : Tendsto τ atTop (𝓝 n) := by
    have h1 : ∀ᶠ k in atTop, (∫ x, w k x * ‖x‖ ^ 2 ∂μ) / z k - ‖a k‖ ^ 2 = τ k := by
      filter_upwards [hzpos] with k hk
      have hk0 : z k ≠ 0 := by linarith
      have e1 : ∀ x, w k x * ‖x - a k‖ ^ 2 = w k x * ‖x‖ ^ 2 - 2 * (w k x * ⟪a k, x⟫) +
          ‖a k‖ ^ 2 * (w k x * 1) := fun x => by rw [norm_sub_sq_real, real_inner_comm]; ring
      have i1 := hwint k hi2
      have hl1 : Integrable (fun x : E => ⟪a k, x⟫) μ := ((memLp_two_iff_integrable_sq
        (by fun_prop : Continuous _).aestronglyMeasurable).mpr (hsec _).1).integrable (by norm_num)
      have i2 := hwint k hl1
      have i3 := hwint k (integrable_const (1 : ℝ) (μ := μ))
      have i4 : Integrable (fun x => w k x * ‖x‖ ^ 2 - 2 * (w k x * ⟪a k, x⟫)) μ :=
        i1.sub (i2.const_mul 2)
      have h3 := hma k (a k)
      rw [real_inner_self_eq_norm_sq, eq_div_iff hk0] at h3
      simp only [τ]
      simp_rw [e1]
      rw [integral_add i4 (i3.const_mul _), integral_sub i1 (i2.const_mul 2), integral_const_mul,
        integral_const_mul, ← h3]
      change _ = (_ - 2 * (‖a k‖ ^ 2 * z k) + ‖a k‖ ^ 2 * z k) / z k
      field_simp
      ring
    refine Tendsto.congr' h1 ?_
    have h2 := (hdiv hi2).sub ((hal.norm).pow 2)
    rw [hm2] at h2
    simpa using h2
  -- the estimate for the damped laws
  have hest : ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal ((‖x - a k‖ ^ 2 - τ k) ^ 2 * (w k x / z k)) ∂μ ≤
      ENNReal.ofReal (12 * C₁ * n) := by
    filter_upwards [hzpos] with k hk
    have hk0 : 0 < z k := by linarith
    have hne : NeZero (μ.restrict (B k)) := ⟨fun h => by
      have : z k = 0 := by
        change ∫ x, w k x * 1 ∂μ = 0
        rw [← hraw k fun _ => 1]
        unfold rawM; rw [h]; simp
      linarith⟩
    have hball : ∀ᵐ x ∂μ.restrict (B k), x ∈ Metric.closedBall (0 : E) (k : ℝ) :=
      ae_restrict_mem (hBm k)
    have hdens : μ.restrict (B k) =
        volume.withDensity fun x => ENNReal.ofReal ((B k).indicator p x) := by
      rw [hd, restrict_withDensity (hBm k), ← withDensity_indicator (hBm k)]
      exact congrArg (Measure.withDensity (volume : Measure E))
        (indicator_comp_of_zero (s := B k) (f := p) ENNReal.ofReal_zero)
    have hpr := tprob hball 0 (σ k)
    have hlc := lc_map (t := 4) hball (lc_indicator hp (hBm k) (convex_closedBall _ _)) hdens 0
      (hσ k) (by norm_num) (T := fun x => x) continuous_id (fun _ _ _ => rfl) (fun _ _ => le_rfl)
    rw [Measure.map_id'] at hlc
    have hvc := var_compact (tae hball 0 (σ k)) (hσ k) hlc (fun v hv => ?_) (a := a k)
      (fun v => by rw [hma]; exact (hmn k _).symm)
    · have e1 : ∫ y, ‖y - a k‖ ^ 2 ∂(μ.restrict (B k)).tilted (shellTilt 0 (σ k)) = τ k :=
        hmn k fun y => ‖y - a k‖ ^ 2
      rw [e1] at hvc
      have e2 : ∫ y, (‖y - a k‖ ^ 2 - τ k) ^ 2 ∂(μ.restrict (B k)).tilted (shellTilt 0 (σ k)) =
          (∫ x, w k x * (‖x - a k‖ ^ 2 - τ k) ^ 2 ∂μ) / z k :=
        hmn k fun y => (‖y - a k‖ ^ 2 - τ k) ^ 2
      rw [e2] at hvc
      have hbdd : Integrable (fun x => (‖x - a k‖ ^ 2 - τ k) ^ 2 * (w k x / z k)) μ := by
        have h5 := (tint hball (f := fun x => (‖x - a k‖ ^ 2 - τ k) ^ 2) (by fun_prop) 0 (σ k))
        have h6 : Integrable (fun x => exp (shellTilt 0 (σ k) x) * (‖x - a k‖ ^ 2 - τ k) ^ 2)
          (μ.restrict (B k)) := cint hball (by have := hshc k; fun_prop)
        rw [← IntegrableOn, ← integrable_indicator_iff (hBm k)] at h6
        refine (h6.div_const (z k)).congr (ae_of_all _ fun x => ?_)
        simp only [w]
        by_cases hx : x ∈ B k <;> simp [hx]
        ring
      rw [← ofReal_integral_eq_lintegral_ofReal hbdd (ae_of_all _ fun x =>
        mul_nonneg (sq_nonneg _) (div_nonneg (hw0 k x) hk0.le))]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hvc)
      rw [← integral_div]
      congr 1; ext x; ring
    · have h5 := hmn k fun y => ⟪v, y⟫ ^ 2
      unfold mn at h5
      rw [h5, div_le_iff₀ hk0]
      have h6 : ∫ x, w k x * ⟪v, x⟫ ^ 2 ∂μ ≤ ∫ x, ⟪v, x⟫ ^ 2 ∂μ :=
        integral_mono (hwint k (hsec v).1) (hsec v).1 fun x =>
          mul_le_of_le_one_left (sq_nonneg _) (hw1 k x)
      rw [(hsec v).2, hv] at h6
      linarith
  -- Fatou's lemma
  have hF := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun k x => ENNReal.ofReal ((‖x - a k‖ ^ 2 - τ k) ^ 2 * (w k x / z k)))
    fun k => ((Continuous.measurable (by fun_prop)).mul
      ((hwm k).div_const _)).ennreal_ofReal.aemeasurable
  have hpt (x : E) : liminf (fun k => ENNReal.ofReal ((‖x - a k‖ ^ 2 - τ k) ^ 2 *
      (w k x / z k))) atTop = ENNReal.ofReal ((‖x‖ ^ 2 - n) ^ 2) := by
    refine Tendsto.liminf_eq ((ENNReal.continuous_ofReal.tendsto _).comp ?_)
    have h1 : Tendsto (fun k => ‖x - a k‖ ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
      have := ((tendsto_const_nhds (x := x)).sub hal).norm.pow 2
      rwa [sub_zero] at this
    have h2 := ((h1.sub hτ).pow 2).mul ((hwl x).div hz one_ne_zero)
    rwa [div_one, mul_one] at h2
  simp_rw [hpt] at hF
  exact hF.trans (liminf_le_of_frequently_le' hest.frequently)

end

end BoundedWidth

@[expose] public section

/-- **Klartag–Lehec bounded thin-shell width.** There is a real $C > 0$ such that for every
natural number $n \ge 1$ the thin-shell width $\sigma_n \in [0, \infty]$ of dimension $n$
satisfies $\sigma_n \le C$.

Source: Klartag and Lehec, arXiv:2507.15495v1, Introduction and Theorem 1.1. -/
public theorem klartagLehec2025_width_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → thinShellWidth n ≤ ENNReal.ofReal C := by
  have hC := BoundedWidth.C₁_pos
  refine ⟨√(12 * BoundedWidth.C₁), by positivity, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold thinShellWidth
  refine le_trans (ENNReal.rpow_le_rpow (y := ENNReal.ofReal (12 * BoundedWidth.C₁)) (sSup_le ?_)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) ?_
  · rintro v ⟨μ, hμ, rfl⟩
    refine (radius_fluctuation_le_normalized_variance hn μ).trans ?_
    unfold normalizedRadiusVariance
    refine ENNReal.div_le_of_le_mul ((BoundedWidth.radius_sq_le hμ).trans (le_of_eq ?_))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  · change ENNReal.ofReal (12 * BoundedWidth.C₁) ^ (1 / 2 : ℝ) ≤ _
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]

end

end MathlibExt.Probability.ThinShell
