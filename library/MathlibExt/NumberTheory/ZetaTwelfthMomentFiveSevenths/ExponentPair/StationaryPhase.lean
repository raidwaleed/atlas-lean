/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import MathlibExt.Analysis.HarmonicAnalysis.OscillatoryIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Stationary phase

For `R ≥ 1` and a real phase `f` of class `C³` on `ℝ` with `l₂ ≤ f'' ≤ R l₂` and `|f'''| ≤ l₃` on
`[a, b]`, where `l₂, l₃ > 0`, and a stationary point `c ∈ [a, b]`, the integral of `e(f(x))` over
`[a, b]` equals `e(f(c) + 1/8) / √(f''(c))` up to
`O(l₂^(-4/5) l₃^(1/5) + 1/(√l₂ + |f'(a)|) + 1/(√l₂ + |f'(b)|))`, the constant depending on `R`
(E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Lemma 4.6). Near `c` the phase is
compared with its quadratic Taylor polynomial; the integral of `e` of that polynomial is a
constant phase factor times a truncated Fresnel integral. Away from `c` the first derivative test
applies.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Complex MeasureTheory Filter Set
open scoped Real Topology Interval
open MathlibExt.Analysis.OscillatoryIntegral

/- For `s, α > 0`, the integral of `exp(i s x²/2)` over `[-α, α]` differs from
`√(2π/s) e^(iπ/4)` by at most `4/(s α)`. -/
private lemma fresnel_approx {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    ‖(∫ x in -α..α, cexp ((s * x ^ 2 / 2 : ℝ) * I)) -
      (Real.sqrt (2 * π / s) : ℂ) * cexp ((π / 4 : ℝ) * I)‖ ≤ 4 / (s * α) := by
  have key : ∀ η : ℝ, 0 < η → ‖(∫ x in -α..α, cexp (-((η : ℂ) - s / 2 * I) * (x : ℂ) ^ 2)) -
      (π / ((η : ℂ) - s / 2 * I)) ^ (1 / 2 : ℂ)‖ ≤ 4 / (s * α) := by
    intro η hη
    set b : ℂ := (η : ℂ) - s / 2 * I with hbdef
    have hb : 0 < b.re := by simpa [hbdef] using hη
    have hbn : s / 2 ≤ ‖b‖ := by
      have := Complex.abs_im_le_norm b
      rwa [show b.im = -(s / 2) by simp [hbdef], abs_neg, abs_of_pos (by positivity)] at this
    have hbpos : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) hbn
    have hI : ∀ u v, IntervalIntegrable (fun x : ℝ => cexp (-b * (x : ℂ) ^ 2)) volume u v :=
      fun u v => (by fun_prop : Continuous fun x : ℝ => cexp (-b * (x : ℂ) ^ 2)).intervalIntegrable
        u v
    have hlim : Tendsto (fun R : ℝ => ∫ x in -R..id R, cexp (-b * (x : ℂ) ^ 2)) atTop
        (𝓝 ((π / b) ^ (1 / 2 : ℂ))) := by
      rw [← integral_gaussian_complex hb]
      exact intervalIntegral_tendsto_integral (integrable_cexp_neg_mul_sq hb)
        tendsto_neg_atTop_atBot tendsto_id
    have hle : ∀ᶠ R : ℝ in atTop, ‖(∫ x in -α..α, cexp (-b * (x : ℂ) ^ 2)) -
        ∫ x in -R..id R, cexp (-b * (x : ℂ) ^ 2)‖ ≤ 2 / (‖b‖ * α) := by
      filter_upwards [eventually_ge_atTop α] with R hR
      have h1 := MathlibExt.Analysis.OscillatoryIntegral.Internal.norm_integral_gaussian_tail_le hb hα
        hR
      have h2 : ‖∫ x in -R..-α, cexp (-b * (x : ℂ) ^ 2)‖ ≤ 1 / (‖b‖ * α) := by
        rw [← intervalIntegral.integral_comp_neg fun x : ℝ => cexp (-b * (x : ℂ) ^ 2)]
        simpa using h1
      have h3 : (∫ x in -α..α, cexp (-b * (x : ℂ) ^ 2)) -
          ∫ x in -R..id R, cexp (-b * (x : ℂ) ^ 2) =
          -((∫ x in -R..-α, cexp (-b * (x : ℂ) ^ 2)) + ∫ x in α..R, cexp (-b * (x : ℂ) ^ 2)) := by
        rw [id_eq, ← intervalIntegral.integral_add_adjacent_intervals (hI (-R) (-α)) (hI (-α) R),
          ← intervalIntegral.integral_add_adjacent_intervals (hI (-α) α) (hI α R)]
        ring
      rw [h3, norm_neg]
      refine (norm_add_le _ _).trans ((add_le_add h2 h1).trans (le_of_eq ?_))
      ring
    have hlim' := ((hlim.const_sub (∫ x in -α..α, cexp (-b * (x : ℂ) ^ 2))).norm)
    refine (le_of_tendsto hlim' hle).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- let `η` tend to `0`
  set z₀ : ℂ := π / (((0 : ℝ) : ℂ) - s / 2 * I) with hz₀
  have hz₀e : z₀ = ((2 * π / s : ℝ) : ℂ) * I := by
    have e : ((0 : ℝ) : ℂ) - s / 2 * I = (-(s / 2) : ℂ) * I := by push_cast; ring
    rw [hz₀, e, ← div_div, Complex.div_I]
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast
    field_simp
  have hz₀slit : z₀ ∈ slitPlane := by
    rw [hz₀e]; right; simp; positivity
  have hcont : ContinuousAt (fun η : ℝ =>
      ‖(∫ x in -α..α, cexp (-((η : ℂ) - s / 2 * I) * (x : ℂ) ^ 2)) -
        (π / ((η : ℂ) - s / 2 * I)) ^ (1 / 2 : ℂ)‖) 0 := by
    refine (ContinuousAt.sub ?_ ?_).norm
    · exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) _ _).continuousAt
    · have hden : ((0 : ℝ) : ℂ) - s / 2 * I ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp at this
        linarith
      have h1 : ContinuousAt (fun η : ℝ => π / ((η : ℂ) - s / 2 * I)) 0 :=
        (continuousAt_const.div (Complex.continuous_ofReal.continuousAt.sub continuousAt_const)
          hden)
      exact (continuousAt_cpow_const (Or.inr (by rw [← hz₀]; rw [hz₀e]; simp; positivity))).comp
        h1
  have h0 : ∫ x in -α..α, cexp ((s * x ^ 2 / 2 : ℝ) * I) =
      ∫ x in -α..α, cexp (-(((0 : ℝ) : ℂ) - s / 2 * I) * (x : ℂ) ^ 2) := by
    congr 1 with x
    push_cast
    ring_nf
  have hval : z₀ ^ (1 / 2 : ℂ) = (Real.sqrt (2 * π / s) : ℂ) * cexp ((π / 4 : ℝ) * I) := by
    have hx : (0 : ℝ) < 2 * π / s := by positivity
    rw [hz₀e, Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hx.ne') I_ne_zero),
      Complex.log_ofReal_mul hx I_ne_zero, Complex.log_I, add_mul, Complex.exp_add,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    congr 1
    · push_cast; ring_nf
    · congr 1; push_cast; ring
  rw [h0, ← hval]
  refine le_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη using key η hη

/- For `κ > 0` and `α₁, α₂ ≥ 0`, the integral of `exp(i κ y²/2)` over `[-α₁, α₂]` compared with
`√(2π/κ) e^(iπ/4)`, with an additional bound depending on `min α₁ α₂` when `α₁, α₂ > 0`. -/
private lemma quad_part {κ α₁ α₂ : ℝ} (hκ : 0 < κ) (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) :
    ‖(∫ y in -α₁..α₂, cexp ((κ * y ^ 2 / 2 : ℝ) * I)) -
      (Real.sqrt (2 * π / κ) : ℂ) * cexp ((π / 4 : ℝ) * I)‖ ≤ 13 / Real.sqrt κ ∧
    (0 < min α₁ α₂ → ‖(∫ y in -α₁..α₂, cexp ((κ * y ^ 2 / 2 : ℝ) * I)) -
      (Real.sqrt (2 * π / κ) : ℂ) * cexp ((π / 4 : ℝ) * I)‖ ≤ 8 / (κ * min α₁ α₂)) := by
  have hψ : ∀ y : ℝ, HasDerivAt (fun y : ℝ => κ * y ^ 2 / 2) (κ * y) y := by
    intro y
    have := ((hasDerivAt_pow 2 y).const_mul κ).div_const 2
    convert this using 1; ring
  have hψ' : ∀ y : ℝ, HasDerivAt (fun y : ℝ => κ * y) κ y := by
    intro y; simpa using (hasDerivAt_id y).const_mul κ
  have hcont : Continuous fun _ : ℝ => κ := continuous_const
  have hsq : Real.sqrt κ > 0 := Real.sqrt_pos.mpr hκ
  have hFr : ‖(Real.sqrt (2 * π / κ) : ℂ) * cexp ((π / 4 : ℝ) * I)‖ ≤ 3 / Real.sqrt κ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div (by positivity),
      div_le_div_iff_of_pos_right hsq]
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_le_four
    nlinarith
  constructor
  · have h := norm_integral_cexp_le_of_le_second_deriv (a := -α₁) (b := α₂) (by linarith) hκ
      hψ hψ' hcont (fun _ _ => le_rfl)
    refine (norm_sub_le _ _).trans ?_
    have : 10 / Real.sqrt κ + 3 / Real.sqrt κ = 13 / Real.sqrt κ := by ring
    linarith
  · intro hα
    set α := min α₁ α₂ with hαdef
    have hI : ∀ u v, IntervalIntegrable (fun y : ℝ => cexp ((κ * y ^ 2 / 2 : ℝ) * I)) volume u v :=
      fun u v => (by fun_prop : Continuous fun y : ℝ => cexp ((κ * y ^ 2 / 2 : ℝ) * I))
        |>.intervalIntegrable u v
    have hfr := fresnel_approx hκ hα
    rcases le_total α₁ α₂ with h12 | h12
    · have hαe : α = α₁ := min_eq_left h12
      have hsplit : (∫ y in -α₁..α₂, cexp ((κ * y ^ 2 / 2 : ℝ) * I)) =
          (∫ y in -α..α, cexp ((κ * y ^ 2 / 2 : ℝ) * I)) +
            ∫ y in α..α₂, cexp ((κ * y ^ 2 / 2 : ℝ) * I) := by
        rw [hαe, intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
      have hrest : ‖∫ y in α..α₂, cexp ((κ * y ^ 2 / 2 : ℝ) * I)‖ ≤ 4 / (κ * α) := by
        refine norm_integral_cexp_le_of_le_abs_deriv (by rw [hαe]; exact h12)
          (by positivity) hψ hψ' hcont (fun _ _ => hκ.le) fun y hy => ?_
        rw [abs_of_pos (mul_pos hκ (lt_of_lt_of_le hα hy.1))]
        exact mul_le_mul_of_nonneg_left hy.1 hκ.le
      rw [hsplit, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      have : 4 / (κ * α) + 4 / (κ * α) = 8 / (κ * α) := by ring
      linarith
    · have hαe : α = α₂ := min_eq_right h12
      have hsplit : (∫ y in -α₁..α₂, cexp ((κ * y ^ 2 / 2 : ℝ) * I)) =
          (∫ y in -α₁..-α, cexp ((κ * y ^ 2 / 2 : ℝ) * I)) +
            ∫ y in -α..α, cexp ((κ * y ^ 2 / 2 : ℝ) * I) := by
        rw [hαe, intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
      have hrest : ‖∫ y in -α₁..-α, cexp ((κ * y ^ 2 / 2 : ℝ) * I)‖ ≤ 4 / (κ * α) := by
        refine norm_integral_cexp_le_of_le_abs_deriv (by rw [hαe]; linarith)
          (by positivity) hψ hψ' hcont (fun _ _ => hκ.le) fun y hy => ?_
        have hy2 : y ≤ -α := hy.2
        rw [abs_of_neg (by nlinarith)]
        nlinarith
      rw [hsplit, add_sub_assoc]
      refine (norm_add_le _ _).trans ?_
      have : 4 / (κ * α) + 4 / (κ * α) = 8 / (κ * α) := by ring
      linarith

/- For `F` differentiable on `ℝ`, a bound on `F'` on the segment from `u` to `v` gives a Lipschitz
bound between `u` and `v`. -/
private lemma abs_sub_le_of_deriv {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) {u v B : ℝ}
    (hB : ∀ z ∈ Set.uIcc u v, |F' z| ≤ B) : |F v - F u| ≤ B * |v - u| := by
  rcases lt_trichotomy u v with h | h | h
  · obtain ⟨ζ, hζ, e⟩ := exists_hasDerivAt_eq_slope F F' h
      (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => hF x)
    rw [eq_div_iff (by linarith)] at e
    rw [← e, abs_mul, abs_of_pos (by linarith : 0 < v - u)]
    exact mul_le_mul_of_nonneg_right (hB ζ (Set.uIcc_of_le h.le ▸ ⟨hζ.1.le, hζ.2.le⟩))
      (by linarith)
  · subst h; simp
  · obtain ⟨ζ, hζ, e⟩ := exists_hasDerivAt_eq_slope F F' h
      (fun x _ => (hF x).continuousAt.continuousWithinAt) (fun x _ => hF x)
    rw [eq_div_iff (by linarith)] at e
    rw [abs_sub_comm, ← e, abs_mul, abs_of_pos (by linarith : 0 < u - v), abs_sub_comm,
      abs_of_pos (by linarith : 0 < u - v)]
    exact mul_le_mul_of_nonneg_right (hB ζ (Set.uIcc_of_ge h.le ▸ ⟨hζ.1.le, hζ.2.le⟩))
      (by linarith)

/- Taylor's bound for the phase near the stationary point. -/
private lemma taylor_bound {φ g g₂ g₃ : ℝ → ℝ} {a b c l₃ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (g x) x) (hg : ∀ x, HasDerivAt g (g₂ x) x)
    (hg₂ : ∀ x, HasDerivAt g₂ (g₃ x) x) (hc : g c = 0) (hac : a ≤ c) (hcb : c ≤ b)
    (hb3 : ∀ x ∈ Set.Icc a b, |g₃ x| ≤ l₃) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |φ x - (φ c + g₂ c * (x - c) ^ 2 / 2)| ≤ l₃ * |x - c| ^ 3 := by
  have hl₃ : 0 ≤ l₃ := (abs_nonneg _).trans (hb3 c ⟨hac, hcb⟩)
  have hsub : ∀ y ∈ Set.uIcc c x, y ∈ Set.Icc a b := fun y hy =>
    Set.uIcc_subset_Icc ⟨hac, hcb⟩ hx hy
  set r : ℝ → ℝ := fun y => φ y - (φ c + g₂ c * (y - c) ^ 2 / 2) with hr
  set r' : ℝ → ℝ := fun y => g y - g₂ c * (y - c) with hr'
  have hrd : ∀ y, HasDerivAt r (r' y) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => g₂ c * (y - c) ^ 2 / 2) (g₂ c * (y - c)) y := by
      have := (((hasDerivAt_id y).sub_const c).pow 2).const_mul (g₂ c) |>.div_const 2
      exact this.congr_deriv (by simp; ring)
    exact ((hφ y).sub ((hasDerivAt_const y (φ c)).add h1)).congr_deriv (by simp [hr'])
  have hr'd : ∀ y, HasDerivAt r' (g₂ y - g₂ c) y := by
    intro y
    have := (hg y).sub (((hasDerivAt_id y).sub_const c).const_mul (g₂ c))
    exact this.congr_deriv (by simp)
  have hstep1 : ∀ y ∈ Set.uIcc c x, |g₂ y - g₂ c| ≤ l₃ * |x - c| := by
    intro y hy
    have h := abs_sub_le_of_deriv hg₂ (u := c) (v := y) (B := l₃) (fun z hz => hb3 z
      (hsub z (Set.uIcc_subset_uIcc_left hy hz)))
    have hyc : |y - c| ≤ |x - c| := Set.abs_sub_left_of_mem_uIcc hy
    calc |g₂ y - g₂ c| ≤ l₃ * |y - c| := h
      _ ≤ l₃ * |x - c| := mul_le_mul_of_nonneg_left hyc hl₃
  have hstep2 : ∀ y ∈ Set.uIcc c x, |r' y| ≤ l₃ * |x - c| * |x - c| := by
    intro y hy
    have h := abs_sub_le_of_deriv hr'd (u := c) (v := y) (B := l₃ * |x - c|) (fun z hz =>
      hstep1 z (Set.uIcc_subset_uIcc_left hy hz))
    have hr'c : r' c = 0 := by simp [hr', hc]
    rw [hr'c, sub_zero] at h
    have hyc : |y - c| ≤ |x - c| := Set.abs_sub_left_of_mem_uIcc hy
    calc |r' y| ≤ l₃ * |x - c| * |y - c| := h
      _ ≤ l₃ * |x - c| * |x - c| := mul_le_mul_of_nonneg_left hyc (by positivity)
  have h := abs_sub_le_of_deriv hrd (u := c) (v := x) (B := l₃ * |x - c| * |x - c|) hstep2
  have hrc : r c = 0 := by simp [hr]
  rw [hrc, sub_zero] at h
  calc |r x| ≤ l₃ * |x - c| * |x - c| * |x - c| := h
    _ = l₃ * |x - c| ^ 3 := by ring

/- Away from the stationary point the first derivative test applies. -/
private lemma outer_right {φ g g₂ : ℝ → ℝ} {a b c l₂ δ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (g x) x) (hg : ∀ x, HasDerivAt g (g₂ x) x) (hg₂c : Continuous g₂)
    (hc : g c = 0) (hac : a ≤ c) (hδ : 0 < δ) (hcb : c + δ ≤ b) (hl₂ : 0 < l₂)
    (hb2 : ∀ x ∈ Set.Icc a b, l₂ ≤ g₂ x) :
    ‖∫ x in (c + δ)..b, cexp (φ x * I)‖ ≤ 4 / (l₂ * δ) := by
  refine norm_integral_cexp_le_of_le_abs_deriv hcb (by positivity) hφ hg hg₂c
    (fun x hx => hl₂.le.trans (hb2 x ⟨by linarith [hx.1], hx.2⟩)) fun x hx => ?_
  have hxc : c < x := by linarith [hx.1]
  obtain ⟨ζ, hζ, e⟩ := exists_hasDerivAt_eq_slope g g₂ hxc
    (fun y _ => (hg y).continuousAt.continuousWithinAt) (fun y _ => hg y)
  rw [hc, sub_zero, eq_div_iff (by linarith)] at e
  have hζb : l₂ ≤ g₂ ζ := hb2 ζ ⟨by linarith [hζ.1], by linarith [hζ.2, hx.2]⟩
  rw [← e, abs_of_pos (by nlinarith)]
  nlinarith [hx.1]

private lemma outer_left {φ g g₂ : ℝ → ℝ} {a b c l₂ δ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (g x) x) (hg : ∀ x, HasDerivAt g (g₂ x) x) (hg₂c : Continuous g₂)
    (hc : g c = 0) (hcb : c ≤ b) (hδ : 0 < δ) (hac : a ≤ c - δ) (hl₂ : 0 < l₂)
    (hb2 : ∀ x ∈ Set.Icc a b, l₂ ≤ g₂ x) :
    ‖∫ x in a..(c - δ), cexp (φ x * I)‖ ≤ 4 / (l₂ * δ) := by
  refine norm_integral_cexp_le_of_le_abs_deriv hac (by positivity) hφ hg hg₂c
    (fun x hx => hl₂.le.trans (hb2 x ⟨hx.1, by linarith [hx.2]⟩)) fun x hx => ?_
  have hxc : x < c := by linarith [hx.2]
  obtain ⟨ζ, hζ, e⟩ := exists_hasDerivAt_eq_slope g g₂ hxc
    (fun y _ => (hg y).continuousAt.continuousWithinAt) (fun y _ => hg y)
  rw [hc, eq_div_iff (by linarith)] at e
  have hζb : l₂ ≤ g₂ ζ := hb2 ζ ⟨by linarith [hζ.1, hx.1], by linarith [hζ.2]⟩
  have hgx : g x = -(g₂ ζ * (c - x)) := by linarith
  rw [hgx, abs_neg, abs_of_pos (by nlinarith)]
  nlinarith [hx.2]

/- The quadratic error near an endpoint, in terms of the derivative there. -/
private lemma endpoint_bound {QE e κ l₂ R G : ℝ} (hR : 1 ≤ R) (he : 0 ≤ e) (hl₂ : 0 < l₂)
    (hκ : l₂ ≤ κ) (hG : |G| ≤ R * l₂ * e) (h1 : QE ≤ 13 / Real.sqrt κ)
    (h2 : 0 < e → QE ≤ 8 / (κ * e)) :
    QE ≤ max 26 (16 * R) * (1 / (Real.sqrt l₂ + |G|)) := by
  have hs : 0 < Real.sqrt l₂ := Real.sqrt_pos.mpr hl₂
  have hsκ : Real.sqrt l₂ ≤ Real.sqrt κ := Real.sqrt_le_sqrt hκ
  have hden : 0 < Real.sqrt l₂ + |G| := by positivity
  have hK : 0 ≤ max 26 (16 * R) := le_trans (by norm_num) (le_max_left _ _)
  rcases le_or_gt |G| (Real.sqrt l₂) with hGs | hGs
  · calc QE ≤ 13 / Real.sqrt κ := h1
      _ ≤ 13 / Real.sqrt l₂ := div_le_div_of_nonneg_left (by norm_num) hs hsκ
      _ ≤ 26 * (1 / (Real.sqrt l₂ + |G|)) := by
          rw [mul_one_div, div_le_div_iff₀ hs hden]; linarith
      _ ≤ max 26 (16 * R) * (1 / (Real.sqrt l₂ + |G|)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hGpos : 0 < |G| := lt_trans hs hGs
    have hepos : 0 < e := by
      by_contra hc
      have : e = 0 := le_antisymm (not_lt.mp hc) he
      rw [this, mul_zero] at hG
      linarith
    calc QE ≤ 8 / (κ * e) := h2 hepos
      _ ≤ 8 / (l₂ * e) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_right hκ he)
      _ ≤ 8 * R / |G| := by
          rw [div_le_div_iff₀ (by positivity) hGpos]; nlinarith
      _ ≤ 16 * R * (1 / (Real.sqrt l₂ + |G|)) := by
          rw [mul_one_div, div_le_div_iff₀ hGpos hden]; nlinarith
      _ ≤ max 26 (16 * R) * (1 / (Real.sqrt l₂ + |G|)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/- Stationary phase for `exp (i φ)`. -/
private theorem stationary_core {φ g g₂ g₃ : ℝ → ℝ} {a b c l₂ l₃ R : ℝ} (hR : 1 ≤ R)
    (hac : a ≤ c) (hcb : c ≤ b) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃)
    (hφ : ∀ x, HasDerivAt φ (g x) x) (hg : ∀ x, HasDerivAt g (g₂ x) x)
    (hg₂ : ∀ x, HasDerivAt g₂ (g₃ x) x) (hc : g c = 0)
    (hb2 : ∀ x ∈ Set.Icc a b, l₂ ≤ g₂ x ∧ g₂ x ≤ R * l₂)
    (hb3 : ∀ x ∈ Set.Icc a b, |g₃ x| ≤ l₃) :
    ‖(∫ x in a..b, cexp (φ x * I)) -
      (Real.sqrt (2 * π / g₂ c) : ℂ) * cexp ((φ c + π / 4 : ℝ) * I)‖ ≤
      18 * (l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ)) +
        max 26 (16 * R) * (1 / (Real.sqrt l₂ + |g a|) + 1 / (Real.sqrt l₂ + |g b|)) := by
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (hφ x).continuousAt
  have hg₂c : Continuous g₂ := continuous_iff_continuousAt.2 fun x => (hg₂ x).continuousAt
  have hcI : c ∈ Set.Icc a b := ⟨hac, hcb⟩
  set κ := g₂ c with hκdef
  have hκ : l₂ ≤ κ := (hb2 c hcI).1
  have hκpos : 0 < κ := lt_of_lt_of_le hl₂ hκ
  set δ : ℝ := (l₂ * l₃) ^ (-(1 / 5) : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  set E : ℝ := l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) with hE
  have hEpos : 0 < E := by positivity
  have hlogδ : Real.log δ = -(1 / 5) * (Real.log l₂ + Real.log l₃) := by
    rw [hδdef, Real.log_rpow (by positivity), Real.log_mul hl₂.ne' hl₃.ne']
  have hlogE : Real.log E = -(4 / 5) * Real.log l₂ + 1 / 5 * Real.log l₃ := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_rpow hl₂, Real.log_rpow hl₃]
  have hprod : l₂ * δ * E = 1 := by
    apply Real.eq_one_of_pos_of_log_eq_zero (by positivity)
    rw [Real.log_mul (by positivity) hEpos.ne', Real.log_mul hl₂.ne' hδ.ne', hlogδ, hlogE]
    ring
  have hE1 : 4 / (l₂ * δ) = 4 * E := by
    rw [div_eq_iff (by positivity)]
    calc (4 : ℝ) = 4 * (l₂ * δ * E) := by rw [hprod]; ring
      _ = 4 * E * (l₂ * δ) := by ring
  have hE2 : l₃ * δ ^ 4 = E := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr hEpos)
    rw [Real.log_mul hl₃.ne' (by positivity), Real.log_pow, hlogδ, hlogE]
    push_cast; ring
  set u₁ := max a (c - δ) with hu₁
  set u₂ := min b (c + δ) with hu₂
  have hau₁ : a ≤ u₁ := le_max_left _ _
  have hu₁c : u₁ ≤ c := max_le hac (by linarith)
  have hcu₂ : c ≤ u₂ := le_min hcb (by linarith)
  have hu₂b : u₂ ≤ b := min_le_left _ _
  have hI : ∀ u v, IntervalIntegrable (fun x => cexp (φ x * I)) volume u v :=
    fun u v => (by fun_prop : Continuous fun x => cexp (φ x * I)).intervalIntegrable u v
  have hsplit : (∫ x in a..b, cexp (φ x * I)) = (∫ x in a..u₁, cexp (φ x * I)) +
      (∫ x in u₁..u₂, cexp (φ x * I)) + ∫ x in u₂..b, cexp (φ x * I) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  -- outer pieces
  have hL : ‖∫ x in a..u₁, cexp (φ x * I)‖ ≤ 4 * E := by
    rcases le_total (c - δ) a with h | h
    · rw [hu₁, max_eq_left h, intervalIntegral.integral_same, norm_zero]; positivity
    · rw [hu₁, max_eq_right h, ← hE1]
      exact outer_left hφ hg hg₂c hc hcb hδ h hl₂ fun x hx => (hb2 x hx).1
  have hRt : ‖∫ x in u₂..b, cexp (φ x * I)‖ ≤ 4 * E := by
    rcases le_total b (c + δ) with h | h
    · rw [hu₂, min_eq_left h, intervalIntegral.integral_same, norm_zero]; positivity
    · rw [hu₂, min_eq_right h, ← hE1]
      exact outer_right hφ hg hg₂c hc hac hδ h hl₂ fun x hx => (hb2 x hx).1
  -- middle piece: comparison with the quadratic phase
  set Q : ℝ → ℝ := fun x => φ c + κ * (x - c) ^ 2 / 2 with hQ
  have hmid : ‖(∫ x in u₁..u₂, cexp (φ x * I)) - ∫ x in u₁..u₂, cexp (Q x * I)‖ ≤ 2 * E := by
    have hQI : IntervalIntegrable (fun x => cexp (Q x * I)) volume u₁ u₂ :=
      (by fun_prop : Continuous fun x => cexp (Q x * I)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (hI _ _) hQI]
    have hbd : ∀ x ∈ Ι u₁ u₂, ‖cexp (φ x * I) - cexp (Q x * I)‖ ≤ l₃ * δ ^ 3 := by
      intro x hx
      rw [Set.uIoc_of_le (hu₁c.trans hcu₂)] at hx
      have hxI : x ∈ Set.Icc a b := ⟨hau₁.trans hx.1.le, hx.2.trans hu₂b⟩
      have hxc : |x - c| ≤ δ := by
        rw [abs_le]; constructor
        · linarith [hx.1, le_max_right a (c - δ)]
        · linarith [hx.2, min_le_right b (c + δ)]
      have ht := taylor_bound hφ hg hg₂ hc hac hcb hb3 hxI
      have e : cexp (φ x * I) - cexp (Q x * I) =
          cexp (Q x * I) * (cexp (I * ((φ x - Q x : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs]
      refine ht.trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxc 3) hl₃.le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
    have hlen : |u₂ - u₁| ≤ 2 * δ := by
      rw [abs_of_nonneg (by linarith)]
      linarith [le_max_right a (c - δ), min_le_right b (c + δ)]
    calc l₃ * δ ^ 3 * |u₂ - u₁| ≤ l₃ * δ ^ 3 * (2 * δ) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 2 * (l₃ * δ ^ 4) := by ring
      _ = 2 * E := by rw [hE2]
  -- the quadratic phase
  set α₁ := c - u₁ with hα₁
  set α₂ := u₂ - c with hα₂
  have hα₁0 : 0 ≤ α₁ := by linarith
  have hα₂0 : 0 ≤ α₂ := by linarith
  have hQint : (∫ x in u₁..u₂, cexp (Q x * I)) =
      cexp (φ c * I) * ∫ y in -α₁..α₂, cexp ((κ * y ^ 2 / 2 : ℝ) * I) := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun y : ℝ => cexp ((φ c + κ * y ^ 2 / 2 : ℝ) * I)) (a := u₁) (b := u₂) c
    rw [show -α₁ = u₁ - c by rw [hα₁]; ring, show α₂ = u₂ - c from rfl, ←
        intervalIntegral.integral_const_mul]
    rw [hQ, h]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨hq1, hq2⟩ := quad_part hκpos hα₁0 hα₂0
  set Fr : ℂ := (Real.sqrt (2 * π / κ) : ℂ) * cexp ((π / 4 : ℝ) * I) with hFr
  set F : ℂ := ∫ y in -α₁..α₂, cexp ((κ * y ^ 2 / 2 : ℝ) * I) with hF
  have hmain : (Real.sqrt (2 * π / κ) : ℂ) * cexp ((φ c + π / 4 : ℝ) * I) = cexp (φ c *
      I) * Fr := by
    rw [hFr, ← mul_assoc, mul_comm (cexp _) _, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  -- bound for `‖F - Fr‖`
  have hRl : 0 < R * l₂ := mul_pos (lt_of_lt_of_le one_pos hR) hl₂
  have hg2abs : ∀ z ∈ Set.Icc a b, |g₂ z| ≤ R * l₂ := fun z hz => by
    rw [abs_le]; constructor <;> linarith [(hb2 z hz).1, (hb2 z hz).2]
  have hga : |g a| ≤ R * l₂ * (c - a) := by
    have h := abs_sub_le_of_deriv hg (u := a) (v := c) (B := R * l₂) fun z hz =>
      hg2abs z (Set.uIcc_subset_Icc ⟨le_rfl, hac.trans hcb⟩ hcI hz)
    rw [hc, zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ c - a by linarith)] at h
    exact h
  have hgb : |g b| ≤ R * l₂ * (b - c) := by
    have h := abs_sub_le_of_deriv hg (u := c) (v := b) (B := R * l₂) fun z hz =>
      hg2abs z (Set.uIcc_subset_Icc hcI ⟨hac.trans hcb, le_rfl⟩ hz)
    rw [hc, sub_zero, abs_of_nonneg (show 0 ≤ b - c by linarith)] at h
    exact h
  have hTa : 0 ≤ max 26 (16 * R) * (1 / (Real.sqrt l₂ + |g a|)) := by
    have : 0 ≤ max 26 (16 * R) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  have hTb : 0 ≤ max 26 (16 * R) * (1 / (Real.sqrt l₂ + |g b|)) := by
    have : 0 ≤ max 26 (16 * R) := le_trans (by norm_num) (le_max_left _ _)
    positivity
  have hα₁e : α₁ = min (c - a) δ := by
    rw [hα₁, hu₁]; rcases le_total a (c - δ) with h | h
    · rw [max_eq_right h, min_eq_right (by linarith)]; ring
    · rw [max_eq_left h, min_eq_left (by linarith)]
  have hα₂e : α₂ = min (b - c) δ := by
    rw [hα₂, hu₂]; rcases le_total b (c + δ) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]; ring
  have hQE : ‖F - Fr‖ ≤ 8 * E + max 26 (16 * R) * (1 / (Real.sqrt l₂ + |g a|)) +
      max 26 (16 * R) * (1 / (Real.sqrt l₂ + |g b|)) := by
    have hδE : 8 / (κ * δ) ≤ 8 * E := by
      have : 8 / (κ * δ) ≤ 8 / (l₂ * δ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right hκ
            hδ.le)
      have h8 : 8 / (l₂ * δ) = 8 * E := by
        have := hE1; rw [show (8 : ℝ) / (l₂ * δ) = 2 * (4 / (l₂ * δ)) by ring, this]; ring
      linarith
    by_cases hA : c - a ≤ min (b - c) δ
    · -- the left endpoint is closest
      have hm : min α₁ α₂ = c - a := by
        rw [hα₁e, hα₂e, min_eq_left (hA.trans (min_le_right _ _)), min_eq_left hA]
      have := endpoint_bound hR (by linarith) hl₂ hκ hga hq1 (fun he => by
        have h := hq2 (by rw [hm]; exact he); rwa [hm] at h)
      linarith
    by_cases hB : b - c ≤ min (c - a) δ
    · have hm : min α₁ α₂ = b - c := by
        rw [hα₁e, hα₂e, min_eq_left (hB.trans (min_le_right _ _)), min_eq_right hB]
      have := endpoint_bound hR (by linarith) hl₂ hκ hgb hq1 (fun he => by
        have h := hq2 (by rw [hm]; exact he); rwa [hm] at h)
      linarith
    · -- both endpoints are farther than `δ`
      push Not at hA hB
      have hda : δ < c - a := by
        by_contra h; push Not at h
        have h1 : min (b - c) δ < c - a := hA
        have h2 : min (c - a) δ < b - c := hB
        rw [min_eq_left h] at h2
        rcases le_total (b - c) δ with h3 | h3
        · rw [min_eq_left h3] at h1; linarith
        · rw [min_eq_right h3] at h1; linarith
      have hdb : δ < b - c := by
        have h2 : min (c - a) δ < b - c := hB
        rwa [min_eq_right hda.le] at h2
      have hm : min α₁ α₂ = δ := by
        rw [hα₁e, hα₂e, min_eq_right hda.le, min_eq_right hdb.le, min_self]
      have := hq2 (by rw [hm]; exact hδ)
      rw [hm] at this
      linarith
  -- assemble
  have hkey : (∫ x in a..b, cexp (φ x * I)) -
      (Real.sqrt (2 * π / g₂ c) : ℂ) * cexp ((φ c + π / 4 : ℝ) * I) =
      (∫ x in a..u₁, cexp (φ x * I)) + ((∫ x in u₁..u₂, cexp (φ x * I)) -
        ∫ x in u₁..u₂, cexp (Q x * I)) + (∫ x in u₂..b, cexp (φ x * I)) +
        cexp (φ c * I) * (F - Fr) := by
    rw [hsplit, ← hκdef, hmain, hQint]; ring
  rw [hkey]
  have hn : ‖cexp (φ c * I) * (F - Fr)‖ = ‖F - Fr‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖(∫ x in a..u₁, cexp (φ x * I)) + ((∫ x in u₁..u₂, cexp (φ x * I)) -
        ∫ x in u₁..u₂, cexp (Q x * I)) + (∫ x in u₂..b, cexp (φ x * I)) +
        cexp (φ c * I) * (F - Fr)‖
      ≤ ‖∫ x in a..u₁, cexp (φ x * I)‖ + ‖(∫ x in u₁..u₂, cexp (φ x * I)) -
        ∫ x in u₁..u₂, cexp (Q x * I)‖ + ‖∫ x in u₂..b, cexp (φ x * I)‖ +
        ‖cexp (φ c * I) * (F - Fr)‖ := by
        have n1 := norm_add_le ((∫ x in a..u₁, cexp (φ x * I)) + ((∫ x in u₁..u₂, cexp (φ x * I)) -
          ∫ x in u₁..u₂, cexp (Q x * I)) + (∫ x in u₂..b, cexp (φ x * I)))
          (cexp (φ c * I) * (F - Fr))
        have n2 := norm_add_le ((∫ x in a..u₁, cexp (φ x * I)) + ((∫ x in u₁..u₂, cexp (φ x * I)) -
          ∫ x in u₁..u₂, cexp (Q x * I))) (∫ x in u₂..b, cexp (φ x * I))
        have n3 := norm_add_le (∫ x in a..u₁, cexp (φ x * I)) ((∫ x in u₁..u₂, cexp (φ x * I)) -
          ∫ x in u₁..u₂, cexp (Q x * I))
        linarith
    _ ≤ 4 * E + 2 * E + 4 * E + (8 * E + max 26 (16 * R) * (1 / (Real.sqrt l₂ + |g a|)) +
        max 26 (16 * R) * (1 / (Real.sqrt l₂ + |g b|))) := by
        rw [hn]; gcongr
    _ = _ := by ring

/- Stationary phase with uniform error terms. -/
public theorem integral_exp_stationary : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ,
    ∀ {f : ℝ → ℝ} {a b c l₂ l₃ : ℝ}, a ≤ c → c ≤ b → 0 < l₂ → 0 < l₃ →
    ContDiff ℝ 3 f → deriv f c = 0 →
    (∀ x ∈ Set.Icc a b, l₂ ≤ deriv^[2] f x ∧ deriv^[2] f x ≤ R * l₂) →
    (∀ x ∈ Set.Icc a b, |deriv^[3] f x| ≤ l₃) →
    ‖(∫ x in a..b, cexp (2 * π * f x * I)) -
      cexp (2 * π * (f c + 1 / 8) * I) / (Real.sqrt (deriv^[2] f c) : ℂ)‖ ≤
      C * (l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) + 1 / (Real.sqrt l₂ + |deriv f a|) +
        1 / (Real.sqrt l₂ + |deriv f b|)) := by
  intro R hR
  set K₀ : ℝ := max 26 (16 * R) with hK₀
  have hK₀0 : 0 ≤ K₀ := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨18 + K₀, fun {f a b c l₂ l₃} hac hcb hl₂ hl₃ hf hc hb2 hb3 => ?_⟩
  have h2π : 0 < 2 * π := by positivity
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 2 1).differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv (deriv f)) :=
    (hf.iterate_deriv' 1 2).differentiable (by norm_num)
  have e2 : deriv^[2] f = deriv (deriv f) := rfl
  have e3 : deriv^[3] f = deriv (deriv (deriv f)) := rfl
  set φ : ℝ → ℝ := fun x => 2 * π * f x with hφ
  set g : ℝ → ℝ := fun x => 2 * π * deriv f x with hg
  set g₂ : ℝ → ℝ := fun x => 2 * π * deriv (deriv f) x with hg₂
  set g₃ : ℝ → ℝ := fun x => 2 * π * deriv (deriv (deriv f)) x with hg₃
  have hφd : ∀ x, HasDerivAt φ (g x) x := fun x => (hd0 x).hasDerivAt.const_mul _
  have hgd : ∀ x, HasDerivAt g (g₂ x) x := fun x => (hd1 x).hasDerivAt.const_mul _
  have hg₂d : ∀ x, HasDerivAt g₂ (g₃ x) x := fun x => (hd2 x).hasDerivAt.const_mul _
  have hgc : g c = 0 := by simp [hg, hc]
  have hb2' : ∀ x ∈ Set.Icc a b, 2 * π * l₂ ≤ g₂ x ∧ g₂ x ≤ R * (2 * π * l₂) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hb2 x hx
    rw [e2] at h1 h2
    constructor
    · exact mul_le_mul_of_nonneg_left h1 h2π.le
    · calc g₂ x = 2 * π * deriv (deriv f) x := rfl
        _ ≤ 2 * π * (R * l₂) := mul_le_mul_of_nonneg_left h2 h2π.le
        _ = R * (2 * π * l₂) := by ring
  have hb3' : ∀ x ∈ Set.Icc a b, |g₃ x| ≤ 2 * π * l₃ := by
    intro x hx
    have h := hb3 x hx
    rw [e3] at h
    simp only [hg₃, abs_mul, abs_of_pos h2π]
    exact mul_le_mul_of_nonneg_left h h2π.le
  have hcore := stationary_core hR hac hcb (by positivity : 0 < 2 * π * l₂)
    (by positivity : 0 < 2 * π * l₃) hφd hgd hg₂d hgc hb2' hb3'
  -- the main terms agree
  have hfc2 : 0 < deriv (deriv f) c := lt_of_lt_of_le hl₂ ((hb2 c ⟨hac, hcb⟩).1)
  have hmain : (Real.sqrt (2 * π / g₂ c) : ℂ) * cexp ((φ c + π / 4 : ℝ) * I) =
      cexp (2 * π * (f c + 1 / 8) * I) / (Real.sqrt (deriv^[2] f c) : ℂ) := by
    rw [e2]
    have hg₂c : g₂ c = 2 * π * deriv (deriv f) c := rfl
    have hsq : Real.sqrt (2 * π / g₂ c) = 1 / Real.sqrt (deriv (deriv f) c) := by
      rw [hg₂c, show 2 * π / (2 * π * deriv (deriv f) c) = 1 / deriv (deriv f) c by
        field_simp, one_div, Real.sqrt_inv, one_div]
    rw [hsq]
    have hs : (Real.sqrt (deriv (deriv f) c) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hfc2).ne'
    have hφc : φ c = 2 * π * f c := rfl
    rw [hφc]
    push_cast
    field_simp
    congr 1
    ring_nf
  have hint : (∫ x in a..b, cexp (φ x * I)) = ∫ x in a..b, cexp (2 * π * f x * I) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hφ]; push_cast; ring_nf
  rw [hmain, hint] at hcore
  refine hcore.trans ?_
  -- compare the error terms
  set E := l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have hE' : (2 * π * l₂) ^ (-(4 / 5 : ℝ)) * (2 * π * l₃) ^ (1 / 5 : ℝ) ≤ E := by
    rw [Real.mul_rpow h2π.le hl₂.le, Real.mul_rpow h2π.le hl₃.le]
    have h1 : (2 * π) ^ (-(4 / 5 : ℝ)) * (2 * π) ^ (1 / 5 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add h2π]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.two_le_pi]) (by norm_num)
    calc (2 * π) ^ (-(4 / 5 : ℝ)) * l₂ ^ (-(4 / 5 : ℝ)) * ((2 * π) ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ))
        = ((2 * π) ^ (-(4 / 5 : ℝ)) * (2 * π) ^ (1 / 5 : ℝ)) * E := by rw [hE]; ring
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right h1 hE0
      _ = E := one_mul E
  have hsl : Real.sqrt l₂ ≤ Real.sqrt (2 * π * l₂) :=
    Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
  have hT : ∀ y : ℝ, 1 / (Real.sqrt (2 * π * l₂) + |g y|) ≤ 1 / (Real.sqrt l₂ + |deriv f y|) := by
    intro y
    have hpos : 0 < Real.sqrt l₂ + |deriv f y| := by positivity
    apply one_div_le_one_div_of_le hpos
    have : |deriv f y| ≤ |g y| := by
      simp only [hg, abs_mul, abs_of_pos h2π]
      have := abs_nonneg (deriv f y)
      nlinarith [Real.two_le_pi]
    linarith
  have hTa := hT a
  have hTb := hT b
  have h1 : 0 ≤ 1 / (Real.sqrt l₂ + |deriv f a|) := by positivity
  have h2 : 0 ≤ 1 / (Real.sqrt l₂ + |deriv f b|) := by positivity
  calc 18 * ((2 * π * l₂) ^ (-(4 / 5 : ℝ)) * (2 * π * l₃) ^ (1 / 5 : ℝ)) +
        max 26 (16 * R) * (1 / (Real.sqrt (2 * π * l₂) + |g a|) +
          1 / (Real.sqrt (2 * π * l₂) + |g b|))
      ≤ 18 * E + K₀ * (1 / (Real.sqrt l₂ + |deriv f a|) + 1 / (Real.sqrt l₂ + |deriv f b|)) := by
        rw [← hK₀]; gcongr
    _ ≤ (18 + K₀) * (E + 1 / (Real.sqrt l₂ + |deriv f a|) + 1 / (Real.sqrt l₂ + |deriv f b|)) := by
        nlinarith

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
