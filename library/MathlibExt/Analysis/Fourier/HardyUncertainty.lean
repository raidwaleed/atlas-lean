/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Hardy's uncertainty principle

Let $a, b > 0$, and let `f : ℝ → ℂ` be measurable with $|f(x)| \le C e^{-\pi a x^2}$ and
$|\hat f(\omega)| \le C e^{-\pi b \omega^2}$ almost everywhere, for some $C > 0$. If $ab > 1$,
then $f = 0$ almost everywhere. If $ab = 1$, then $f$ is almost everywhere a constant multiple
of $e^{-\pi a x^2}$. If $ab < 1$, there are infinitely many measurable functions satisfying
both bounds, each with its own constant, no nontrivial finite linear combination of which
vanishes almost everywhere. Mathlib's
`𝓕 f ω = ∫ x, e^{-2π i x ω} f x` is the normalization
$\hat f(\omega) = \int_{\mathbb R} f(x) e^{-2\pi i x\omega}\,dx$.

## Main result

* `hardy_uncertainty_principle`: the trichotomy, with the remark that the first bound makes `f`
  integrable and square integrable and `𝓕 f` continuous, so that the second bound holds
  everywhere.

## Proof

The integral $F(z) = \int f(x) e^{-2\pi i x z}\,dx$ is entire and agrees with `𝓕 f` on `ℝ`; the
first bound gives $|F(x + iy)| \le C' e^{\pi y^2 / a}$. For $ab \ge 1$ the entire function
$G(z) = F(z) e^{\pi b z^2}$ satisfies $|G(x + iy)| \le K e^{\pi b x^2}$ and is bounded on `ℝ`.
In the closed first quadrant, $G(z) e^{i t z^2}$ ($t > 0$) is bounded by the same constant:
directly at `z = 0` and outside the sector `0 ≤ arg z < θ`, where `tan θ = πb/(2t)`, and
inside it, since `θ < π/2`, by the Phragmén–Lindelöf principle (Mathlib's
`PhragmenLindelof.horizontal_strip`, after `exp`); letting $t \to 0$ bounds $G$ there. The
other quadrants follow by applying this to $G(-z)$, $\overline{G(\bar z)}$ and
$\overline{G(-\bar z)}$, so $G$ is bounded and hence constant by Liouville's theorem. Hence
`𝓕 f` is a multiple of $e^{-\pi b \omega^2}$, and `f` is the corresponding multiple of
$e^{-\pi x^2 / b}$ almost everywhere, by uniqueness of the Fourier transform on $L^1$
(tested against smooth compactly supported functions written as Fourier transforms of Schwartz
functions). For $ab > 1$ the first bound forces the multiple to be $0$. For $ab < 1$, take
$a < \gamma < 1/b$. Induction on $n$ (differentiating the Fourier
transform) writes the Fourier transform of $x^n e^{-\pi\gamma x^2}$ as
$Q_n(\omega) e^{-\pi \omega^2/\gamma}$ for a polynomial $Q_n$, and linearity extends this to
$P(x) e^{-\pi\gamma x^2}$. For every $\varepsilon > 0$, a polynomial is bounded in modulus by a
constant times $e^{\varepsilon x^2}$, which gives both bounds. The functions
$x^n e^{-\pi\gamma x^2}$ for one such $\gamma$ give the infinite family.
-/

open MeasureTheory Complex Filter Set Topology ComplexConjugate Polynomial
open scoped FourierTransform SchwartzMap Nat

@[expose] public section

namespace MathlibExt.Analysis.Fourier.HardyUncertainty

local notation "π" => Real.pi

private lemma gauss_integrable_mul {a C : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ C * Real.exp (-π * a * x ^ 2)) := by
  have := (integrable_exp_neg_mul_sq (b := π * a) (by positivity)).const_mul C
  simpa [neg_mul] using this

private lemma hardy_integrable {a C : ℝ} (ha : 0 < a) {f : ℝ → ℂ} (hfm : Measurable f)
    (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2)) : Integrable f :=
  (gauss_integrable_mul (C := C) ha).mono' hfm.aestronglyMeasurable hf

private lemma hardy_memLp_two {a C : ℝ} (ha : 0 < a) {f : ℝ → ℂ} (hfm : Measurable f)
    (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2)) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable]
  refine (gauss_integrable_mul (C := C ^ 2) (a := 2 * a) (by positivity)).mono'
    (hfm.norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hf] with x hx
  have h0 : 0 ≤ ‖f x‖ := norm_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖f x‖ ^ 2 ≤ (C * Real.exp (-π * a * x ^ 2)) ^ 2 := pow_le_pow_left₀ h0 hx 2
    _ = C ^ 2 * Real.exp (-π * (2 * a) * x ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

private lemma hardy_fourier_continuous {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

private lemma le_everywhere_of_ae {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ᵐ x, u x ≤ v x) : ∀ x, u x ≤ v x := by
  have hopen : IsOpen {x | v x < u x} := isOpen_lt hv hu
  have hnull : volume {x | v x < u x} = 0 := by
    rw [ae_iff] at h; simpa [not_le] using h
  have := (hopen.measure_eq_zero_iff volume).1 hnull
  intro x
  by_contra hx
  have : x ∈ ({x | v x < u x} : Set ℝ) := lt_of_not_ge hx
  simp_all

private theorem hardy_remark {a b C : ℝ} (ha : 0 < a) {f : ℝ → ℂ} (hfm : Measurable f)
    (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2))
    (hFf : ∀ᵐ ω, ‖𝓕 f ω‖ ≤ C * Real.exp (-π * b * ω ^ 2)) :
    Integrable f ∧ MemLp f 2 ∧ Continuous (𝓕 f) ∧
      ∀ ω, ‖𝓕 f ω‖ ≤ C * Real.exp (-π * b * ω ^ 2) := by
  have hi := hardy_integrable ha hfm hf
  have hc := hardy_fourier_continuous hi
  exact ⟨hi, hardy_memLp_two ha hfm hf, hc,
    le_everywhere_of_ae hc.norm (by fun_prop) hFf⟩

private lemma norm_cexp_I_mul_sq (t : ℝ) (w : ℂ) :
    ‖cexp (I * t * w ^ 2)‖ = Real.exp (-(2 * t * w.re * w.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [sq, mul_re, mul_im]; ring

/-- Bound in the closed first quadrant, with an extra factor `exp (2 t x y)`. -/
private lemma quadrant_bound_aux {G : ℂ → ℂ} (hG : Differentiable ℂ G) {K β : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ z, ‖G z‖ ≤ K * Real.exp (β * z.re ^ 2)) (hr : ∀ x : ℝ, ‖G x‖ ≤ K)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) :
    ‖G z‖ ≤ K * Real.exp (2 * t * z.re * z.im) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hr 0)
  set H : ℂ → ℂ := fun w ↦ G w * cexp (I * t * w ^ 2) with hHdef
  have hH : Differentiable ℂ H := hG.mul (by fun_prop)
  have hnormH : ∀ w, ‖H w‖ = ‖G w‖ * Real.exp (-(2 * t * w.re * w.im)) := by
    intro w; simp only [hHdef, norm_mul, norm_cexp_I_mul_sq]
  have hHle : ∀ w, ‖H w‖ ≤ K * Real.exp (β * w.re ^ 2 - 2 * t * w.re * w.im) := by
    intro w
    rw [hnormH, sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb w) (Real.exp_pos _).le
  -- it suffices to bound `H z` by `K`
  suffices hHz : ‖H z‖ ≤ K by
    have := hnormH z
    have he : Real.exp (-(2 * t * z.re * z.im)) * Real.exp (2 * t * z.re * z.im) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖G z‖ = ‖H z‖ * Real.exp (2 * t * z.re * z.im) := by
          rw [this, mul_assoc, he, mul_one]
      _ ≤ K * Real.exp (2 * t * z.re * z.im) :=
          mul_le_mul_of_nonneg_right hHz (Real.exp_pos _).le
  by_cases hcase : β * z.re ^ 2 - 2 * t * z.re * z.im ≤ 0
  · calc ‖H z‖ ≤ K * Real.exp (β * z.re ^ 2 - 2 * t * z.re * z.im) := hHle z
      _ ≤ K * 1 := by gcongr; exact Real.exp_le_one_iff.mpr hcase
      _ = K := mul_one K
  push Not at hcase
  -- now `z` lies in the sector `0 ≤ arg z < arctan m`, whose angle is less than `π/2`
  have hx0 : 0 < z.re := by
    rcases hx.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hcase; simp at hcase
  set m : ℝ := β / (2 * t) with hm
  have hβpos : 0 < β := by
    rcases hβ.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hcase; nlinarith [mul_nonneg (mul_nonneg ht.le hx) hy]
  have hmpos : 0 < m := by positivity
  set θ : ℝ := Real.arctan m with hθ
  have hθpos : 0 < θ := by rw [hθ, ← Real.arctan_zero]; exact Real.arctan_strictMono hmpos
  have hθlt : θ < π / 2 := Real.arctan_lt_pi_div_two m
  have hyx : z.im / z.re < m := by
    rw [div_lt_iff₀ hx0, hm, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hx0
  have harg0 : 0 ≤ arg z := arg_nonneg_iff.mpr hy
  have hargpi : arg z < π / 2 := by
    have := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx0)
    exact (le_abs_self _).trans_lt this
  have hargθ : arg z ≤ θ := by
    have h1 : arg z = Real.arctan (z.im / z.re) := by
      rw [← tan_arg, Real.arctan_tan (by linarith [Real.pi_pos]) hargpi]
    rw [h1]; exact (Real.arctan_strictMono hyx).le
  -- Phragmén–Lindelöf on the strip `0 < im < θ` for `H ∘ exp`
  have hcosθ : 0 < Real.cos θ := Real.cos_arctan_pos m
  have hsinθ : Real.sin θ = m * Real.cos θ := by
    have := Real.tan_arctan m
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hcosθ.ne'] at this
    exact this
  have key := PhragmenLindelof.horizontal_strip (a := 0) (b := θ) (C := K) (f := H ∘ cexp)
    (z := log z) (hH.comp differentiable_exp).diffContOnCl ?_ (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    (by rw [log_im]; exact harg0) (by rw [log_im]; exact hargθ)
  · simpa [Function.comp, exp_log hz0] using key
  · refine ⟨2, ?_, β + 2 * t, ?_⟩
    · rw [sub_zero, lt_div_iff₀ hθpos]; linarith
    · refine Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun w ↦ ?_)
      simp only [Function.comp, Real.norm_eq_abs, Real.abs_exp]
      refine (hHle _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)
      have hns : (cexp w).re ^ 2 + (cexp w).im ^ 2 = Real.exp w.re ^ 2 := by
        rw [Complex.exp_re, Complex.exp_im]
        have := Real.sin_sq_add_cos_sq w.im
        linear_combination (Real.exp w.re) ^ 2 * this
      have h2 : Real.exp w.re ^ 2 ≤ Real.exp (2 * |w.re|) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith [le_abs_self w.re]
      nlinarith [sq_nonneg ((cexp w).re + (cexp w).im), sq_nonneg (cexp w).im,
        sq_nonneg (cexp w).re]
  · have hw' : cexp w = ((Real.exp w.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, hw]
    simp only [Function.comp, hw', hnormH, ofReal_re, ofReal_im, mul_zero, neg_zero,
      Real.exp_zero, mul_one]
    exact hr _
  · refine (hHle _).trans ?_
    have : β * (cexp w).re ^ 2 - 2 * t * (cexp w).re * (cexp w).im = 0 := by
      rw [Complex.exp_re, Complex.exp_im, hw, hsinθ, hm]
      field_simp
      ring
    rw [this, Real.exp_zero, mul_one]

private lemma quadrant_bound {G : ℂ → ℂ} (hG : Differentiable ℂ G) {K β : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ z, ‖G z‖ ≤ K * Real.exp (β * z.re ^ 2)) (hr : ∀ x : ℝ, ‖G x‖ ≤ K)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) : ‖G z‖ ≤ K := by
  have hlim : Tendsto (fun t : ℝ ↦ K * Real.exp (2 * t * z.re * z.im)) (𝓝[>] 0) (𝓝 K) := by
    have hc : Continuous (fun t : ℝ ↦ K * Real.exp (2 * t * z.re * z.im)) := by fun_prop
    have := hc.tendsto 0
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦
    quadrant_bound_aux hG hβ hb hr ht hx hy)

private lemma entire_bounded_of_gauss_re {G : ℂ → ℂ} (hG : Differentiable ℂ G) {K β : ℝ}
    (hβ : 0 ≤ β)
    (hb : ∀ z, ‖G z‖ ≤ K * Real.exp (β * z.re ^ 2)) (hr : ∀ x : ℝ, ‖G x‖ ≤ K) (z : ℂ) :
    ‖G z‖ ≤ K := by
  rcases le_total 0 z.re with hx | hx <;> rcases le_total 0 z.im with hy | hy
  · exact quadrant_bound hG hβ hb hr hx hy
  · -- fourth quadrant: use `conj ∘ G ∘ conj`
    have hG' : Differentiable ℂ (fun w ↦ conj (G (conj w))) := fun w ↦ by
      have h2 := (hG (conj w)).conj_conj
      rw [conj_conj] at h2
      exact h2
    have := quadrant_bound (G := fun w ↦ conj (G (conj w))) hG' hβ
      (fun w ↦ by simpa using hb (conj w)) (fun x ↦ by simpa using hr x)
      (z := conj z) (by simpa using hx) (by simpa using hy)
    simpa using this
  · -- second quadrant: use `conj ∘ G ∘ (- conj)`
    have hG' : Differentiable ℂ (fun w ↦ conj (G (-conj w))) := fun w ↦ by
      have : DifferentiableAt ℂ (fun w ↦ G (-w)) (conj w) :=
        (hG _).comp _ (differentiableAt_id.neg)
      have h2 := this.conj_conj
      rw [conj_conj] at h2
      exact h2
    have := quadrant_bound (G := fun w ↦ conj (G (-conj w))) hG' hβ
      (fun w ↦ by simpa using hb (-conj w)) (fun x ↦ by simpa using hr (-x))
      (z := -conj z) (by simpa using hx) (by simpa using hy)
    simpa using this
  · -- third quadrant: use `G ∘ neg`
    have hG' : Differentiable ℂ (fun w ↦ G (-w)) := hG.comp differentiable_neg
    have := quadrant_bound (G := fun w ↦ G (-w)) hG' hβ
      (fun w ↦ by simpa using hb (-w)) (fun x ↦ by simpa using hr (-x))
      (z := -z) (by simpa using hx) (by simpa using hy)
    simpa using this

private lemma entire_const_of_gauss_re {G : ℂ → ℂ} (hG : Differentiable ℂ G) {K β : ℝ} (hβ : 0 ≤ β)
    (hb : ∀ z, ‖G z‖ ≤ K * Real.exp (β * z.re ^ 2)) (hr : ∀ x : ℝ, ‖G x‖ ≤ K) (z : ℂ) :
    G z = G 0 := by
  refine hG.apply_eq_apply_of_bounded ?_ z 0
  rw [Metric.isBounded_iff_subset_closedBall 0]
  exact ⟨K, by rintro _ ⟨w, rfl⟩; simpa using entire_bounded_of_gauss_re hG hβ hb hr w⟩

/-- The integral `∫ f(x) e^{-2πixz} dx` for complex `z`. It equals `𝓕 f` on `ℝ`, and it is
entire when `f` is measurable with the Gaussian bound. -/
private noncomputable def FE (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ x : ℝ, cexp (-2 * π * I * x * z) * f x

private lemma FE_real (f : ℝ → ℂ) (ω : ℝ) : FE f ω = 𝓕 f ω := by
  rw [Real.fourier_real_eq_integral_exp_smul, FE]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul]
  congr 2
  push_cast; ring

private lemma norm_kernel (x : ℝ) (z : ℂ) :
    ‖cexp (-2 * π * I * x * z)‖ = Real.exp (2 * π * x * z.im) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]

private lemma gauss_lin_bound {a : ℝ} (ha : 0 < a) (D x : ℝ) :
    Real.exp (D * |x| - π * a * x ^ 2) ≤
      Real.exp (D ^ 2 / (2 * π * a)) * Real.exp (-(π * a / 2) * x ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hpa : 0 < 2 * π * a := by positivity
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have key : D * |x| - π * a * x ^ 2 - (D ^ 2 / (2 * π * a) + -(π * a / 2) * x ^ 2) =
      -((π * a * |x| - D) ^ 2 / (2 * π * a)) := by
    field_simp
    rw [← hx2]; ring
  have : 0 ≤ (π * a * |x| - D) ^ 2 / (2 * π * a) := by positivity
  linarith

private lemma integrable_gauss_half {a : ℝ} (ha : 0 < a) (M : ℝ) :
    Integrable (fun x : ℝ ↦ M * Real.exp (-(π * a / 2) * x ^ 2)) :=
  (integrable_exp_neg_mul_sq (b := π * a / 2) (by positivity)).const_mul M |>.congr
    (Eventually.of_forall fun x ↦ by simp [neg_mul])

section FE
variable {a C : ℝ} {f : ℝ → ℂ}

private lemma kernel_mul_bound (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2))
    (z : ℂ) : ∀ᵐ x : ℝ, ‖cexp (-2 * π * I * x * z) * f x‖ ≤
      C * Real.exp (2 * π * x * z.im - π * a * x ^ 2) := by
  filter_upwards [hf] with x hx
  calc ‖cexp (-2 * π * I * x * z) * f x‖ = Real.exp (2 * π * x * z.im) * ‖f x‖ := by
        rw [norm_mul, norm_kernel]
    _ ≤ Real.exp (2 * π * x * z.im) * (C * Real.exp (-π * a * x ^ 2)) := by gcongr
    _ = C * Real.exp (2 * π * x * z.im - π * a * x ^ 2) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring_nf

private lemma kernel_aesm (hfm : Measurable f) (z : ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ cexp (-2 * π * I * x * z) * f x) volume :=
  ((by fun_prop : Continuous fun x : ℝ ↦ cexp (-2 * π * I * x * z)).measurable.mul
    hfm).aestronglyMeasurable

private lemma exp_lin_le (D x y : ℝ) (hy : |y| ≤ D) :
    Real.exp (2 * π * x * y) ≤ Real.exp (2 * π * D * |x|) := by
  rw [Real.exp_le_exp]
  have h1 : x * y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |x| * |y| ≤ |x| * D := mul_le_mul_of_nonneg_left hy (abs_nonneg x)
  nlinarith [Real.pi_pos]

private lemma kernel_integrable (ha : 0 < a) (hC : 0 ≤ C) (hfm : Measurable f)
    (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2)) (z : ℂ) :
    Integrable (fun x : ℝ ↦ cexp (-2 * π * I * x * z) * f x) := by
  refine (integrable_gauss_half ha
    (C * Real.exp ((2 * π * |z.im|) ^ 2 / (2 * π * a)))).mono' (kernel_aesm hfm z) ?_
  filter_upwards [kernel_mul_bound hf z] with x hx
  refine hx.trans ?_
  have h1 : Real.exp (2 * π * x * z.im - π * a * x ^ 2) ≤
      Real.exp (2 * π * |z.im| * |x| - π * a * x ^ 2) := by
    have := exp_lin_le |z.im| x z.im le_rfl
    rw [Real.exp_le_exp] at this ⊢
    linarith
  calc C * Real.exp (2 * π * x * z.im - π * a * x ^ 2)
      ≤ C * (Real.exp ((2 * π * |z.im|) ^ 2 / (2 * π * a)) *
          Real.exp (-(π * a / 2) * x ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans (gauss_lin_bound ha _ x)) hC
    _ = _ := by ring

private lemma FE_differentiable (ha : 0 < a) (hC : 0 ≤ C) (hfm : Measurable f)
    (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2)) : Differentiable ℂ (FE f) := by
  intro z₀
  set D : ℝ := 1 + 2 * π * (|z₀.im| + 1) with hD
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z x ↦ cexp (-2 * π * I * x * z) * f x)
    (F' := fun z x ↦ (-2 * π * I * x) * cexp (-2 * π * I * x * z) * f x)
    (bound := fun x ↦ 2 * π * C * Real.exp (D ^ 2 / (2 * π * a)) *
      Real.exp (-(π * a / 2) * x ^ 2))
    (x₀ := z₀) (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ kernel_aesm hfm z) (kernel_integrable ha hC hfm hf z₀)
    (((by fun_prop : Continuous fun x : ℝ ↦ (-2 * π * I * x) * cexp (-2 * π * I * x * z₀)
      ).measurable.mul hfm).aestronglyMeasurable) ?_ (integrable_gauss_half ha _) ?_
  · exact hderiv.2.differentiableAt
  · filter_upwards [hf] with x hx
    intro z hz
    have hzim : |z.im| ≤ |z₀.im| + 1 := by
      have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
        rw [← sub_im]; exact abs_im_le_norm _
      have h2 : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
      have := abs_sub_abs_le_abs_sub z.im z₀.im
      linarith
    have hnorm : ‖(-2 * π * I * x) * cexp (-2 * π * I * x * z) * f x‖ =
        2 * π * |x| * (Real.exp (2 * π * x * z.im) * ‖f x‖) := by
      rw [norm_mul, norm_mul, norm_kernel]
      have : ‖(-2 * π * I * x : ℂ)‖ = 2 * π * |x| := by
        simp [abs_of_pos Real.pi_pos]
      rw [this]; ring
    rw [hnorm]
    have hx1 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|, abs_nonneg x]
    have he := exp_lin_le (|z₀.im| + 1) x z.im hzim
    have hg := gauss_lin_bound ha D x
    have hfx : ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2) := hx
    calc 2 * π * |x| * (Real.exp (2 * π * x * z.im) * ‖f x‖)
        ≤ 2 * π * Real.exp |x| * (Real.exp (2 * π * (|z₀.im| + 1) * |x|) *
            (C * Real.exp (-π * a * x ^ 2))) := by
          gcongr
      _ = 2 * π * C * Real.exp (D * |x| - π * a * x ^ 2) := by
          rw [hD, sub_eq_add_neg, Real.exp_add,
            show (1 + 2 * π * (|z₀.im| + 1)) * |x| = |x| + 2 * π * (|z₀.im| + 1) * |x| by ring,
            Real.exp_add]
          simp only [neg_mul]
          ring
      _ ≤ 2 * π * C * (Real.exp (D ^ 2 / (2 * π * a)) * Real.exp (-(π * a / 2) * x ^ 2)) := by
          gcongr
      _ = _ := by ring
  · refine Eventually.of_forall fun x z _ ↦ ?_
    have : HasDerivAt (fun z : ℂ ↦ -2 * π * I * x * z) (-2 * π * I * x) z := by
      simpa using (hasDerivAt_id z).const_mul (-2 * π * I * x)
    simpa [mul_comm, mul_assoc, mul_left_comm] using (this.cexp).mul_const (f x)

private lemma FE_bound (ha : 0 < a)
    (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2)) (z : ℂ) :
    ‖FE f z‖ ≤ C * (∫ x : ℝ, Real.exp (-π * a * x ^ 2)) * Real.exp (π * z.im ^ 2 / a) := by
  set y := z.im
  have hid : ∀ x : ℝ, C * Real.exp (2 * π * x * y - π * a * x ^ 2) =
      C * Real.exp (π * y ^ 2 / a) * Real.exp (-π * a * (x - y / a) ^ 2) := by
    intro x
    rw [mul_assoc C, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have hgi : Integrable (fun x : ℝ ↦ C * Real.exp (π * y ^ 2 / a) *
      Real.exp (-π * a * (x - y / a) ^ 2)) := by
    have h1 := (integrable_exp_neg_mul_sq (b := π * a) (by positivity))
    have h2 := (h1.comp_sub_right (y / a)).const_mul (C * Real.exp (π * y ^ 2 / a))
    refine h2.congr (Eventually.of_forall fun x ↦ ?_)
    simp [neg_mul]
  calc ‖FE f z‖ ≤ ∫ x : ℝ, C * Real.exp (π * y ^ 2 / a) * Real.exp (-π * a * (x - y / a) ^ 2) := by
        refine norm_integral_le_of_norm_le hgi ?_
        filter_upwards [kernel_mul_bound hf z] with x hx
        rw [← hid]; exact hx
    _ = C * Real.exp (π * y ^ 2 / a) * ∫ x : ℝ, Real.exp (-π * a * (x - y / a) ^ 2) :=
        integral_const_mul _ _
    _ = C * Real.exp (π * y ^ 2 / a) * ∫ x : ℝ, Real.exp (-π * a * x ^ 2) := by
        rw [integral_sub_right_eq_self (fun x ↦ Real.exp (-π * a * x ^ 2)) (y / a)]
    _ = _ := by ring

end FE

private lemma innerₗ_real_flip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
  ext; simp

open scoped ContDiff in
private lemma ae_zero_of_fourier_zero {h : ℝ → ℂ} (hh : Integrable h) (h0 : ∀ w, 𝓕 h w = 0) :
    h =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh.locallyIntegrable ?_
  intro g hg hgs
  have hgs' : HasCompactSupport (fun x ↦ (g x : ℂ)) := hgs.comp_left ofReal_zero
  have hg' : ContDiff ℝ ∞ (fun x ↦ (g x : ℂ)) := ofRealCLM.contDiff.comp hg
  let ψ : 𝓢(ℝ, ℂ) := hgs'.toSchwartzMap hg'
  let φs : 𝓢(ℝ, ℂ) := 𝓕⁻ ψ
  have hφs : 𝓕 (φs : ℝ → ℂ) = (ψ : ℝ → ℂ) := by
    rw [← SchwartzMap.fourier_coe]; simp [φs]
  have key := VectorFourier.integral_fourierIntegral_smul_eq_flip (e := Real.fourierChar)
    (μ := volume) (ν := volume) (L := innerₗ ℝ) Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ φs.integrable hh
  rw [innerₗ_real_flip] at key
  have hL : ∀ ξ, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
      (φs : ℝ → ℂ) ξ = (g ξ : ℂ) := by
    intro ξ
    have := congrFun hφs ξ
    exact this
  have hR : ∀ x, VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) h x = 0 :=
    fun x ↦ h0 x
  simp only [hL, hR, smul_zero, integral_zero] at key
  simpa [Complex.real_smul] using key

private lemma norm_cexp_sq (c : ℝ) (z : ℂ) :
    ‖cexp (c * z ^ 2)‖ = Real.exp (c * (z.re ^ 2 - z.im ^ 2)) := by
  rw [Complex.norm_exp]; congr 1; simp [sq, mul_re, mul_im]

private lemma fourier_const_mul (c : ℂ) (g : ℝ → ℂ) (w : ℝ) :
    𝓕 (fun x ↦ c * g x) w = c * 𝓕 g w := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_const_mul]
  congr 1; ext v; rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring

private lemma integrable_fourier_integrand {f : ℝ → ℂ} (hf : Integrable f) (w : ℝ) :
    Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * w)) • f v) := by
  refine hf.norm.mono' ?_ (Eventually.of_forall fun v ↦ (Circle.norm_smul _ _).le)
  exact (Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable.smul hf.1

private lemma fourier_sub_of_integrable {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (w : ℝ) :
    𝓕 (f - g) w = 𝓕 f w - 𝓕 g w := by
  simp only [Real.fourier_real_eq, Pi.sub_apply, smul_sub]
  exact integral_sub (integrable_fourier_integrand hf w) (integrable_fourier_integrand hg w)

/-- Core of Hardy's theorem: for `1 ≤ a b`, `f` is a.e. a multiple of `exp (-π x² / b)`. -/
private theorem hardy_core {a b C : ℝ} (ha : 0 < a) (hb : 0 < b) (hC : 0 < C) (hab : 1 ≤ a * b)
    {f : ℝ → ℂ} (hfm : Measurable f)
    (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2))
    (hFf : ∀ᵐ w, ‖𝓕 f w‖ ≤ C * Real.exp (-π * b * w ^ 2)) :
    ∃ c : ℂ, f =ᵐ[volume] fun x ↦ c * cexp (-π * ((1 / b : ℝ) : ℂ) * x ^ 2) := by
  obtain ⟨hfi, -, -, hall⟩ := hardy_remark (b := b) ha hfm hf hFf
  set G : ℂ → ℂ := fun z ↦ FE f z * cexp (π * b * z ^ 2) with hGdef
  have hGd : Differentiable ℂ G :=
    (FE_differentiable ha hC.le hfm hf).mul (by fun_prop)
  set Ia : ℝ := ∫ x : ℝ, Real.exp (-π * a * x ^ 2)
  have hIa : 0 ≤ Ia := integral_nonneg fun x ↦ (Real.exp_pos _).le
  set K : ℝ := max (C * Ia) C
  have hGb : ∀ z, ‖G z‖ ≤ K * Real.exp (π * b * z.re ^ 2) := by
    intro z
    have h1 := FE_bound ha hf z
    have h2 : ‖cexp (π * b * z ^ 2)‖ = Real.exp (π * b * (z.re ^ 2 - z.im ^ 2)) := by
      have := norm_cexp_sq (π * b) z; push_cast at this; exact this
    have h3 : π * z.im ^ 2 / a + π * b * (z.re ^ 2 - z.im ^ 2) ≤ π * b * z.re ^ 2 := by
      have h5 : z.im ^ 2 / a ≤ b * z.im ^ 2 := by
        rw [div_le_iff₀ ha]; nlinarith [sq_nonneg z.im]
      have h4 : π * (z.im ^ 2 / a) ≤ π * (b * z.im ^ 2) :=
        mul_le_mul_of_nonneg_left h5 Real.pi_pos.le
      have h6 : π * z.im ^ 2 / a + π * b * (z.re ^ 2 - z.im ^ 2) - π * b * z.re ^ 2 =
          π * (z.im ^ 2 / a) - π * (b * z.im ^ 2) := by ring
      linarith
    calc ‖G z‖ = ‖FE f z‖ * Real.exp (π * b * (z.re ^ 2 - z.im ^ 2)) := by
          rw [hGdef, norm_mul, h2]
      _ ≤ C * Ia * Real.exp (π * z.im ^ 2 / a) * Real.exp (π * b * (z.re ^ 2 - z.im ^ 2)) := by
          gcongr
      _ = C * Ia * Real.exp (π * z.im ^ 2 / a + π * b * (z.re ^ 2 - z.im ^ 2)) := by
          rw [Real.exp_add]; ring
      _ ≤ K * Real.exp (π * b * z.re ^ 2) := by
          gcongr
          · exact le_max_left _ _
  have hGr : ∀ x : ℝ, ‖G x‖ ≤ K := by
    intro x
    have h2 : ‖cexp (π * b * (x : ℂ) ^ 2)‖ = Real.exp (π * b * x ^ 2) := by
      have := norm_cexp_sq (π * b) x; push_cast at this; simpa using this
    calc ‖G x‖ = ‖𝓕 f x‖ * Real.exp (π * b * x ^ 2) := by rw [hGdef, norm_mul, h2, FE_real]
      _ ≤ C * Real.exp (-π * b * x ^ 2) * Real.exp (π * b * x ^ 2) := by gcongr; exact hall x
      _ = C := by rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ K := le_max_right _ _
  have hconst := entire_const_of_gauss_re hGd (by positivity) hGb hGr
  -- the Fourier transform is a constant multiple of `e^{-πbω²}`
  have hFw : ∀ w : ℝ, 𝓕 f w = G 0 * cexp (-π * b * (w : ℂ) ^ 2) := by
    intro w
    have hGw : G (w : ℂ) = 𝓕 f w * cexp (π * b * (w : ℂ) ^ 2) := by
      simp only [hGdef, FE_real]
    calc 𝓕 f w = (𝓕 f w * cexp (π * b * (w : ℂ) ^ 2)) * cexp (-π * b * (w : ℂ) ^ 2) := by
          rw [mul_assoc, ← Complex.exp_add,
            show (π : ℂ) * b * (w : ℂ) ^ 2 + -π * b * (w : ℂ) ^ 2 = 0 by ring,
            Complex.exp_zero, mul_one]
      _ = G 0 * cexp (-π * b * (w : ℂ) ^ 2) := by rw [← hGw, hconst]
  -- a multiple of `e^{-πx²/b}` with that Fourier transform
  set b' : ℂ := ((1 / b : ℝ) : ℂ) with hb'
  have hb're : 0 < b'.re := by simp [hb', hb]
  set s : ℂ := 1 / b' ^ (1 / 2 : ℂ) with hs
  have hs0 : s ≠ 0 := by
    rw [hs]; simp only [one_div, ne_eq, inv_eq_zero]
    rw [Complex.cpow_eq_zero_iff]; simp [hb', hb.ne']
  have hg0 := fourier_gaussian_pi hb're
  set g : ℝ → ℂ := fun x ↦ (G 0 / s) * cexp (-π * b' * x ^ 2) with hgdef
  have hgi : Integrable g := by
    have := (integrable_cexp_neg_mul_sq (b := π * b') (by simp [hb', hb, Real.pi_pos])).const_mul
      (G 0 / s)
    refine this.congr (Eventually.of_forall fun x ↦ ?_)
    simp [hgdef, neg_mul, mul_assoc]
  have hFg : ∀ w : ℝ, 𝓕 g w = G 0 * cexp (-π * b * (w : ℂ) ^ 2) := by
    intro w
    rw [hgdef, fourier_const_mul, congrFun hg0 w]
    have : -↑π / b' = -(π : ℂ) * b := by
      rw [hb']; push_cast; field_simp
    rw [this, ← hs]
    field_simp
  refine ⟨G 0 / s, ?_⟩
  have hz := ae_zero_of_fourier_zero (hfi.sub hgi) (fun w ↦ by
    rw [fourier_sub_of_integrable hfi hgi, hFw, hFg, sub_self])
  filter_upwards [hz] with x hx
  have := sub_eq_zero.mp hx
  simpa [hgdef, hb'] using this

private lemma cexp_gauss_eq (b x : ℝ) :
    cexp (-π * ((1 / b : ℝ) : ℂ) * (x : ℂ) ^ 2) = ((Real.exp (-π * (1 / b) * x ^ 2) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]; push_cast; ring_nf

private theorem hardy_parts12 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (C : ℝ) (f : ℝ → ℂ) (hC : 0 < C)
    (hfm : Measurable f) (hf : ∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2))
    (hFf : ∀ᵐ ω, ‖𝓕 f ω‖ ≤ C * Real.exp (-π * b * ω ^ 2)) :
    (Integrable f ∧ MemLp f 2 ∧ Continuous (𝓕 f) ∧
      ∀ ω, ‖𝓕 f ω‖ ≤ C * Real.exp (-π * b * ω ^ 2)) ∧
    (1 < a * b → f =ᵐ[volume] 0) ∧
    (a * b = 1 → ∃ c : ℂ, ∀ᵐ x, f x = c * Real.exp (-π * a * x ^ 2)) := by
  refine ⟨hardy_remark ha hfm hf hFf, fun hab ↦ ?_, fun hab ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hardy_core ha hb hC hab.le hfm hf hFf
    -- the constant vanishes
    have hle : ∀ᵐ x : ℝ, ‖c‖ * Real.exp (-π * (1 / b) * x ^ 2) ≤ C * Real.exp (-π * a * x ^ 2) := by
      filter_upwards [hc, hf] with x hx hfx
      rw [hx, norm_mul, cexp_gauss_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)] at hfx
      exact hfx
    have hall := le_everywhere_of_ae (by fun_prop) (by fun_prop) hle
    have hd : 0 < a - 1 / b := by
      rw [sub_pos, div_lt_iff₀ hb]; linarith
    have hpt : ∀ x : ℝ, ‖c‖ ≤ C * Real.exp (-(π * (a - 1 / b)) * x ^ 2) := by
      intro x
      have h := hall x
      have he : Real.exp (-π * (1 / b) * x ^ 2) * Real.exp (-(π * (a - 1 / b)) * x ^ 2) =
          Real.exp (-π * a * x ^ 2) := by rw [← Real.exp_add]; ring_nf
      have hpos := Real.exp_pos (-π * (1 / b) * x ^ 2)
      nlinarith [Real.exp_pos (-(π * (a - 1 / b)) * x ^ 2)]
    have hlim : Tendsto (fun x : ℝ ↦ C * Real.exp (-(π * (a - 1 / b)) * x ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ -(π * (a - 1 / b)) * x ^ 2) atTop atBot :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by nlinarith [Real.pi_pos])
          |>.congr (fun x ↦ rfl)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
    have hc0 : ‖c‖ ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hpt)
    have : c = 0 := norm_le_zero_iff.mp hc0
    filter_upwards [hc] with x hx
    simp [hx, this]
  · obtain ⟨c, hc⟩ := hardy_core ha hb hC hab.ge hfm hf hFf
    refine ⟨c, ?_⟩
    have hb1 : 1 / b = a := by field_simp; linarith
    filter_upwards [hc] with x hx
    rw [hx, cexp_gauss_eq, hb1]

private lemma abs_pow_le_exp {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : ℝ) :
    |x| ^ n ≤ (1 + n ! / ε ^ n) * Real.exp (ε * x ^ 2) := by
  have he1 : 1 ≤ Real.exp (ε * x ^ 2) := Real.one_le_exp (by positivity)
  have h2 : (ε * x ^ 2) ^ n / n ! ≤ Real.exp (ε * x ^ 2) :=
    Real.pow_div_factorial_le_exp (ε * x ^ 2) (by positivity) n
  have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have h3 : (x ^ 2) ^ n ≤ n ! / ε ^ n * Real.exp (ε * x ^ 2) := by
    rw [mul_pow, div_le_iff₀ hfac] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hε n, sq_nonneg x, pow_nonneg (sq_nonneg x) n]
  have h4 : |x| ^ n ≤ 1 + (x ^ 2) ^ n := by
    rcases le_total |x| 1 with h | h
    · have := pow_le_one₀ (abs_nonneg x) h (n := n)
      linarith [pow_nonneg (sq_nonneg x) n]
    · have : |x| ^ n ≤ |x| ^ (2 * n) := pow_le_pow_right₀ h (by omega)
      rw [pow_mul, sq_abs] at this
      linarith
  nlinarith

/-- A complex polynomial on the real line is bounded by `M * exp (ε * x ^ 2)` for every
`ε > 0`. -/
private lemma poly_growth (Q : ℂ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖Q.eval (x : ℂ)‖ ≤ M * Real.exp (ε * x ^ 2) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨M₁, hM₁, h₁⟩ := hp
    obtain ⟨M₂, hM₂, h₂⟩ := hq
    refine ⟨M₁ + M₂, by positivity, fun x ↦ ?_⟩
    rw [eval_add]
    exact (norm_add_le _ _).trans (by linarith [h₁ x, h₂ x])
  | monomial n a =>
    refine ⟨‖a‖ * (1 + n ! / ε ^ n), by positivity, fun x ↦ ?_⟩
    rw [eval_monomial, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_pow_le_exp hε n x) (norm_nonneg a)

/-- The function `x ↦ P(x) e^{-πγx²}`, for a real `γ`. -/
private noncomputable def pg (P : ℂ[X]) (γ : ℝ) : ℝ → ℂ :=
  fun x ↦ P.eval (x : ℂ) * ((Real.exp (-π * γ * x ^ 2) : ℝ) : ℂ)

private lemma pg_continuous (P : ℂ[X]) (γ : ℝ) : Continuous (pg P γ) := by
  unfold pg
  have : Continuous fun x : ℝ ↦ P.eval (x : ℂ) := P.continuous.comp continuous_ofReal
  fun_prop

private lemma pg_bound (P : ℂ[X]) {γ ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖pg P γ x‖ ≤ M * Real.exp (-(π * γ - ε) * x ^ 2) := by
  obtain ⟨M, hM, h⟩ := poly_growth P hε
  refine ⟨M, hM, fun x ↦ ?_⟩
  rw [pg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc ‖P.eval (x : ℂ)‖ * Real.exp (-π * γ * x ^ 2)
      ≤ M * Real.exp (ε * x ^ 2) * Real.exp (-π * γ * x ^ 2) := by gcongr; exact h x
    _ = M * Real.exp (-(π * γ - ε) * x ^ 2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma pg_integrable (P : ℂ[X]) {γ : ℝ} (hγ : 0 < γ) : Integrable (pg P γ) := by
  obtain ⟨M, -, h⟩ := pg_bound P (γ := γ) (ε := π * γ / 2) (by positivity)
  have hi := (integrable_exp_neg_mul_sq (b := π * γ - π * γ / 2)
    (by nlinarith [Real.pi_pos])).const_mul M
  refine hi.mono' (pg_continuous P γ).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  simpa [neg_mul] using h x

private lemma fourier_add_of_integrable {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (w : ℝ) :
    𝓕 (fun x ↦ f x + g x) w = 𝓕 f w + 𝓕 g w := by
  simp only [Real.fourier_real_eq, smul_add]
  exact integral_add (integrable_fourier_integrand hf w) (integrable_fourier_integrand hg w)

private lemma fourier_pg_X_pow {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    ∃ Q : ℂ[X], ∀ w : ℝ, 𝓕 (pg (X ^ n) γ) w =
      Q.eval (w : ℂ) * ((Real.exp (-π / γ * w ^ 2) : ℝ) : ℂ) := by
  induction n with
  | zero =>
    refine ⟨C (1 / (γ : ℂ) ^ (1 / 2 : ℂ)), fun w ↦ ?_⟩
    have hfun : pg (X ^ 0) γ = fun x : ℝ ↦ cexp (-π * (γ : ℂ) * (x : ℂ) ^ 2) := by
      ext x; simp [pg, Complex.ofReal_exp]
    rw [hfun, fourier_gaussian_pi (by simpa using hγ)]
    simp [Complex.ofReal_exp]
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    set c : ℝ := -π / γ
    refine ⟨C ((-2 * π * I)⁻¹) * (derivative Q + Q * C (2 * (c : ℂ)) * X), fun w ↦ ?_⟩
    have hint := pg_integrable (X ^ n) hγ
    have hint' : Integrable (fun x : ℝ ↦ x • pg (X ^ n) γ x) := by
      refine (pg_integrable (X ^ (n + 1)) hγ).congr (Eventually.of_forall fun x ↦ ?_)
      simp [pg, pow_succ, Complex.real_smul]; ring
    have hd1 := Real.hasDerivAt_fourier hint hint' w
    -- derivative of the right-hand side
    have hfeq : 𝓕 (pg (X ^ n) γ) =
        fun w : ℝ ↦ Q.eval (w : ℂ) * ((Real.exp (c * w ^ 2) : ℝ) : ℂ) := by
      ext w; exact hQ w
    have hd2 : HasDerivAt (fun w : ℝ ↦ Q.eval (w : ℂ) * ((Real.exp (c * w ^ 2) : ℝ) : ℂ))
        ((derivative Q).eval (w : ℂ) * ((Real.exp (c * w ^ 2) : ℝ) : ℂ) +
          Q.eval (w : ℂ) * (((Real.exp (c * w ^ 2) * (c * (2 * w))) : ℝ) : ℂ)) w := by
      have h1 : HasDerivAt (fun w : ℝ ↦ Q.eval (w : ℂ)) ((derivative Q).eval (w : ℂ)) w :=
        (Q.hasDerivAt (w : ℂ)).comp_ofReal
      have h2 : HasDerivAt (fun w : ℝ ↦ Real.exp (c * w ^ 2))
          (Real.exp (c * w ^ 2) * (c * (2 * w))) w := by
        have := ((hasDerivAt_pow 2 w).const_mul c).exp
        simpa [mul_comm, mul_assoc, mul_left_comm] using this
      have h3 := h2.ofReal_comp
      exact h1.mul h3
    rw [hfeq] at hd1
    have huniq := hd1.unique hd2
    -- `𝓕 (x^(n+1) g) = (-2πI)⁻¹ 𝓕 ((-2πI x) (x^n g))`, with `g` the Gaussian
    have hfun : pg (X ^ (n + 1)) γ = fun x : ℝ ↦ (-2 * π * I)⁻¹ *
        ((-2 * π * I * x) • pg (X ^ n) γ x) := by
      ext x
      have : (-2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      simp only [pg, smul_eq_mul, eval_pow, eval_X]
      field_simp
      ring
    rw [hfun, fourier_const_mul, huniq]
    simp only [eval_mul, eval_C, eval_add, eval_X]
    push_cast
    ring

private lemma pg_add (p q : ℂ[X]) (γ : ℝ) : pg (p + q) γ = fun x ↦ pg p γ x + pg q γ x := by
  ext x; simp [pg, add_mul]

private lemma pg_monomial (n : ℕ) (a : ℂ) (γ : ℝ) :
    pg (monomial n a) γ = fun x ↦ a * pg (X ^ n) γ x := by
  ext x; simp [pg, eval_monomial, mul_assoc]

private lemma fourier_pg (P : ℂ[X]) {γ : ℝ} (hγ : 0 < γ) :
    ∃ Q : ℂ[X], ∀ w : ℝ, 𝓕 (pg P γ) w =
      Q.eval (w : ℂ) * ((Real.exp (-π / γ * w ^ 2) : ℝ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Q₁, h₁⟩ := hp
    obtain ⟨Q₂, h₂⟩ := hq
    refine ⟨Q₁ + Q₂, fun w ↦ ?_⟩
    rw [pg_add, fourier_add_of_integrable (pg_integrable p hγ) (pg_integrable q hγ), h₁, h₂,
      eval_add, add_mul]
  | monomial n a =>
    obtain ⟨Q, hQ⟩ := fourier_pg_X_pow hγ n
    refine ⟨C a * Q, fun w ↦ ?_⟩
    rw [pg_monomial, fourier_const_mul, hQ, eval_mul, eval_C, mul_assoc]

/-- The example for `ab < 1`: `P(x) e^{-π γ x²}` satisfies both bounds when
`0 < a < γ < 1/b`. -/
private lemma pg_both_bounds (P : ℂ[X]) {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (haγ : a < γ)
    (hγb : γ < b⁻¹) :
    ∃ C : ℝ, 0 < C ∧ (∀ x : ℝ, ‖pg P γ x‖ ≤ C * Real.exp (-π * a * x ^ 2)) ∧
      (∀ w : ℝ, ‖𝓕 (pg P γ) w‖ ≤ C * Real.exp (-π * b * w ^ 2)) := by
  have hγ : 0 < γ := ha.trans haγ
  obtain ⟨M₁, hM₁, h₁⟩ := pg_bound P (γ := γ) (ε := π * (γ - a)) (by nlinarith [Real.pi_pos])
  obtain ⟨Q, hQ⟩ := fourier_pg P hγ
  have hbγ : b < 1 / γ := by
    rw [one_div]; exact (lt_inv_comm₀ hγ hb).mp hγb
  obtain ⟨M₂, hM₂, h₂⟩ := poly_growth Q (ε := π * (1 / γ - b)) (by nlinarith [Real.pi_pos])
  refine ⟨M₁ + M₂ + 1, by positivity, fun x ↦ ?_, fun w ↦ ?_⟩
  · refine (h₁ x).trans ?_
    have : -(π * γ - π * (γ - a)) * x ^ 2 = -π * a * x ^ 2 := by ring
    rw [this]
    gcongr; linarith
  · rw [hQ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc ‖Q.eval (w : ℂ)‖ * Real.exp (-π / γ * w ^ 2)
        ≤ M₂ * Real.exp (π * (1 / γ - b) * w ^ 2) * Real.exp (-π / γ * w ^ 2) := by
          gcongr; exact h₂ w
      _ = M₂ * Real.exp (-π * b * w ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (M₁ + M₂ + 1) * Real.exp (-π * b * w ^ 2) := by gcongr; linarith

private theorem hardy_part3 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * b < 1 →
      (∀ γ : ℝ, a < γ → γ < b⁻¹ → ∀ P : Polynomial ℂ,
        Measurable (fun x : ℝ ↦ P.eval (x : ℂ) * Real.exp (-π * γ * x ^ 2)) ∧
        ∃ C : ℝ, 0 < C ∧
          (∀ᵐ x : ℝ, ‖P.eval (x : ℂ) * Real.exp (-π * γ * x ^ 2)‖ ≤ C * Real.exp (-π * a * x ^ 2)) ∧
          (∀ᵐ ω, ‖𝓕 (fun x : ℝ ↦ P.eval (x : ℂ) * Real.exp (-π * γ * x ^ 2)) ω‖ ≤
            C * Real.exp (-π * b * ω ^ 2))) ∧
      ∃ g : ℕ → ℝ → ℂ,
        (∀ n, Measurable (g n) ∧ ∃ C : ℝ, 0 < C ∧
          (∀ᵐ x, ‖g n x‖ ≤ C * Real.exp (-π * a * x ^ 2)) ∧
          (∀ᵐ ω, ‖𝓕 (g n) ω‖ ≤ C * Real.exp (-π * b * ω ^ 2))) ∧
        ∀ (s : Finset ℕ) (c : ℕ → ℂ),
          (fun x ↦ ∑ i ∈ s, c i * g i x) =ᵐ[volume] 0 → ∀ i ∈ s, c i = 0) := by
  intro hab
  have hex : ∀ γ : ℝ, a < γ → γ < b⁻¹ → ∀ P : Polynomial ℂ,
      Measurable (pg P γ) ∧ ∃ C : ℝ, 0 < C ∧
        (∀ᵐ x : ℝ, ‖pg P γ x‖ ≤ C * Real.exp (-π * a * x ^ 2)) ∧
        (∀ᵐ ω, ‖𝓕 (pg P γ) ω‖ ≤ C * Real.exp (-π * b * ω ^ 2)) := by
    intro γ haγ hγb P
    obtain ⟨C, hC, h1, h2⟩ := pg_both_bounds P ha hb haγ hγb
    exact ⟨(pg_continuous P γ).measurable, C, hC, ae_of_all _ h1, ae_of_all _ h2⟩
  refine ⟨hex, ?_⟩
  have hab' : a < b⁻¹ := by rw [← one_div, lt_div_iff₀ hb]; exact hab
  set γ₀ : ℝ := (a + b⁻¹) / 2
  have h1 : a < γ₀ := by simp only [γ₀]; linarith
  have h2 : γ₀ < b⁻¹ := by simp only [γ₀]; linarith
  refine ⟨fun n ↦ pg (X ^ n) γ₀, fun n ↦ hex γ₀ h1 h2 _, ?_⟩
  intro s c hs i hi
  have hcont : Continuous (fun x : ℝ ↦ ∑ j ∈ s, c j * pg (X ^ j) γ₀ x) :=
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (pg_continuous _ _)
  have hzero := (hcont.ae_eq_iff_eq volume continuous_const).mp hs
  set Q : ℂ[X] := ∑ j ∈ s, C (c j) * X ^ j with hQ
  have hQx : ∀ x : ℝ, Q.eval (x : ℂ) = 0 := by
    intro x
    have h := congrFun hzero x
    simp only [pg, eval_pow, eval_X] at h
    have hsum : (∑ j ∈ s, c j * ((x : ℂ) ^ j * ((Real.exp (-π * γ₀ * x ^ 2) : ℝ) : ℂ))) =
        Q.eval (x : ℂ) * ((Real.exp (-π * γ₀ * x ^ 2) : ℝ) : ℂ) := by
      rw [hQ, eval_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_assoc]
    rw [hsum] at h
    have hne : ((Real.exp (-π * γ₀ * x ^ 2) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos _).ne'
    exact (mul_eq_zero.mp h).resolve_right hne
  have hQ0 : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective ofReal_injective)
    rintro _ ⟨x, rfl⟩
    exact hQx x
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff i) hQ0
  simp only [hQ, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i] at hcoeff
  · simpa using hcoeff
  · intro j _ hji; simp [Ne.symm hji]
  · intro h; exact absurd hi h

/-- **Hardy's uncertainty principle.** Use the Fourier transform
$\hat f(\omega) = \int_{\mathbb R} f(x) e^{-2\pi i x\omega}\,dx$ (Mathlib's `𝓕`) and Lebesgue
measure on $\mathbb R$, and let $a, b > 0$.

1. Let $C > 0$ and let $f : \mathbb R \to \mathbb C$ be measurable, with
   $|f(x)| \le C e^{-\pi a x^2}$ for almost every $x$ and
   $|\hat f(\omega)| \le C e^{-\pi b \omega^2}$ for almost every $\omega$. Then $f$ is
   integrable and square integrable, $\hat f$ is continuous, and
   $|\hat f(\omega)| \le C e^{-\pi b \omega^2}$ for every $\omega$. If $ab > 1$, then $f = 0$
   almost everywhere. If $ab = 1$, then there is $c \in \mathbb C$ with
   $f(x) = c\, e^{-\pi a x^2}$ for almost every $x$.
2. If $ab < 1$, then for every $\gamma$ with $a < \gamma < b^{-1}$ and every complex polynomial
   $P$, the function $x \mapsto P(x) e^{-\pi \gamma x^2}$ is measurable and satisfies both
   bounds for some constant $C > 0$. Moreover, there are measurable functions $g_0, g_1, \dots$,
   each satisfying both bounds for some constant $C > 0$ (depending on the function), such
   that no nontrivial finite linear combination of them vanishes almost everywhere. The
   measurable functions satisfying both bounds for some constant are closed under sums and
   scalar multiples (an elementary fact not stated here), so they form an infinite-dimensional
   space, also modulo equality almost everywhere, which contains every finite linear
   combination of the functions $P(x) e^{-\pi \gamma x^2}$ above.

The Bochner integral in `𝓕` is $0$ for a non-integrable integrand; this does not arise here,
since the first bound makes $f$ integrable.

Sources: G. H. Hardy, *A theorem concerning Fourier transforms*, J. London Math. Soc. s1-8
(1933), 227–231 (not read; unverified); K. Gröchenig, *Foundations of Time-Frequency
Analysis*, Birkhäuser Boston, 2001, §2.2, Theorem 2.2.2 (not read; unverified). -/
theorem hardy_uncertainty_principle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ (C : ℝ) (f : ℝ → ℂ), 0 < C → Measurable f →
      (∀ᵐ x, ‖f x‖ ≤ C * Real.exp (-π * a * x ^ 2)) →
      (∀ᵐ ω, ‖𝓕 f ω‖ ≤ C * Real.exp (-π * b * ω ^ 2)) →
        (Integrable f ∧ MemLp f 2 ∧ Continuous (𝓕 f) ∧
          ∀ ω, ‖𝓕 f ω‖ ≤ C * Real.exp (-π * b * ω ^ 2)) ∧
        (1 < a * b → f =ᵐ[volume] 0) ∧
        (a * b = 1 → ∃ c : ℂ, ∀ᵐ x, f x = c * Real.exp (-π * a * x ^ 2))) ∧
    (a * b < 1 →
      (∀ γ : ℝ, a < γ → γ < b⁻¹ → ∀ P : Polynomial ℂ,
        Measurable (fun x : ℝ ↦ P.eval (x : ℂ) * Real.exp (-π * γ * x ^ 2)) ∧
        ∃ C : ℝ, 0 < C ∧
          (∀ᵐ x : ℝ, ‖P.eval (x : ℂ) * Real.exp (-π * γ * x ^ 2)‖ ≤
            C * Real.exp (-π * a * x ^ 2)) ∧
          (∀ᵐ ω, ‖𝓕 (fun x : ℝ ↦ P.eval (x : ℂ) * Real.exp (-π * γ * x ^ 2)) ω‖ ≤
            C * Real.exp (-π * b * ω ^ 2))) ∧
      ∃ g : ℕ → ℝ → ℂ,
        (∀ n, Measurable (g n) ∧ ∃ C : ℝ, 0 < C ∧
          (∀ᵐ x, ‖g n x‖ ≤ C * Real.exp (-π * a * x ^ 2)) ∧
          (∀ᵐ ω, ‖𝓕 (g n) ω‖ ≤ C * Real.exp (-π * b * ω ^ 2))) ∧
        ∀ (s : Finset ℕ) (c : ℕ → ℂ),
          (fun x ↦ ∑ i ∈ s, c i * g i x) =ᵐ[volume] 0 → ∀ i ∈ s, c i = 0) :=
  ⟨fun C f hC hfm hf hFf ↦ hardy_parts12 ha hb C f hC hfm hf hFf, hardy_part3 ha hb⟩

end MathlibExt.Analysis.Fourier.HardyUncertainty
