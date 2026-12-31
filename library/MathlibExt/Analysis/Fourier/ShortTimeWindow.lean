/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.TimeFrequencyShift
import MathlibExt.Analysis.Fourier.HausdorffYoungSchwartz
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The short-time Fourier transform and change of window

The coefficient is linear in the signal and conjugate-linear in the window. We use Lebesgue
measure in both variables of phase space. For a fixed time the windowed signal is integrable,
but it need only be square-integrable at almost every time. This distinction matters when
applying Plancherel in the frequency variable. The phase-space `L²` class can be obtained
from `stft_memLp` using `MemLp.toLp`, keeping the pointwise coefficient available separately.
-/

open MeasureTheory Filter
open scoped ComplexConjugate InnerProductSpace FourierTransform

namespace TimeFrequency

noncomputable section

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "𝓥" => (volume : Measure E)
local notation "𝓟" => Measure.prod 𝓥 𝓥
local notation "L²" => Lp ℂ 2 𝓥

/-- **Short-time Fourier transform.** `stft f g x ω` is the coefficient of the signal `f`
against the window `g` translated by `x` and modulated at `ω`, with Lebesgue measure on
$\mathbb R^d$. The instance `NeZero d` records the dimension convention $d \ge 1$; the
integral itself does not need a separate positivity assumption.

Although a window is usually nonzero, the integral formula applies to every pair of `L²`
functions. We follow that formula, so the zero window gives the zero coefficient. Only the
intermediate window in the change-of-window bound must have norm one. -/
@[expose] public def stft [_hd : NeZero d] (f g : L²) (x ω : E) : ℂ :=
  ∫ t, f t * conj (g (t - x)) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ⟪t, ω⟫_ℝ)

/-- **Spectrogram.** For $d \ge 1$ (`NeZero d`), the spectrogram of `f` with window `g` is
the squared magnitude of its short-time Fourier transform. It is zero for the zero window. -/
@[expose] public def spectrogram [NeZero d] (f g : L²) (x ω : E) : ℝ := ‖stft f g x ω‖ ^ 2

private lemma conj_phase_eq (ω t : E) :
    conj (phase ω t) = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ⟪t, ω⟫_ℝ) := by
  rw [phase_eq_exp, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    real_inner_comm t ω]
  push_cast
  congr 1
  ring

private lemma inner_shift_ae (f g : L²) (x ω : E) :
    (fun t ↦ ⟪shiftLp x ω g t, f t⟫_ℂ) =ᵐ[𝓥]
      fun t ↦ f t * conj (g (t - x)) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ⟪t, ω⟫_ℝ) := by
  filter_upwards [coe_shiftLp x ω g] with t ht
  rw [RCLike.inner_apply, ht, shift_apply, map_mul, conj_phase_eq]
  ring

/-- The defining integral of the short-time Fourier transform converges absolutely at every
pair of time and frequency parameters. -/
public theorem integrable_stft_integrand (f g : L²) (x ω : E) :
    Integrable (fun t ↦ f t * conj (g (t - x)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ⟪t, ω⟫_ℝ)) 𝓥 :=
  (L2.integrable_inner (𝕜 := ℂ) (shiftLp x ω g) f).congr (inner_shift_ae f g x ω)

variable [NeZero d]

/-- The shifted window occupies the first slot because Lean's inner product is linear in its
second argument. Conjugation reverses the modulation phase, and symmetry of the real inner
product identifies the pairings of `ω` with `t` and of `t` with `ω`. -/
public theorem stft_eq_inner (f g : L²) (x ω : E) :
    stft f g x ω = ⟪shiftLp x ω g, f⟫_ℂ := by
  rw [stft, L2.inner_def]
  exact integral_congr_ae (inner_shift_ae f g x ω).symm

/-- The product of the two `L²` norms bounds the coefficient uniformly in time and frequency. -/
public theorem norm_stft_le (f g : L²) (x ω : E) : ‖stft f g x ω‖ ≤ ‖f‖ * ‖g‖ := by
  rw [stft_eq_inner, mul_comm]
  simpa only [LinearIsometryEquiv.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (shiftLp x ω g) f

/-- The short-time Fourier transform is additive in the signal. -/
public theorem stft_add_left (f h g : L²) (x ω : E) :
    stft (f + h) g x ω = stft f g x ω + stft h g x ω := by
  simp only [stft_eq_inner, inner_add_right]

/-- The short-time Fourier transform is additive in the window. -/
public theorem stft_add_right (f g h : L²) (x ω : E) :
    stft f (g + h) x ω = stft f g x ω + stft f h x ω := by
  simp only [stft_eq_inner, map_add, inner_add_left]

/-- Scaling the signal scales the coefficient by the same complex number. -/
public theorem stft_smul_left (c : ℂ) (f g : L²) (x ω : E) :
    stft (c • f) g x ω = c * stft f g x ω := by
  simp only [stft_eq_inner, inner_smul_right]

/-- Scaling the window scales the coefficient by the conjugate scalar. -/
public theorem stft_smul_right (c : ℂ) (f g : L²) (x ω : E) :
    stft f (c • g) x ω = conj c * stft f g x ω := by
  simp only [stft_eq_inner, map_smul, inner_smul_left]

/-- A zero signal has zero coefficients. -/
@[simp] public theorem stft_zero_left (g : L²) (x ω : E) : stft 0 g x ω = 0 := by
  simp [stft_eq_inner]

/-- A zero window gives zero coefficients. -/
@[simp] public theorem stft_zero_right (f : L²) (x ω : E) : stft f 0 x ω = 0 := by
  simp [stft_eq_inner]

omit [NeZero d] in
private lemma shift_origin (f : L²) : shiftLp 0 0 f = f := by
  apply Lp.ext
  filter_upwards [coe_shiftLp 0 0 f] with t ht
  simp [ht]

/-- At the origin the coefficient is the inner product with the unshifted window. -/
@[simp] public theorem stft_zero_zero (f g : L²) : stft f g 0 0 = ⟪g, f⟫_ℂ := by
  rw [stft_eq_inner, shift_origin]

omit [NeZero d] in
private lemma shift_comp (g : L²) (x ω u η : E) :
    shiftLp x ω (shiftLp u η g) = conj (phase η x) • shiftLp (x + u) (ω + η) g := by
  have hphase (t : E) : phase ω t * phase η (t - x) = conj (phase η x) * phase (ω + η) t := by
    rw [conj_phase_eq, phase_eq_exp, phase_eq_exp, phase_eq_exp, ← Complex.exp_add,
      ← Complex.exp_add, inner_add_left, inner_sub_right, real_inner_comm x η]
    congr 1
    push_cast
    ring
  apply Lp.ext
  filter_upwards [coe_shiftLp x ω (shiftLp u η g),
    (measurePreserving_sub_right 𝓥 x).quasiMeasurePreserving.ae_eq_comp (coe_shiftLp u η g),
    Lp.coeFn_smul (conj (phase η x)) (shiftLp (x + u) (ω + η) g),
    coe_shiftLp (x + u) (ω + η) g] with t ht hu hv hw
  simp only [Function.comp_apply] at hu
  rw [ht, hv, Pi.smul_apply, smul_eq_mul, hw, shift_apply, hu, shift_apply, shift_apply,
    ← mul_assoc, hphase, sub_sub, mul_assoc]

/-- Shifting the window by `(u, η)` adds that pair to the evaluation point and introduces
the positive modulation phase at `x`. -/
public theorem stft_shift_window (f g : L²) (u η x ω : E) :
    stft f (shiftLp u η g) x ω = phase η x * stft f g (x + u) (ω + η) := by
  rw [stft_eq_inner, stft_eq_inner, shift_comp, inner_smul_left, starRingEnd_self_apply]

/-- Shifting the signal by `(u, η)` translates its transform with a phase determined by the
frequency difference `ω - η`. -/
public theorem stft_shift_signal (f g : L²) (u η x ω : E) :
    stft (shiftLp u η f) g x ω = conj (phase (ω - η) u) * stft f g (x - u) (ω - η) := by
  have h := (shiftLp u η).inner_map_map (shiftLp (x - u) (ω - η) g) f
  rw [shift_comp, add_sub_cancel, add_sub_cancel, inner_smul_left, starRingEnd_self_apply] at h
  rw [stft_eq_inner, stft_eq_inner, ← h, ← mul_assoc, Complex.conj_mul', norm_phase]
  simp

/-- For a shifted signal, taking the magnitude removes the phase and leaves a translation. -/
public theorem norm_stft_shift_signal (f g : L²) (u η x ω : E) :
    ‖stft (shiftLp u η f) g x ω‖ = ‖stft f g (x - u) (ω - η)‖ := by
  rw [stft_shift_signal, norm_mul, Complex.norm_conj, norm_phase, one_mul]

/-- The spectrogram translates without a phase when the signal is shifted. -/
public theorem spectrogram_shift_signal (f g : L²) (u η x ω : E) :
    spectrogram (shiftLp u η f) g x ω = spectrogram f g (x - u) (ω - η) := by
  simp [spectrogram, stft_shift_signal]

/-- Interchanging signal and window conjugates the coefficient and reverses both coordinates,
with the phase dictated by translation before modulation. -/
public theorem stft_swap (f g : L²) (x ω : E) :
    conj (stft f g x ω) = phase ω x * stft g f (-x) (-ω) := by
  have h := stft_shift_signal g f x ω 0 0
  rw [stft_zero_zero, zero_sub, zero_sub] at h
  have he : conj (phase (-ω) x) = phase ω x := by
    rw [conj_phase_eq, phase_eq_exp, inner_neg_right, real_inner_comm x ω]
    congr 1
    push_cast
    ring
  rw [stft_eq_inner, inner_conj_symm, h, he]

/-! ## The frequency sections -/

private def windowed (f g : L²) (x t : E) : ℂ := f t * conj (g (t - x))

omit [NeZero d] in
private lemma windowed_integrable (f g : L²) (x : E) : Integrable (windowed f g x) 𝓥 :=
  (Lp.memLp f).integrable_mul ((Lp.memLp g).comp_measurePreserving
    (measurePreserving_sub_right 𝓥 x)).star

-- The change of variables (x,t) ↦ (t,t-x) separates the two squared norms.
omit [NeZero d] in
private lemma windowed_memLp (f g : L²) :
    MemLp (Function.uncurry (windowed f g)) 2 𝓟 := by
  have hm : Measurable (Function.uncurry (windowed f g)) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    have hg := (Lp.stronglyMeasurable g).measurable
    unfold Function.uncurry windowed
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have ht : MeasurePreserving (fun z : E × E ↦ (z.2, z.2 - z.1)) 𝓟 𝓟 := by
    simpa only [Function.comp_def, Prod.map_apply, id_eq, neg_sub] using
      ((MeasurePreserving.id 𝓥).prod (Measure.measurePreserving_neg 𝓥)).comp
        (measurePreserving_prod_sub_swap 𝓥 𝓥)
  have h := (Lp.memLp f).norm.integrable_sq.mul_prod (Lp.memLp g).norm.integrable_sq
  simpa only [Function.comp_def, Function.uncurry, windowed, norm_mul,
    Complex.norm_conj, mul_pow] using ht.integrable_comp_of_integrable h

omit [NeZero d] in
private lemma ae_windowed_memLp (f g : L²) : ∀ᵐ x ∂𝓥, MemLp (windowed f g x) 2 𝓥 := by
  have h := windowed_memLp f g
  filter_upwards [h.aestronglyMeasurable.prodMk_left, h.norm.integrable_sq.prod_right_ae]
    with x hm hi using (memLp_two_iff_integrable_sq_norm hm).mpr hi

private lemma stft_eq_fourier (f g : L²) (x : E) : stft f g x = 𝓕 (windowed f g x) := by
  funext ω
  rw [stft, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, mul_comm]
  unfold windowed
  push_cast
  ring_nf

-- We defer joint continuity, which requires a separate argument for the modulated shift.
/-- For `L²` signal and window in dimension `d ≥ 1`, the short-time Fourier transform is
strongly measurable jointly in time and frequency. -/
public theorem stft_measurable (f g : L²) : StronglyMeasurable (Function.uncurry (stft f g)) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  unfold Function.uncurry stft
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  fun_prop

-- On L¹ ∩ L² the integral Fourier transform agrees almost everywhere with the L² isometry.
omit [NeZero d] in
private lemma fourier_pair {F G : E → ℂ} (hF : Integrable F 𝓥) (hG : Integrable G 𝓥)
    (hF₂ : MemLp F 2 𝓥) (hG₂ : MemLp G 2 𝓥) :
    (∫ ω, 𝓕 F ω * conj (𝓕 G ω)) = ∫ t, F t * conj (G t) := by
  have ef := MathlibExt.Analysis.Fourier.HausdorffYoungSchwartzWanted.fourier_ae_eq_L2 hF hF₂
  have eg := MathlibExt.Analysis.Fourier.HausdorffYoungSchwartzWanted.fourier_ae_eq_L2 hG hG₂
  calc
    _ = ⟪𝓕 (hG₂.toLp G), 𝓕 (hF₂.toLp F)⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ef, eg] with t ht hu
      rw [RCLike.inner_apply, ht, hu]
    _ = ⟪hG₂.toLp G, hF₂.toLp F⟫_ℂ := Lp.inner_fourier_eq _ _
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hF₂.coeFn_toLp, hG₂.coeFn_toLp] with t ht hu
      rw [RCLike.inner_apply, ht, hu]

/-- The short-time Fourier transform of two square-integrable functions is square-integrable
on phase space with product Lebesgue measure. -/
public theorem stft_memLp (f g : L²) : MemLp (Function.uncurry (stft f g)) 2 𝓟 := by
  have hm := (stft_measurable f g).aestronglyMeasurable (μ := 𝓟)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (integrable_prod_iff (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_windowed_memLp f g] with x hx
    have hi := windowed_integrable f g x
    have he := MathlibExt.Analysis.Fourier.HausdorffYoungSchwartzWanted.fourier_ae_eq_L2 hi hx
    have hF := (Lp.memLp (𝓕 (hx.toLp (windowed f g x)))).ae_eq he.symm
    simpa only [Function.uncurry, stft_eq_fourier] using hF.norm.integrable_sq
  · refine (windowed_memLp f g).norm.integrable_sq.integral_prod_left.congr ?_
    filter_upwards [ae_windowed_memLp f g] with x hx
    have hi := windowed_integrable f g x
    have h := fourier_pair hi hi hx hx
    simp only [Function.uncurry, stft_eq_fourier, Real.norm_eq_abs, abs_pow, abs_norm]
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    simpa only [Complex.mul_conj', Complex.ofReal_pow] using h.symm

/-! ## Orthogonality and change of window -/

/-- **Cross-window orthogonality.** The integral of one transform times the conjugate of
another factors into the signal pairing and the conjugate window pairing. Both inner products
on the right use Lean's second-slot linearity. -/
public theorem stft_orthogonality (f₁ f₂ g₁ g₂ : L²) :
    (∫ z : E × E, stft f₁ g₁ z.1 z.2 * conj (stft f₂ g₂ z.1 z.2) ∂𝓟) =
      ⟪f₂, f₁⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  have hs : Integrable (fun z : E × E ↦ stft f₁ g₁ z.1 z.2 * conj (stft f₂ g₂ z.1 z.2)) 𝓟 :=
    (stft_memLp f₁ g₁).integrable_mul (stft_memLp f₂ g₂).star
  have hw : Integrable (fun z : E × E ↦
      windowed f₁ g₁ z.1 z.2 * conj (windowed f₂ g₂ z.1 z.2)) 𝓟 :=
    (windowed_memLp f₁ g₁).integrable_mul (windowed_memLp f₂ g₂).star
  calc
    _ = ∫ z : E × E, windowed f₁ g₁ z.1 z.2 * conj (windowed f₂ g₂ z.1 z.2) ∂𝓟 := by
      rw [integral_prod _ hs, integral_prod _ hw]
      apply integral_congr_ae
      filter_upwards [ae_windowed_memLp f₁ g₁, ae_windowed_memLp f₂ g₂] with x hx₁ hx₂
      simp only [stft_eq_fourier]
      exact fourier_pair (windowed_integrable f₁ g₁ x) (windowed_integrable f₂ g₂ x) hx₁ hx₂
    _ = ∫ t : E, (f₁ t * conj (f₂ t)) * ∫ x : E, g₂ (t - x) * conj (g₁ (t - x)) := by
      rw [integral_prod_symm _ hw]
      apply integral_congr_ae
      filter_upwards with t
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      simp only [windowed, map_mul, starRingEnd_self_apply]
      ring
    _ = _ := by
      have h (t : E) : (∫ x : E, g₂ (t - x) * conj (g₁ (t - x))) = ⟪g₁, g₂⟫_ℂ := by
        simp only [L2.inner_def, RCLike.inner_apply]
        exact integral_sub_left_eq_self (fun x ↦ g₂ x * conj (g₁ x)) 𝓥 t
      simp_rw [h]
      rw [integral_mul_const, L2.inner_def f₂ f₁]
      simp only [RCLike.inner_apply]

/-- The phase-space integral of the spectrogram is the product of the two squared norms. -/
public theorem integral_spectrogram (f g : L²) :
    (∫ z : E × E, spectrogram f g z.1 z.2 ∂𝓟) = ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [spectrogram, Complex.ofReal_pow, Complex.ofReal_mul, Complex.mul_conj',
    inner_self_eq_norm_sq_to_K] using! stft_orthogonality f f g g

/-- A unit intermediate window reconstructs each coefficient as an integral of two transforms. -/
public theorem stft_reconstruct (f g φ : L²) (hφ : ‖φ‖ = 1) (x ω : E) :
    (∫ w : E × E, stft f φ w.1 w.2 * conj (stft (shiftLp x ω g) φ w.1 w.2) ∂𝓟) =
      stft f g x ω := by
  rw [stft_orthogonality, inner_self_eq_norm_sq_to_K, hφ, stft_eq_inner]
  simp

/-- **Change of window.** For any two `L²` functions `f`, `g` and a unit `L²` window `φ`,
the convolution of the magnitudes of `stft f φ` and `stft φ g` is finite at every point of
phase space and bounds the magnitude of `stft f g` there. -/
public theorem stft_change_window (f g φ : L²) (hφ : ‖φ‖ = 1) (x ω : E) :
    let F := fun w : E × E ↦ ‖stft f φ w.1 w.2‖ * ‖stft φ g (x - w.1) (ω - w.2)‖
    Integrable F 𝓟 ∧ ‖stft f g x ω‖ ≤ ∫ w, F w ∂𝓟 := by
  intro F
  let H := fun w : E × E ↦ stft f φ w.1 w.2 * conj (stft (shiftLp x ω g) φ w.1 w.2)
  have hH : Integrable H 𝓟 :=
    (stft_memLp f φ).integrable_mul (stft_memLp (shiftLp x ω g) φ).star
  have he : F = (fun w ↦ ‖H w‖) := by
    funext w
    dsimp only [F, H]
    rw [norm_mul, Complex.norm_conj, stft_shift_signal, norm_mul, Complex.norm_conj,
      norm_phase, one_mul, ← Complex.norm_conj (stft g φ _ _), stft_swap, norm_mul,
      norm_phase, one_mul, neg_sub, neg_sub]
  rw [he]
  refine ⟨hH.norm, ?_⟩
  rw [← stft_reconstruct f g φ hφ x ω]
  exact norm_integral_le_integral_norm H

end

end TimeFrequency
