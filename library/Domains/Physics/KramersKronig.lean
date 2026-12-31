/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The Kramers–Kronig dispersion relations

The substitution `z = ω + exp w` maps the rectangle `[log ε, log S] × [0, π]` onto the closed
upper half-annulus about `ω` with radii `ε` and `S`. Cauchy's theorem on the rectangle therefore
writes the symmetric truncations of `∫ χ(x)/(x-ω) dx` through the integrals of `χ` in the angle
over two half circles. The small one tends to `π χ(ω)` by continuity and the large one to `0` by
decay, so the principal value is `iπ χ(ω)`. Its real and imaginary parts are the full-line
relations, and folding the line at `0` by crossing symmetry gives the half-line ones.
-/

open MeasureTheory Filter Topology

namespace WantedExt.Physics

/-- The integral of `χ` over the upper half circle of radius `r` about `ω`, in the angle. -/
private noncomputable def halfCircle (χ : ℂ → ℂ) (ω r : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, χ (ω + r * Complex.exp (θ * Complex.I))

private lemma halfCircle_im_nonneg (ω : ℝ) {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Icc 0 Real.pi) :
    0 ≤ ((ω : ℂ) + r * Complex.exp (θ * Complex.I)).im := by
  rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)

private lemma continuous_real {χ : ℂ → ℂ} (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im}) :
    Continuous fun x : ℝ => χ (x : ℂ) :=
  h_cont.comp_continuous Complex.continuous_ofReal fun x => by simp

/-- The substitution `u = exp x` on a ray from `ω`. -/
private lemma integral_exp_ray {χ : ℂ → ℂ} (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im})
    (ω c : ℝ) {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) :
    (∫ x in (Real.log ε)..(Real.log S), χ ((ω + c * Real.exp x : ℝ) : ℂ)) =
      ∫ u in ε..S, χ ((ω + c * u : ℝ) : ℂ) / (u : ℂ) := by
  have h := intervalIntegral.integral_deriv_smul_comp' (a := Real.log ε) (b := Real.log S)
    (f := Real.exp) (f' := Real.exp) (g := fun u : ℝ => χ ((ω + c * u : ℝ) : ℂ) / (u : ℂ))
    (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
    (ContinuousOn.div
      ((continuous_real h_cont).comp (by fun_prop : Continuous fun u : ℝ => ω + c * u)).continuousOn
      Complex.continuous_ofReal.continuousOn
      (by rintro _ ⟨x, _, rfl⟩; exact_mod_cast (Real.exp_pos x).ne'))
  rw [Real.exp_log hε, Real.exp_log hS] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hx : (Real.exp x : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos x).ne'
  simp only [Function.comp_apply, Complex.real_smul]
  rw [mul_div_cancel₀ _ hx]

/-- Cauchy's theorem on the upper half-annulus about `ω`. -/
private lemma integral_ray_sub {χ : ℂ → ℂ}
    (h_holo : DifferentiableOn ℂ χ {ω : ℂ | 0 < ω.im})
    (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im}) (ω : ℝ) {ε S : ℝ} (hε : 0 < ε) (hS : 0 < S) :
    (∫ u in ε..S, χ ((ω + u : ℝ) : ℂ) / (u : ℂ)) -
      (∫ u in ε..S, χ ((ω - u : ℝ) : ℂ) / (u : ℂ)) =
      Complex.I * (halfCircle χ ω ε - halfCircle χ ω S) := by
  have him (w : ℂ) : ((ω : ℂ) + Complex.exp w).im = Real.exp w.re * Real.sin w.im := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.exp_im]
  have key := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
    (fun w => χ (ω + Complex.exp w)) ⟨Real.log ε, 0⟩ ⟨Real.log S, Real.pi⟩
    (h_cont.comp (by fun_prop) fun w hw => by
      have h := (Complex.mem_reProdIm.1 hw).2
      rw [Set.uIcc_of_le Real.pi_pos.le] at h
      simp only [Set.mem_ofPred_eq, him]
      exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2))
    (h_holo.comp (by fun_prop) fun w hw => by
      have h := (Complex.mem_reProdIm.1 hw).2
      simp only [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at h
      simp only [Set.mem_ofPred_eq, him]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h.1 h.2))
  have hpos := integral_exp_ray h_cont ω 1 hε hS
  have hneg := integral_exp_ray h_cont ω (-1) hε hS
  simp only [one_mul] at hpos
  simp only [neg_one_mul, ← sub_eq_add_neg] at hneg
  have hcirc {r : ℝ} (hr : 0 < r) (y : ℝ) :
      Complex.exp ((Real.log r : ℂ) + y * Complex.I) = r * Complex.exp (y * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
  have h1 (x : ℝ) : (ω : ℂ) + Complex.exp (x + (0 : ℝ) * Complex.I) =
      ((ω + Real.exp x : ℝ) : ℂ) := by
    push_cast; simp
  have h2 (x : ℝ) : (ω : ℂ) + Complex.exp (x + Real.pi * Complex.I) =
      ((ω - Real.exp x : ℝ) : ℂ) := by
    rw [Complex.exp_add, Complex.exp_pi_mul_I]; push_cast; ring
  simp only [h1, h2, hcirc hε, hcirc hS, smul_eq_mul] at key
  rw [← hpos, ← hneg, halfCircle, halfCircle]
  linear_combination key

private lemma norm_halfCircle_sub_le {χ : ℂ → ℂ} (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im})
    {ω r δ : ℝ} {c : ℂ} (hr : 0 ≤ r)
    (h : ∀ θ ∈ Set.Icc 0 Real.pi, ‖χ (ω + r * Complex.exp (θ * Complex.I)) - c‖ ≤ δ) :
    ‖halfCircle χ ω r - Real.pi * c‖ ≤ δ * Real.pi := by
  have hc : IntervalIntegrable (fun θ : ℝ => χ (ω + r * Complex.exp (θ * Complex.I)))
      volume 0 Real.pi := by
    refine (h_cont.comp (by fun_prop) fun θ hθ => ?_).intervalIntegrable
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact halfCircle_im_nonneg ω hr hθ
  have hsub : halfCircle χ ω r - Real.pi * c =
      ∫ θ in (0 : ℝ)..Real.pi, (χ (ω + r * Complex.exp (θ * Complex.I)) - c) := by
    rw [intervalIntegral.integral_sub hc intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, halfCircle]
  rw [hsub]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
    (C := δ) (f := fun θ : ℝ => χ (ω + r * Complex.exp (θ * Complex.I)) - c) fun θ hθ => by
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      exact h θ ⟨hθ.1.le, hθ.2⟩
  rwa [sub_zero, abs_of_pos Real.pi_pos] at hb

private lemma norm_mul_exp {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

private lemma tendsto_halfCircle_zero {χ : ℂ → ℂ}
    (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im}) (ω : ℝ) :
    Tendsto (halfCircle χ ω) (𝓝[>] 0) (𝓝 (Real.pi * χ ω)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη, h⟩ := Metric.continuousOn_iff.1 h_cont ω (by simp) (δ / 5) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hη] with r hr
  rw [dist_eq_norm]
  have hb := norm_halfCircle_sub_le h_cont (ω := ω) (c := χ ω) (δ := δ / 5) hr.1.le
    fun θ hθ => by
      rw [← dist_eq_norm]
      refine (h _ (halfCircle_im_nonneg ω hr.1.le hθ) ?_).le
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul_exp hr.1.le]
      exact hr.2
  nlinarith [Real.pi_le_four]

private lemma tendsto_halfCircle_atTop {χ : ℂ → ℂ}
    (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im}) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (h_decay : ∀ ω : ℂ, 0 ≤ ω.im → ‖χ ω‖ ≤ C * (1 + ‖ω‖) ^ (-α)) (ω : ℝ) :
    Tendsto (halfCircle χ ω) atTop (𝓝 0) := by
  have hlim : Tendsto (fun r : ℝ => C * (r + (1 - |ω|)) ^ (-α) * Real.pi) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hα).comp
      (tendsto_atTop_add_const_right atTop (1 - |ω|) tendsto_id)).const_mul C).mul_const Real.pi
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop |ω|] with r hr
  have hr0 : 0 ≤ r := (abs_nonneg ω).trans hr
  have hb := norm_halfCircle_sub_le h_cont (ω := ω) (c := 0)
    (δ := C * (r + (1 - |ω|)) ^ (-α)) hr0 fun θ hθ => by
      rw [sub_zero]
      refine (h_decay _ (halfCircle_im_nonneg ω hr0 hθ)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      refine Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by linarith)
      have h1 := norm_sub_le ((ω : ℂ) + r * Complex.exp (θ * Complex.I)) ω
      rw [add_sub_cancel_left, norm_mul_exp hr0, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith
  simpa using hb

private lemma intervalIntegrable_div_sub {χ : ℂ → ℂ}
    (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im}) {ω a b : ℝ}
    (h : (ω < a ∧ ω < b) ∨ (a < ω ∧ b < ω)) :
    IntervalIntegrable (fun x : ℝ => χ (x : ℂ) / ((x - ω : ℝ) : ℂ)) volume a b := by
  refine (ContinuousOn.div (continuous_real h_cont).continuousOn (by fun_prop)
    fun x hx => ?_).intervalIntegrable
  rw [Complex.ofReal_ne_zero, sub_ne_zero]
  rcases Set.mem_uIcc.1 hx with hx | hx <;> rcases h with h | h
  · exact (h.1.trans_le hx.1).ne'
  · exact (hx.2.trans_lt h.2).ne
  · exact (h.2.trans_le hx.1).ne'
  · exact (hx.2.trans_lt h.1).ne

/-- A window of fixed width moving to infinity contributes nothing in the limit. -/
private lemma tendsto_tail {χ : ℂ → ℂ} {C : ℝ} (hC : ∀ x : ℝ, ‖χ (x : ℂ)‖ ≤ C) (ω : ℝ)
    {a b : ℝ → ℝ} (hab : ∀ S, |b S - a S| = |ω|)
    (hfar : ∀ S, |ω| < S → ∀ x ∈ Set.uIcc (a S) (b S), S - |ω| ≤ |x - ω|) :
    Tendsto (fun S : ℝ => ∫ x in (a S)..(b S), χ (x : ℂ) / ((x - ω : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hlim : Tendsto (fun S : ℝ => C / (S + -|ω|) * |ω|) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_atTop_add_const_right atTop (-|ω|) tendsto_id)).mul_const |ω|
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop |ω|] with S hS
  rw [← hab S]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← sub_eq_add_neg, hab S]
  exact div_le_div₀ hC0 (hC x) (sub_pos.2 hS) (hfar S hS x (Set.uIoc_subset_uIcc hx))

/-- The complex form: the principal value of `∫ χ(x)/(x-ω) dx` is `iπ χ(ω)`. -/
private lemma tendsto_complex {χ : ℂ → ℂ}
    (h_holo : DifferentiableOn ℂ χ {ω : ℂ | 0 < ω.im})
    (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im}) {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (h_decay : ∀ ω : ℂ, 0 ≤ ω.im → ‖χ ω‖ ≤ C * (1 + ‖ω‖) ^ (-α)) (ω : ℝ) :
    Tendsto (fun p : ℝ × ℝ =>
        (∫ x in (-p.2)..(ω - p.1), χ (x : ℂ) / ((x - ω : ℝ) : ℂ)) +
        (∫ x in (ω + p.1)..p.2, χ (x : ℂ) / ((x - ω : ℝ) : ℂ)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Complex.I * (Real.pi * χ ω))) := by
  have hbound (x : ℝ) : ‖χ (x : ℂ)‖ ≤ C := by
    refine (h_decay x (by simp)).trans (mul_le_of_le_one_right hC.le ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (x : ℂ)]) (by linarith)
  have hright := tendsto_tail hbound ω (a := fun S => ω + S) (b := fun S => S)
    (fun S => by rw [← abs_neg]; congr 1; ring) fun S hS x hx => by
      refine le_trans ?_ (le_abs_self _)
      rcases Set.mem_uIcc.1 hx with h | h <;>
        linarith [h.1, le_abs_self ω, neg_abs_le ω, abs_nonneg ω]
  have hleft := tendsto_tail hbound ω (a := fun S => -S) (b := fun S => ω - S)
    (fun S => by congr 1; ring) fun S hS x hx => by
      refine le_trans ?_ (neg_le_abs _)
      rcases Set.mem_uIcc.1 hx with h | h <;>
        linarith [h.2, le_abs_self ω, neg_abs_le ω, abs_nonneg ω]
  have hmain := (((tendsto_halfCircle_zero h_cont ω).comp tendsto_fst).sub
    ((tendsto_halfCircle_atTop h_cont hC hα h_decay ω).comp
      (tendsto_snd (f := 𝓝[>] (0 : ℝ))))).const_mul Complex.I
  have hsum := (hmain.add (hright.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ))))).add
    (hleft.comp (tendsto_snd (f := 𝓝[>] (0 : ℝ))))
  simp only [sub_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin (Ioi_mem_atTop |ω|)] with p hp
  obtain ⟨hε, hS⟩ : 0 < p.1 ∧ |ω| < p.2 := hp
  have hS0 : 0 < p.2 := (abs_nonneg ω).trans_lt hS
  have hω1 := le_abs_self ω
  have hω2 := neg_abs_le ω
  have hray := integral_ray_sub h_holo h_cont ω hε hS0
  have hr : (∫ u in p.1..p.2, χ ((ω + u : ℝ) : ℂ) / (u : ℂ)) =
      ∫ x in (ω + p.1)..(ω + p.2), χ (x : ℂ) / ((x - ω : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_comp_add_left
      (fun x : ℝ => χ (x : ℂ) / ((x - ω : ℝ) : ℂ))]
    simp only [add_sub_cancel_left]
  have hl : (∫ u in p.1..p.2, χ ((ω - u : ℝ) : ℂ) / (u : ℂ)) =
      -∫ x in (ω - p.2)..(ω - p.1), χ (x : ℂ) / ((x - ω : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_comp_sub_left
      (fun x : ℝ => χ (x : ℂ) / ((x - ω : ℝ) : ℂ)), ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [sub_sub_cancel_left, Complex.ofReal_neg, div_neg, neg_neg]
  have hr' := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_div_sub h_cont (ω := ω) (a := ω + p.1) (b := ω + p.2)
      (.inl ⟨by linarith, by linarith⟩))
    (intervalIntegrable_div_sub h_cont (ω := ω) (a := ω + p.2) (b := p.2)
      (.inl ⟨by linarith, by linarith⟩))
  have hl' := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_div_sub h_cont (ω := ω) (a := -p.2) (b := ω - p.2)
      (.inr ⟨by linarith, by linarith⟩))
    (intervalIntegrable_div_sub h_cont (ω := ω) (a := ω - p.2) (b := ω - p.1)
      (.inr ⟨by linarith, by linarith⟩))
  simp only [Function.comp_apply]
  rw [← hray, hr, hl, ← hr', ← hl']
  ring

/-- Applying a real-linear functional to `χ` in the complex form. -/
private lemma tendsto_functional {χ : ℂ → ℂ} (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im})
    {ω : ℝ} {z : ℂ}
    (h : Tendsto (fun p : ℝ × ℝ =>
        (∫ x in (-p.2)..(ω - p.1), χ (x : ℂ) / ((x - ω : ℝ) : ℂ)) +
        (∫ x in (ω + p.1)..p.2, χ (x : ℂ) / ((x - ω : ℝ) : ℂ)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 z))
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ (w : ℂ) (t : ℝ), L (w / (t : ℂ)) = L w / t) :
    Tendsto (fun p : ℝ × ℝ =>
        (∫ x in (-p.2)..(ω - p.1), L (χ (x : ℂ)) / (x - ω)) +
        (∫ x in (ω + p.1)..p.2, L (χ (x : ℂ)) / (x - ω)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (L z)) := by
  refine ((L.continuous.tendsto z).comp h).congr' ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin (Ioi_mem_atTop |ω|)] with p hp
  obtain ⟨hε, hS⟩ : 0 < p.1 ∧ |ω| < p.2 := hp
  have hω1 := le_abs_self ω
  have hω2 := neg_abs_le ω
  rw [Function.comp_apply, map_add,
    ← L.intervalIntegral_comp_comm (intervalIntegrable_div_sub h_cont
      (.inr ⟨by linarith, by linarith⟩)),
    ← L.intervalIntegral_comp_comm (intervalIntegrable_div_sub h_cont
      (.inl ⟨by linarith, by linarith⟩))]
  simp only [hL]

/-- Folding a principal value about `ω > 0` onto the half line, for `g` with `g(-x) = s g(x)`. -/
private lemma tendsto_fold {g : ℝ → ℝ} (hg : Continuous g) {s ω L : ℝ} (hω : 0 < ω)
    (hs : ∀ x, g (-x) = s * g x)
    (h : Tendsto (fun p : ℝ × ℝ =>
        (∫ x in (-p.2)..(ω - p.1), g x / (x - ω)) + (∫ x in (ω + p.1)..p.2, g x / (x - ω)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 L)) :
    Tendsto (fun p : ℝ × ℝ =>
        ∫ x in (Set.Icc 0 p.2 \ Set.Ioo (ω - p.1) (ω + p.1)),
          (g x / (x - ω) - s * (g x / (|x| + ω))))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 L) := by
  let k : ℝ → ℝ := fun x => s * (g x / (|x| + ω))
  have hk : Continuous k := continuous_const.mul
    (hg.div (by fun_prop) fun x => (add_pos_of_nonneg_of_pos (abs_nonneg x) hω).ne')
  have hki (a b : ℝ) : IntervalIntegrable k volume a b := hk.intervalIntegrable a b
  have hfi {a b : ℝ} (hab : a ≤ b) (h : ω < a ∨ b < ω) :
      IntervalIntegrable (fun x => g x / (x - ω)) volume a b := by
    refine (hg.continuousOn.div (by fun_prop) fun x hx => ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab] at hx
    rcases h with h | h
    · exact (sub_pos.2 (h.trans_le hx.1)).ne'
    · exact (sub_neg.2 (hx.2.trans_lt h)).ne
  -- The window about `ω` that the folded half line omits.
  have hwin : Tendsto (fun p : ℝ × ℝ => ∫ x in (ω - p.1)..(ω + p.1), k x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
    have hc : Continuous fun ε : ℝ =>
        (∫ x in (0 : ℝ)..(ω + ε), k x) - ∫ x in (0 : ℝ)..(ω - ε), k x :=
      ((intervalIntegral.continuous_primitive hki 0).comp (by fun_prop)).sub
        ((intervalIntegral.continuous_primitive hki 0).comp (by fun_prop))
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [add_zero, sub_zero, sub_self] at h0
    refine (h0.comp (tendsto_fst (g := atTop (α := ℝ)))).congr fun p => ?_
    exact intervalIntegral.integral_interval_sub_left (hki _ _) (hki _ _)
  have hsum := h.add hwin
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hω) (Ioi_mem_atTop (2 * ω))] with p hp
  obtain ⟨⟨hε, hεω⟩, hS⟩ : (0 < p.1 ∧ p.1 < ω) ∧ 2 * ω < p.2 := hp
  have hset : Set.Icc 0 p.2 \ Set.Ioo (ω - p.1) (ω + p.1) =
      Set.Icc 0 (ω - p.1) ∪ Set.Icc (ω + p.1) p.2 := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo, Set.mem_union, not_and_or, not_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
      · exact .inl ⟨h1, h3⟩
      · exact .inr ⟨h3, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, .inl h2⟩
      · exact ⟨⟨by linarith, h2⟩, .inr h1⟩
  have hdisj : Disjoint (Set.Icc 0 (ω - p.1)) (Set.Icc (ω + p.1) p.2) :=
    Set.disjoint_left.2 fun x h1 h2 => by linarith [h1.2, h2.1]
  have h1 : (0 : ℝ) ≤ ω - p.1 := by linarith
  have h2 : ω + p.1 ≤ p.2 := by linarith
  have hi1 := hfi h1 (.inr (by linarith))
  have hi2 := hfi h2 (.inl (by linarith))
  have hj1 := (intervalIntegrable_iff_integrableOn_Icc_of_le h1).1 (hi1.sub (hki _ _))
  have hj2 := (intervalIntegrable_iff_integrableOn_Icc_of_le h2).1 (hi2.sub (hki _ _))
  have hneg : (∫ x in (-p.2)..0, g x / (x - ω)) = -∫ x in (0 : ℝ)..p.2, k x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := p.2) fun x => g x / (x - ω)
    rw [neg_zero] at this
    rw [← this, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx' : -x - ω = -(x + ω) := by ring
    simp only [k, hs, abs_of_nonneg hx.1, hx', div_neg, mul_div_assoc]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hfi (a := -p.2) (b := 0) (by linarith) (.inr hω)) hi1
  have hk1 := intervalIntegral.integral_add_adjacent_intervals
    (hki 0 (ω - p.1)) (hki (ω - p.1) (ω + p.1))
  have hk2 := intervalIntegral.integral_add_adjacent_intervals
    (hki 0 (ω + p.1)) (hki (ω + p.1) p.2)
  rw [hset, setIntegral_union hdisj measurableSet_Icc hj1 hj2, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1,
    ← intervalIntegral.integral_of_le h2]
  change _ = (∫ x in (0 : ℝ)..(ω - p.1), (g x / (x - ω) - k x)) +
    ∫ x in (ω + p.1)..p.2, (g x / (x - ω) - k x)
  rw [intervalIntegral.integral_sub hi1 (hki _ _), intervalIntegral.integral_sub hi2 (hki _ _)]
  linarith

/-- Folding a principal value about `0` onto the half line, for an odd numerator. -/
private lemma tendsto_fold_zero {g : ℝ → ℝ} {L : ℝ} (hodd : ∀ x, g (-x) = -g x)
    (h : Tendsto (fun p : ℝ × ℝ =>
        (∫ x in (-p.2)..((0 : ℝ) - p.1), g x / (x - 0)) +
        (∫ x in ((0 : ℝ) + p.1)..p.2, g x / (x - 0)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 L)) :
    Tendsto (fun p : ℝ × ℝ => ∫ x in Set.Icc p.1 p.2, g x / x)
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (L / 2)) := by
  refine (h.div_const 2).congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) (Ioi_mem_atTop 1)] with p hp
  obtain ⟨⟨_, hε⟩, hS⟩ : (0 < p.1 ∧ p.1 < 1) ∧ 1 < p.2 := hp
  have hneg := intervalIntegral.integral_comp_neg (a := p.1) (b := p.2) fun x => g x / x
  simp only [hodd, neg_div_neg_eq] at hneg
  simp only [sub_zero, zero_sub, zero_add]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), ← hneg]
  ring

private lemma integrableOn_im_div {χ : ℂ → ℂ} (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im})
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (h_decay : ∀ ω : ℂ, 0 ≤ ω.im → ‖χ ω‖ ≤ C * (1 + ‖ω‖) ^ (-α)) {δ : ℝ} (hδ : 0 < δ)
    (h : IntegrableOn (fun x : ℝ => (χ (x : ℂ)).im / x) (Set.Ioo 0 δ)) :
    IntegrableOn (fun x : ℝ => (χ (x : ℂ)).im / x) (Set.Ioi 0) := by
  have hδ2 : 0 < δ / 2 := by positivity
  have hfar : IntegrableOn (fun x : ℝ => (χ (x : ℂ)).im / x) (Set.Ioi (δ / 2)) := by
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -α - 1) (by linarith) hδ2).const_mul
      C) (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · exact (Complex.continuous_im.comp (continuous_real h_cont)).continuousOn.div
        continuousOn_id fun x hx => (hδ2.trans hx).ne'
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_)
      have hx0 : 0 < x := hδ2.trans hx
      rw [norm_div, Real.norm_of_nonneg hx0.le, Real.rpow_sub_one hx0.ne', ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hx0.le
      refine ((Complex.abs_im_le_norm _).trans (h_decay x (by simp))).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC.le
      refine Real.rpow_le_rpow_of_nonpos hx0 ?_ (by linarith)
      rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
      linarith
  refine (h.union hfar).mono_set fun x hx => ?_
  rcases lt_or_ge x δ with h1 | h1
  · exact .inl ⟨hx, h1⟩
  · exact .inr (show δ / 2 < x by linarith)

/-- **Kramers–Kronig dispersion relations.** Let `χ : ℂ → ℂ` be holomorphic on the open
upper half-plane, continuous on its closure, and satisfy crossing symmetry
`χ (-conj ω) = conj (χ ω)` on the closed upper half-plane, power-law decay
`‖χ ω‖ ≤ C * (1 + ‖ω‖) ^ (-α)` there for some `C > 0` and `α > 0`, and local Hölder
continuity of its real-line restriction near every real point, with an exponent
`β ∈ (0, 1]` that may depend on the point.

Then at every real frequency `ω`, the real and imaginary parts of `χ` form a
Hilbert-transform pair: the full-line Cauchy principal-value integrals converge with
`Re χ(ω) = (1/π) P.V. ∫ Im χ(ω')/(ω'-ω) dω'` and
`Im χ(ω) = -(1/π) P.V. ∫ Re χ(ω')/(ω'-ω) dω'`, and the half-line form
`Re χ(ω) = (2/π) P.V. ∫₀^∞ ω' Im χ(ω')/(ω'²-ω²) dω'` holds. For `ω ≠ 0` the half-line
form `Im χ(ω) = -(2ω/π) P.V. ∫₀^∞ Re χ(ω')/(ω'²-ω²) dω'` also holds. Each principal
value is the joint limit as the excluded radius `ε → 0⁺` and the truncation `R → ∞`;
the half-line integrals exclude `(|ω|-ε, |ω|+ε)` from `[0, R]`, which at `ω = 0` is the
improper integral over `[ε, R]`.

In particular, in a passive medium (`Im χ(ω') ≥ 0` for `ω' > 0`), if `Im χ(ω')/ω'` is
integrable near `0`, then `χ(0) = (2/π) ∫₀^∞ Im χ(ω')/ω' dω' ≥ 0` as a real number.

Sources: University of Rochester, PHY 415 (Fall 2023), "Unit 5-6: The Kramers-Kronig Relation",
Eq. (5.6.6) (the principal value, by symmetric ε-excision) and Eqs. (5.6.8)–(5.6.9) (the two
full-line relations); MIT OpenCourseWare, 8.512 Theory of Solids II (Spring 2009), Lecture 3, §3.2,
Eqs. (3.10)–(3.11) (the two full-line relations as a principal-value pair with factor 1/π; their
signs are not credited to these notes); University of Washington, Chemistry 553 (Spring 2011),
Lecture 20, "Kramer-Kronig Relations", Eq. (20.7) (the two half-line forms). These notes do not
state the joint ε → 0⁺, R → ∞ limit, the continuity, power-law and Hölder hypotheses, or the static
sum rule. -/
public theorem kramers_kronig {χ : ℂ → ℂ}
    (h_holo : DifferentiableOn ℂ χ {ω : ℂ | 0 < ω.im})
    (h_cont : ContinuousOn χ {ω : ℂ | 0 ≤ ω.im})
    (h_cross : ∀ ω : ℂ, 0 ≤ ω.im → χ (-star ω) = star (χ ω))
    (h_decay : ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ ω : ℂ, 0 ≤ ω.im → ‖χ ω‖ ≤ C * (1 + ‖ω‖) ^ (-α))
    (h_holder : ∀ ω₀ : ℝ, ∃ β L : NNReal, ∃ δ : ℝ, 0 < β ∧ β ≤ 1 ∧ 0 < δ ∧
      HolderOnWith L β (fun x : ℝ => χ (x : ℂ)) (Set.Ioo (ω₀ - δ) (ω₀ + δ))) :
    (∀ ω : ℝ,
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          (∫ x in (-p.2)..(ω - p.1), (χ (x : ℂ)).im / (x - ω)) +
          (∫ x in (ω + p.1)..p.2, (χ (x : ℂ)).im / (x - ω)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (Real.pi * (χ (ω : ℂ)).re)) ∧
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          ∫ x in (Set.Icc 0 p.2 \ Set.Ioo (|ω| - p.1) (|ω| + p.1)),
            (x * (χ (x : ℂ)).im / (x ^ 2 - ω ^ 2)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (Real.pi / 2 * (χ (ω : ℂ)).re)) ∧
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          (∫ x in (-p.2)..(ω - p.1), (χ (x : ℂ)).re / (x - ω)) +
          (∫ x in (ω + p.1)..p.2, (χ (x : ℂ)).re / (x - ω)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (-Real.pi * (χ (ω : ℂ)).im))) ∧
    (∀ ω : ℝ, ω ≠ 0 →
      Filter.Tendsto
        (fun p : ℝ × ℝ =>
          ∫ x in (Set.Icc 0 p.2 \ Set.Ioo (|ω| - p.1) (|ω| + p.1)),
            ((χ (x : ℂ)).re / (x ^ 2 - ω ^ 2)))
        (𝓝[>] 0 ×ˢ Filter.atTop) (𝓝 (-Real.pi * (χ (ω : ℂ)).im / (2 * ω)))) ∧
    (((∀ ω' : ℝ, 0 < ω' → 0 ≤ (χ (ω' : ℂ)).im) ∧
      (∃ δ : ℝ, 0 < δ ∧
        IntegrableOn (fun x : ℝ => (χ (x : ℂ)).im / x) (Set.Ioo 0 δ))) →
      (χ 0 = ((2 / Real.pi * ∫ x in Set.Ioi (0 : ℝ), (χ (x : ℂ)).im / x : ℝ) : ℂ)) ∧
      (0 ≤ 2 / Real.pi * ∫ x in Set.Ioi (0 : ℝ), (χ (x : ℂ)).im / x)) := by
  -- The local Hölder hypothesis is not needed: continuity controls the small half circles.
  have _ := h_holder
  obtain ⟨C, α, hC, hα, h_decay⟩ := h_decay
  have hcR := continuous_real h_cont
  have hcross (x : ℝ) : χ ((-x : ℝ) : ℂ) = star (χ x) := by
    have h := h_cross x (by simp)
    simpa using h
  have him (x : ℝ) : (χ ((-x : ℝ) : ℂ)).im = -1 * (χ x).im := by rw [hcross]; simp
  have hre (x : ℝ) : (χ ((-x : ℝ) : ℂ)).re = 1 * (χ x).re := by rw [hcross]; simp
  have hgim : Continuous fun x : ℝ => (χ (x : ℂ)).im := Complex.continuous_im.comp hcR
  have hgre : Continuous fun x : ℝ => (χ (x : ℂ)).re := Complex.continuous_re.comp hcR
  have hpv (ω : ℝ) := tendsto_complex h_holo h_cont hC hα h_decay ω
  have hpvim (ω : ℝ) : Tendsto
      (fun p : ℝ × ℝ =>
        (∫ x in (-p.2)..(ω - p.1), (χ (x : ℂ)).im / (x - ω)) +
        (∫ x in (ω + p.1)..p.2, (χ (x : ℂ)).im / (x - ω)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (Real.pi * (χ (ω : ℂ)).re)) := by
    have h := tendsto_functional h_cont (hpv ω) Complex.imCLM fun w t => Complex.div_ofReal_im w t
    simpa using h
  have hpvre (ω : ℝ) : Tendsto
      (fun p : ℝ × ℝ =>
        (∫ x in (-p.2)..(ω - p.1), (χ (x : ℂ)).re / (x - ω)) +
        (∫ x in (ω + p.1)..p.2, (χ (x : ℂ)).re / (x - ω)))
      (𝓝[>] 0 ×ˢ atTop) (𝓝 (-Real.pi * (χ (ω : ℂ)).im)) := by
    have h := tendsto_functional h_cont (hpv ω) Complex.reCLM fun w t => Complex.div_ofReal_re w t
    simpa using h
  have hzero := tendsto_fold_zero (g := fun x : ℝ => (χ (x : ℂ)).im)
    (fun x => by rw [him, neg_one_mul]) (hpvim 0)
  -- On the excised half line the denominators `x ∓ |ω|` do not vanish.
  have hne {ω x : ℝ} {p : ℝ × ℝ} (hω : ω ≠ 0) (hp : 0 < p.1)
      (hx : x ∈ Set.Icc 0 p.2 \ Set.Ioo (|ω| - p.1) (|ω| + p.1)) :
      x - |ω| ≠ 0 ∧ x + |ω| ≠ 0 ∧ |x| = x ∧ x ^ 2 - ω ^ 2 = (x - |ω|) * (x + |ω|) := by
    have hω' := abs_pos.2 hω
    refine ⟨fun h => hx.2 ⟨by linarith, by linarith⟩, by linarith [hx.1.1],
      abs_of_nonneg hx.1.1, ?_⟩
    rw [← sq_abs ω]; ring
  have hmeas (ω : ℝ) (p : ℝ × ℝ) :
      MeasurableSet (Set.Icc 0 p.2 \ Set.Ioo (|ω| - p.1) (|ω| + p.1)) :=
    measurableSet_Icc.diff measurableSet_Ioo
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ atTop, 0 < p.1 :=
    tendsto_fst.eventually (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
  refine ⟨fun ω => ⟨hpvim ω, ?_, hpvre ω⟩, fun ω hω => ?_, ?_⟩
  · rcases eq_or_ne ω 0 with rfl | hω
    · have hlim : Real.pi * (χ ((0 : ℝ) : ℂ)).re / 2 = Real.pi / 2 * (χ ((0 : ℝ) : ℂ)).re := by ring
      rw [hlim] at hzero
      refine hzero.congr' ?_
      filter_upwards [hpos] with p hp
      have hset : Set.Icc 0 p.2 \ Set.Ioo (|0| - p.1) (|0| + p.1) = Set.Icc p.1 p.2 := by
        ext x
        simp only [abs_zero, zero_sub, zero_add, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo,
          not_and, not_lt]
        exact ⟨fun h => ⟨h.2 (by linarith [h.1.1]), h.1.2⟩,
          fun h => ⟨⟨hp.le.trans h.1, h.2⟩, fun _ => h.1⟩⟩
      rw [hset]
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      have hx0 : x ≠ 0 := (hp.trans_le hx.1).ne'
      field_simp
      simp
    · have h := (tendsto_fold hgim (abs_pos.2 hω) him (hpvim |ω|)).const_mul (1 / 2)
      have hval : (χ ((|ω| : ℝ) : ℂ)).re = (χ (ω : ℂ)).re := by
        rcases abs_choice ω with h | h <;> rw [h]
        rw [hre, one_mul]
      rw [hval, ← mul_assoc, one_div_mul_eq_div] at h
      refine h.congr' ?_
      filter_upwards [hpos] with p hp
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (hmeas ω p) fun x hx => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hne hω hp hx
      simp only [h3, h4]
      field_simp
      ring
  · have h := (tendsto_fold hgre (abs_pos.2 hω) hre (hpvre |ω|)).const_mul (1 / (2 * |ω|))
    have hω' : |ω| ≠ 0 := abs_ne_zero.2 hω
    have hval : 1 / (2 * |ω|) * (-Real.pi * (χ ((|ω| : ℝ) : ℂ)).im) =
        -Real.pi * (χ (ω : ℂ)).im / (2 * ω) := by
      rcases abs_choice ω with h | h <;> rw [h]
      · ring
      · rw [him]; field_simp
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [hpos] with p hp
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (hmeas ω p) fun x hx => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hne hω hp hx
    simp only [h3, h4]
    field_simp
    ring
  · rintro ⟨hpassive, δ, hδ, hint⟩
    have hint' := integrableOn_im_div h_cont hC hα h_decay hδ hint
    have hcover : AECover (volume.restrict (Set.Ioi (0 : ℝ))) (𝓝[>] (0 : ℝ) ×ˢ atTop)
        fun p : ℝ × ℝ => Set.Icc p.1 p.2 := by
      refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun x hx => ?_),
        fun _ => measurableSet_Icc⟩
      filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT hx) (Ioi_mem_atTop x)] with p hp
      exact ⟨hp.1.2.le, le_of_lt hp.2⟩
    have hlim := hcover.integral_tendsto_of_countably_generated hint'
    have hlim' : Tendsto (fun p : ℝ × ℝ => ∫ x in Set.Icc p.1 p.2, (χ (x : ℂ)).im / x)
        (𝓝[>] 0 ×ˢ atTop) (𝓝 (∫ x in Set.Ioi (0 : ℝ), (χ (x : ℂ)).im / x)) := by
      refine hlim.congr' ?_
      filter_upwards [hpos] with p hp
      rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_eq_left.2]
      exact fun x hx => hp.trans_le hx.1
    have hval := tendsto_nhds_unique hlim' hzero
    have hnonneg : 0 ≤ ∫ x in Set.Ioi (0 : ℝ), (χ (x : ℂ)).im / x :=
      setIntegral_nonneg measurableSet_Ioi fun x hx => div_nonneg (hpassive x hx) (le_of_lt hx)
    refine ⟨?_, by positivity⟩
    have him0 := him 0
    simp only [neg_zero, Complex.ofReal_zero] at him0 hval
    apply Complex.ext
    · rw [Complex.ofReal_re, hval]
      field_simp
    · rw [Complex.ofReal_im]
      linarith

end WantedExt.Physics
