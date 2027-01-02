/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.WeakComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded density tests

Use the reciprocal truncation scale `r`, so the functions and their slopes
approach the identity and one as `r` tends to zero. The spatial transfer for
a truncated density costs at most the truncation minus density times slope,
multiplied by the squared speed bound and the nonnegative test weight.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

/-- Truncation of a nonnegative density at reciprocal scale `r`. -/
@[expose] public noncomputable def capDensity (r z : ℝ) : ℝ := z / (1 + r * z)

/-- Density derivative of the truncation at nonnegative argument and scale. -/
@[expose] public noncomputable def capSlope (r z : ℝ) : ℝ := 1 / (1 + r * z) ^ 2

private noncomputable def bend (r z : ℝ) : ℝ := 2 * r / (1 + r * z) ^ 3

variable {r z y : ℝ}

/-- Derivative on the nonnegative half line at nonnegative reciprocal scale. -/
public lemma capDensity_deriv (hr : 0 ≤ r) (hz : 0 ≤ z) :
    HasDerivAt (capDensity r) (capSlope r z) z := by
  have hd := hasDerivAt_id' z
  have h := (hd.const_mul r).const_add 1
  unfold capDensity capSlope
  convert hd.fun_div h (by positivity) using 1
  ring

private lemma capSlope_deriv (hr : 0 ≤ r) (hz : 0 ≤ z) :
    HasDerivAt (capSlope r) (-bend r z) z := by
  have hd := ((hasDerivAt_id' z).const_mul r).const_add 1
  unfold capSlope bend
  convert (hasDerivAt_const z (1 : ℝ)).fun_div (hd.fun_pow 2) (by positivity) using 1
  norm_num
  field_simp

/-- Bounds on the truncation and slope, including domination of density times
slope by the truncation, for nonnegative density and reciprocal scale. -/
public lemma cap_bounds (hr : 0 ≤ r) (hz : 0 ≤ z) :
    0 ≤ capDensity r z ∧ capDensity r z ≤ z ∧ 0 ≤ capSlope r z ∧ capSlope r z ≤ 1 ∧
    z * capSlope r z ≤ capDensity r z := by
  have hp : 1 ≤ 1 + r * z := le_add_of_nonneg_right (by positivity)
  unfold capDensity capSlope
  refine ⟨by positivity, div_le_self hz hp, by positivity,
    div_le_self zero_le_one (one_le_pow₀ hp), ?_⟩
  field_simp
  exact le_mul_of_one_le_right hz (by rwa [mul_comm z r])

/-- A positive reciprocal scale gives a uniform upper bound on the truncation
of every nonnegative density. -/
public lemma cap_le_inv (hr : 0 < r) (hz : 0 ≤ z) : capDensity r z ≤ r⁻¹ := by
  unfold capDensity
  field_simp
  linarith

/-- One-sided Lipschitz estimate for the truncation of nonnegative values at
nonnegative reciprocal scale. -/
public lemma cap_drop (hr : 0 ≤ r) (hz : 0 ≤ z) (hy : 0 ≤ y) :
    capDensity r z - capDensity r y ≤ max (z - y) 0 := by
  have h : capDensity r z - capDensity r y = (z - y) / ((1 + r * z) * (1 + r * y)) := by
    unfold capDensity
    field_simp
    ring
  rw [h]
  have hd : 1 ≤ (1 + r * z) * (1 + r * y) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))
  exact (div_le_div_of_nonneg_right (le_max_left _ 0) (zero_le_one.trans hd)).trans
    (div_le_self (le_max_right _ _) hd)

private lemma bend_bound (hr : 0 ≤ r) (hz : 0 ≤ z) :
    bend r z * z ^ 2 / 4 ≤ capDensity r z - z * capSlope r z := by
  unfold bend capDensity capSlope
  field_simp
  linarith only [show 0 ≤ r * z ^ 2 * (1 + 2 * r * z) by positivity]

private lemma completed_square (hr : 0 ≤ r) (hz : 0 ≤ z) {v w : E} (hv : ‖v‖ ≤ y) :
    -(capDensity r z - z * capSlope r z) * y ^ 2 ≤
      bend r z * (‖w‖ ^ 2 - z * inner ℝ w v) := by
  have h : inner ℝ w v ≤ ‖w‖ * y :=
    ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have ha : -(z ^ 2 / 4) * y ^ 2 ≤ ‖w‖ ^ 2 - z * inner ℝ w v := by
    linarith only [mul_le_mul_of_nonneg_left h hz, sq_nonneg (2 * ‖w‖ - z * y)]
  have hb : 0 ≤ bend r z := by unfold bend; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left ha hb)
  linarith only [mul_le_mul_of_nonneg_right (bend_bound hr hz) (sq_nonneg y)]

variable {D : Set E} {u q W m e : E → ℝ} {V : E → E} {L : ℝ}

private lemma cap_smooth (hr : 0 ≤ r) (hu : ContDiff ℝ 2 u) (h₀ : ∀ x, 0 ≤ u x) :
    ContDiff ℝ 2 (fun x ↦ capDensity r (u x)) ∧
      ContDiff ℝ 2 (fun x ↦ capSlope r (u x)) := by
  have hd : ContDiff ℝ 2 (fun x ↦ 1 + r * u x) :=
    contDiff_const.add (contDiff_const.mul hu)
  have hp (x : E) : 1 + r * u x ≠ 0 := by have := h₀ x; positivity
  exact ⟨hu.fun_div hd hp, contDiff_const.fun_div (hd.pow 2) fun x ↦ pow_ne_zero _ (hp x)⟩

private lemma cap_identity (hr : 0 ≤ r) (hu : ContDiff ℝ 2 u) (h₀ : ∀ x, 0 ≤ u x)
    (hV : ContDiff ℝ 1 V) (q : E → ℝ) (x : E) :
    let G := fun y ↦ capDensity r (u y)
    let d := fun y ↦ capSlope r (u y)
    d x * densityRate u V q x - (Δ G x - divergence ℝ (fun y ↦ (u y * d y) • V y) x) =
      bend r (u x) * (‖gradient u x‖ ^ 2 - u x * inner ℝ (gradient u x) (V x)) -
        u x * d x * q x := by
  have hd := hu.differentiable (by norm_num) x
  have hv := hV.differentiable one_ne_zero x
  have hg := hd.hasGradientAt.mul
    (HasDerivAt.comp_hasGradientAt hd.hasGradientAt (capSlope_deriv hr (h₀ x)))
  have hΔ := plane_laplacian_comp (H := capDensity r) (H' := capSlope r)
    (H'' := fun z ↦ -bend r z) hu (cap_smooth hr hu h₀).1
    (fun y ↦ capDensity_deriv hr (h₀ y)) (fun y ↦ capSlope_deriv hr (h₀ y)) x
  have hdiv := plane_div_smul hg.differentiableAt hv
  rw [hg.gradient, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left] at hdiv
  dsimp only [densityRate]
  rw [hΔ, plane_div_smul hd hv, hdiv]
  ring

/-- Lower bound test for the integrated rate of the product of the truncated density
and a nonnegative compactly supported weight. On a compact set take a nonnegative
twice continuously differentiable density, a twice continuously differentiable weight
vanishing off the set, coefficients as in `Coefficients D L V q`, and continuous
functions `m,e`. If the displayed expression with weight rate `m` and correction `e`
is nonnegative
on the set, the formal product rate with that correction has nonnegative integral.
The reciprocal scale is nonnegative. -/
public theorem integral_cap_rate (hD : IsCompact D) (hr : 0 ≤ r)
    (hu : ContDiff ℝ 2 u) (h₀ : ∀ x, 0 ≤ u x) (hc : Coefficients D L V q)
    (hW : ContDiff ℝ 2 W) (hp : ∀ x ∈ D, 0 ≤ W x) (hs : ∀ x ∉ D, W x = 0)
    (hm : Continuous m) (he : Continuous e)
    (hadj : ∀ x ∈ D,
      0 ≤ capDensity r (u x) * (m x + Δ W x) +
        u x * capSlope r (u x) * (inner ℝ (gradient W x) (V x) - q x * W x) -
        (capDensity r (u x) - u x * capSlope r (u x)) * L ^ 2 * W x + e x) :
    0 ≤ ∫ x in D, capDensity r (u x) * m x +
      capSlope r (u x) * densityRate u V q x * W x + e x := by
  let G := fun x ↦ capDensity r (u x)
  let d := fun x ↦ capSlope r (u x)
  let F := fun x ↦ (u x * d x) • V x
  let T := fun x ↦ G x * Δ W x + inner ℝ (gradient W x) (F x)
  let S := fun x ↦ W x * (Δ G x - divergence ℝ F x)
  let k := fun x ↦ G x * m x + d x * densityRate u V q x * W x + e x
  obtain ⟨hG, hd⟩ := cap_smooth hr hu h₀
  have hF : ContDiff ℝ 1 F := ((hu.mul hd).of_le (by norm_num)).smul hc.drift
  have hT : Continuous T := (hG.continuous.mul (continuous_plane_laplacian hW)).add
    ((plane_gradient hW).continuous.inner hF.continuous)
  have hS : Continuous S := hW.continuous.mul
    ((continuous_plane_laplacian hG).sub (continuous_divergence hF))
  have hk : Continuous k := ((hG.continuous.mul hm).add
    ((hd.continuous.mul (continuous_densityRate hu hc.drift hc.reaction)).mul
      hW.continuous)).add he
  have hi : (∫ x in D, S x) = ∫ x in D, T x := integral_transfer hD hG hW hF hs
  have h : (∫ x in D, S x) ≤ ∫ x in D, k x + T x := by
    apply setIntegral_mono_on (hS.continuousOn.integrableOn_compact hD)
      ((hk.add hT).continuousOn.integrableOn_compact hD) hD.measurableSet
    intro x hx
    have hid := cap_identity hr hu h₀ hc.drift q x
    have hb := completed_square (w := gradient u x) hr (h₀ x) (hc.speed x hx)
    dsimp only [S, T, k, F, G, d, Pi.add_apply]
    rw [real_inner_smul_right]
    linarith only [hadj x hx, congrArg (fun z ↦ z * W x) hid,
      mul_le_mul_of_nonneg_right hb (hp x hx)]
  rw [hi, integral_add (hk.continuousOn.integrableOn_compact hD)
    (hT.continuousOn.integrableOn_compact hD)] at h
  exact nonneg_of_le_add_left h

/-- A weight for testing against a bounded density on a time piece `[a,b]`.
It is separately continuous with twice continuously differentiable slices supported
in `D`. On `D` it is between zero and both `M` and `M * ζ`. Its time derivative
`m` at interior times is spatially continuous and at least `-M` on `D`. -/
public structure TestWeight (D : Set E) (a b M : ℝ) (ζ : E → ℝ)
    (W m : ℝ → E → ℝ) : Prop where
  time : ∀ x, ContinuousOn (fun s ↦ W s x) (Icc a b)
  space : ∀ s ∈ Icc a b, ContDiff ℝ 2 (W s)
  support : ∀ s ∈ Icc a b, ∀ x ∉ D, W s x = 0
  bounds : ∀ s ∈ Icc a b, ∀ x ∈ D, 0 ≤ W s x ∧ W s x ≤ M ∧ W s x ≤ M * ζ x
  deriv : ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun t ↦ W t x) (m s x) s
  lower : ∀ s ∈ Ioo a b, ∀ x ∈ D, -M ≤ m s x
  continuous : ∀ s ∈ Ioo a b, Continuous (m s)

section Time

variable {a b M : ℝ} {ζ : E → ℝ} {u q W m e : ℝ → E → ℝ} {V : ℝ → E → E}
  {p p' : ℝ → ℝ}

private lemma lower_increment {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (g s) s) (hl : ∀ s ∈ Ioo a b, -M ≤ g s)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    f s - f t ≤ M * (t - s) := by
  have h := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hf
    (by rw [interior_Icc]; exact fun z hz ↦ (hd z hz).differentiableAt.differentiableWithinAt)
    (C := -M) (by
      rw [interior_Icc]
      exact fun z hz ↦ (hd z hz).deriv.symm ▸ hl z hz) s hs t ht hst
  linarith

private lemma cap_test_drop (hr : 0 < r) (hM : 0 ≤ M) (hu : Evolution D a b L u V q)
    (hw : TestWeight D a b M ζ W m) (hζ : ∀ x, 0 ≤ ζ x)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    (hp : p s ≤ p t) (x : E) (hx : x ∈ D) :
    capDensity r (u s x) * W s x + p s - (capDensity r (u t x) * W t x + p t) ≤
      (M + r⁻¹ * M) * (t - s + ζ x * max (u s x - u t x) 0) := by
  have hd := lower_increment (hw.time x) (fun z hz ↦ hw.deriv z hz x)
    (fun z hz ↦ hw.lower z hz x hx) hs ht hst
  obtain ⟨hn, _, hw'⟩ := hw.bounds s hs x hx
  have hg := hu.nonneg t ht x
  have hy := cap_drop hr.le (hu.nonneg s hs x) hg
  have h₁ := (mul_le_mul_of_nonneg_left hd (cap_bounds hr.le hg).1).trans
    (mul_le_mul_of_nonneg_right (cap_le_inv hr hg) (mul_nonneg hM (sub_nonneg.mpr hst)))
  have h₂ := (mul_le_mul_of_nonneg_right hy hn).trans
    (mul_le_mul_of_nonneg_left hw' (le_max_right _ _))
  have h₃ := mul_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) hM)
    (mul_nonneg (hζ x) (le_max_right (u s x - u t x) 0))
  linarith only [hp, h₁, h₂, h₃, mul_nonneg hM (sub_nonneg.mpr hst)]

private lemma cap_test_rate {R m W p : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hM : 0 ≤ M)
    (hm : -M ≤ m) (hw : 0 ≤ W) (hw' : W ≤ M) (hp : 0 ≤ p) :
    -(capDensity r z * m + capSlope r z * R * W + p) ≤ (M + r⁻¹ * M) * (1 + |R|) := by
  obtain ⟨hg, _, hd, hd', _⟩ := cap_bounds hr.le hz
  have h₁ := mul_le_mul_of_nonneg_left hm hg
  have h₂ := mul_le_mul_of_nonneg_right (cap_le_inv hr hz) hM
  have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs R) (mul_nonneg hd hw)
  have h₄ := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hw hd').trans hw') (abs_nonneg R)
  have h₅ : 0 ≤ r⁻¹ * M * |R| := by positivity
  linarith only [h₁, h₂, h₃, h₄, h₅, hp, hM]

private lemma integral_replace_correction (hD : IsCompact D) {f g : E → ℝ} {c : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hc : volume.real D * c = ∫ x in D, g x)
    (h : 0 ≤ ∫ x in D, f x + g x) : 0 ≤ ∫ x in D, f x + c := by
  have hi := hf.continuousOn.integrableOn_compact (μ := volume) hD
  rw [integral_add hi (hg.continuousOn.integrableOn_compact hD)] at h
  rw [integral_add hi (integrableOn_const hD.measure_lt_top.ne), setIntegral_const,
    smul_eq_mul, hc]
  exact h

/-- Comparison of truncated density integrals on a closed time interval. Assume
a compact set, a supported profile and evolution with bound `L ≥ 0`, a test weight
with bound `M ≥ 0`, and positive reciprocal scale. A continuous scalar correction
`p` has nonnegative derivative on the interior whose product with area equals the
integral of a spatially continuous error `e`. If the spatial lower bound in
`integral_cap_rate` holds there, the corrected integrals are nondecreasing. -/
public theorem cap_comparison (hD : IsCompact D) (hL : 0 ≤ L) (hM : 0 ≤ M) (hr : 0 < r)
    (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0) (hu : Evolution D a b L u V q)
    (hw : TestWeight D a b M ζ W m) (hp : ContinuousOn p (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt p (p' s) s)
    (hn : ∀ s ∈ Ioo a b, 0 ≤ p' s) (he : ∀ s ∈ Ioo a b, Continuous (e s))
    (hi : ∀ s ∈ Ioo a b, volume.real D * p' s = ∫ x in D, e s x)
    (hadj : ∀ s ∈ Ioo a b, ∀ x ∈ D,
      0 ≤ capDensity r (u s x) * (m s x + Δ (W s) x) +
        u s x * capSlope r (u s x) * (inner ℝ (gradient (W s) x) (V s x) - q s x * W s x) -
        (capDensity r (u s x) - u s x * capSlope r (u s x)) * L ^ 2 * W s x + e s x) :
    MonotoneOn (fun t ↦ ∫ x in D, capDensity r (u t x) * W t x + p t) (Icc a b) := by
  apply weighted_comparison (k := fun t x ↦ capDensity r (u t x) * W t x + p t) hD hL hζ hs hu
  have hg (t) (ht : t ∈ Icc a b) := cap_smooth hr.le (hu.space t ht) (hu.nonneg t ht)
  constructor
  · intro x
    have hc : ContinuousOn (fun t ↦ capDensity r (u t x)) (Icc a b) :=
      (hu.time x).div (continuousOn_const.add (continuousOn_const.mul (hu.time x)))
        (fun t ht ↦ by have := hu.nonneg t ht x; change 1 + r * u t x ≠ 0; positivity)
    exact (hc.mul (hw.time x)).add hp
  · exact fun t ht ↦ ((hg t ht).1.continuous.mul (hw.space t ht).continuous).add continuous_const
  · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
    refine ⟨r⁻¹ * M + B, ?_⟩
    intro t ht x hx
    apply (norm_add_le _ _).trans (add_le_add _ (hB t ht))
    obtain ⟨hp', hw', _⟩ := hw.bounds t ht x hx
    have hx' := hu.nonneg t ht x
    rw [Real.norm_of_nonneg (mul_nonneg (cap_bounds hr.le hx').1 hp')]
    exact mul_le_mul (cap_le_inv hr hx') hw' hp' (by positivity)
  · refine ⟨M + r⁻¹ * M, by positivity, ?_⟩
    intro s hs' t ht hst
    have h := lower_increment hp hd (M := 0)
      (fun z hz ↦ by simpa using hn z hz) hs' ht hst.le
    exact cap_test_drop hr hM hu hw hζ.nonneg hs' ht hst.le (by linarith : p s ≤ p t)
  refine ⟨M + r⁻¹ * M, by positivity, ?_⟩
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hc := hu.coeff t ht
  have hr' := continuous_densityRate (hu.space t ht') hc.drift hc.reaction
  have hf := ((hg t ht').1.continuous.mul (hw.continuous t ht)).add
    (((hg t ht').2.continuous.mul hr').mul (hw.space t ht').continuous)
  refine ⟨fun x ↦ capDensity r (u t x) * m t x +
    capSlope r (u t x) * densityRate (u t) (V t) (q t) x * W t x + p' t,
    ?_, hf.add continuous_const, ?_, ?_⟩
  · intro x
    have h := (capDensity_deriv hr.le (hu.nonneg t ht' x)).comp_hasDerivWithinAt t
      (hu.rate t ht x)
    simpa only [Function.comp_def, add_comm (capDensity r (u t x) * m t x)] using
      (h.fun_mul (hw.deriv t ht x).hasDerivWithinAt).fun_add (hd t ht).hasDerivWithinAt
  · exact integral_replace_correction hD hf (he t ht) (hi t ht)
      (integral_cap_rate hD hr.le (hu.space t ht') (hu.nonneg t ht') hc
        (hw.space t ht') (fun x hx ↦ (hw.bounds t ht' x hx).1) (hw.support t ht')
        (hw.continuous t ht) (he t ht) (hadj t ht))
  intro x hx
  obtain ⟨hp', hw', _⟩ := hw.bounds t ht' x hx
  exact cap_test_rate hr (hu.nonneg t ht' x) hM (hw.lower t ht x hx) hp' hw' (hn t ht)

end Time

end FluxLimitedChemotaxis
