/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.FluxLimitedChemotaxisHalftime.SpatialCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Testing a spatial slice against a smoothed deficit

For positive threshold the cutoff is convex with slope in `[0,1]`. For a fixed
nonnegative profile the integrated rate of the weighted deficit has an upper
bound independent of the smoothing parameter. This estimate is on one spatial
slice and does not require a bound on the derivatives of the density.
-/

namespace FluxLimitedChemotaxis

open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Δ" => Laplacian.laplacian

/-- If `G` has derivative `G'` on the closed right half-line from `b` and both vanish
at `b`, extending both by zero to the left preserves the derivative formula
everywhere, by `HasDerivWithinAt.union` at the join. -/
public lemma flat_join_deriv {b : ℝ} {G G' : ℝ → ℝ} (hv : G b = 0) (hd : G' b = 0)
    (h : ∀ z, b ≤ z → HasDerivAt G (G' z) z) (z : ℝ) :
    HasDerivAt (fun s ↦ if s ≤ b then 0 else G s) (if z ≤ b then 0 else G' z) z := by
  rcases lt_trichotomy z b with hl | rfl | hr
  · rw [ite_eq_left hl.le]
    apply (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hl] with y hy using ite_eq_left hy.le
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := z)]
    apply HasDerivWithinAt.union
    · exact (hasDerivAt_const z (0 : ℝ)).hasDerivWithinAt.congr_of_mem
        (fun _ hy ↦ ite_eq_left hy) self_mem_Iic
    · have hz := h z le_rfl
      rw [hd] at hz
      apply hz.hasDerivWithinAt.congr_of_mem _ self_mem_Ici
      intro y hy
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hlt
      · simp [hv]
      · exact ite_eq_right hlt.not_ge
  · rw [ite_eq_right hr.not_ge]
    apply (h z hr.le).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hr] with y hy using ite_eq_right hy.not_ge

/-- Cutoff equal to zero up to `b` and to `(z - b)³ / z²` above `b`. -/
@[expose] public noncomputable def deficit (b z : ℝ) : ℝ :=
  if z ≤ b then 0 else (z - b) ^ 3 / z ^ 2

/-- Slope of the deficit cutoff for positive thresholds. -/
@[expose] public noncomputable def deficitSlope (b z : ℝ) : ℝ :=
  if z ≤ b then 0 else (z - b) ^ 2 * (z + 2 * b) / z ^ 3

private noncomputable def curvature (b z : ℝ) : ℝ :=
  if z ≤ b then 0 else 6 * b ^ 2 * (z - b) / z ^ 4

variable {b : ℝ}

/-- Derivative of the smoothed deficit for `b > 0`, including the join. -/
public lemma deficit_deriv (hb : 0 < b) (z : ℝ) :
    HasDerivAt (deficit b) (deficitSlope b z) z := by
  unfold deficit deficitSlope
  refine flat_join_deriv (G := fun s ↦ (s - b) ^ 3 / s ^ 2)
    (G' := fun s ↦ (s - b) ^ 2 * (s + 2 * b) / s ^ 3)
    (by simp) (by simp) ?_ z
  intro s hs
  have hp := hb.trans_le hs
  have hd := hasDerivAt_id' s
  convert ((hd.sub_const b).fun_pow 3).fun_div (hd.fun_pow 2) (by positivity) using 1
  norm_num
  field_simp
  ring

private lemma slope_deriv (hb : 0 < b) (z : ℝ) :
    HasDerivAt (deficitSlope b) (curvature b z) z := by
  unfold deficitSlope curvature
  refine flat_join_deriv (G := fun s ↦ (s - b) ^ 2 * (s + 2 * b) / s ^ 3)
    (G' := fun s ↦ 6 * b ^ 2 * (s - b) / s ^ 4) (by simp) (by simp) ?_ z
  intro s hs
  have hp := hb.trans_le hs
  have hd := hasDerivAt_id' s
  convert (((hd.sub_const b).fun_pow 2).fun_mul (hd.add_const (2 * b))).fun_div
    (hd.fun_pow 3) (by positivity) using 1
  norm_num
  field_simp
  ring

private lemma continuous_curvature (hb : 0 < b) : Continuous (curvature b) := by
  apply continuous_if_le continuous_id' continuous_const continuousOn_const
  · apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun z hz ↦ pow_ne_zero _ (hb.trans_le hz).ne'
  · intro x hx
    simp [hx]

/-- For positive threshold, the smoothed deficit is twice continuously differentiable. -/
public lemma deficit_smooth (hb : 0 < b) : ContDiff ℝ 2 (deficit b) :=
  scalar_contDiff_two (deficit_deriv hb) (slope_deriv hb) (continuous_curvature hb)

/-- The slope of the smoothed deficit is continuous for positive threshold. -/
public lemma continuous_deficitSlope (hb : 0 < b) : Continuous (deficitSlope b) :=
  continuous_iff_continuousAt.mpr fun z ↦ (slope_deriv hb z).continuousAt

/-- The slope of the smoothed deficit belongs to `[0,1]` for positive threshold. -/
public lemma deficitSlope_mem (hb : 0 < b) (z : ℝ) : deficitSlope b z ∈ Icc (0 : ℝ) 1 := by
  unfold deficitSlope
  split_ifs with h
  · simp
  have hz := lt_of_not_ge h
  have hp := hb.trans hz
  refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < z ^ 3)).mpr ?_⟩
  linarith only [mul_nonneg (sq_nonneg b) (show 0 ≤ 3 * z - 2 * b by linarith)]

/-- The cutoff is nonnegative and differs from the positive part by at most `3*b`
from below when `b > 0`. -/
public lemma deficit_bounds (hb : 0 < b) (z : ℝ) :
    0 ≤ deficit b z ∧ deficit b z ≤ max z 0 ∧ max z 0 ≤ deficit b z + 3 * b := by
  unfold deficit
  split_ifs with h
  · exact ⟨le_rfl, le_max_right _ _, max_le (by linarith) (by linarith)⟩
  have hz := lt_of_not_ge h
  have hp := hb.trans hz
  rw [max_eq_left hp.le]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < z ^ 2), ← pow_succ']
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity : 0 < z ^ 2)]
    linarith only [mul_nonneg (sq_nonneg b) (show 0 ≤ 3 * z - b by linarith)]

/-- For positive threshold the cutoff can increase by at most the positive part of
the increment, by `monotone_of_hasDerivAt_nonneg` for the cutoff and its complement. -/
public lemma deficit_sub_le (hb : 0 < b) (z y : ℝ) :
    deficit b z - deficit b y ≤ max (z - y) 0 := by
  rcases le_total z y with h | h
  · have hm := monotone_of_hasDerivAt_nonneg (deficit_deriv hb)
      (fun s ↦ (deficitSlope_mem hb s).1)
    exact (sub_nonpos.mpr (hm h)).trans (le_max_right _ _)
  · have hm := monotone_of_hasDerivAt_nonneg
      (fun s ↦ (hasDerivAt_id' s).sub (deficit_deriv hb s))
      (fun s ↦ sub_nonneg.mpr (deficitSlope_mem hb s).2)
    apply le_max_of_le_left
    have h' : y - deficit b y ≤ z - deficit b z := hm h
    linarith

/-- A nonnegative twice continuously differentiable planar profile with common
upper bound `N` on its values, gradient norms and absolute Laplacians on `D`. -/
public structure Profile (D : Set E) (N : ℝ) (U : E → ℝ) : Prop where
  smooth : ContDiff ℝ 2 U
  nonneg : ∀ x, 0 ≤ U x
  bound : ∀ x ∈ D, U x ≤ N ∧ ‖gradient U x‖ ≤ N ∧ |Δ U x| ≤ N

/-- A continuously differentiable planar drift and a continuous reaction coefficient.
On `D` the speed and absolute coefficient are at most `L`. The integral of
the absolute divergence on `D` is at most its real area times `L`. -/
public structure Coefficients (D : Set E) (L : ℝ) (V : E → E) (q : E → ℝ) : Prop where
  drift : ContDiff ℝ 1 V
  reaction : Continuous q
  speed : ∀ x ∈ D, ‖V x‖ ≤ L
  loss : ∀ x ∈ D, |q x| ≤ L
  trace : (∫ x in D, |divergence ℝ V x|) ≤ volume.real D * L

/-- Right side of the diffusion, transport, and reaction equation on a spatial slice. -/
@[expose] public noncomputable def densityRate (u : E → ℝ) (V : E → E) (q : E → ℝ)
    (x : E) : ℝ :=
  Δ u x - divergence ℝ (fun y ↦ u y • V y) x - q x * u x

variable {D : Set E} {N L : ℝ} {u U ζ q : E → ℝ} {V : E → E}

/-- Spatial continuity of the rate for a twice continuously differentiable density,
a continuously differentiable drift and a continuous reaction coefficient. -/
public lemma continuous_densityRate (hu : ContDiff ℝ 2 u) (hV : ContDiff ℝ 1 V)
    (hq : Continuous q) : Continuous (densityRate u V q) :=
  ((continuous_plane_laplacian hu).sub (continuous_divergence
    ((hu.of_le (by norm_num)).smul hV))).sub (hq.mul hu.continuous)

/-- For positive threshold and a twice continuously differentiable planar function,
the Laplacian plus a directional derivative of its deficit cutoff dominates the
same operator on the function times the cutoff slope, pointwise in every direction. -/
public lemma deficit_drift (hb : 0 < b) (hu : ContDiff ℝ 2 u) (x v : E) :
    deficitSlope b (u x) * (Δ u x + inner ℝ (gradient u x) v) ≤
      Δ (fun y ↦ deficit b (u y)) x + inner ℝ (gradient (fun y ↦ deficit b (u y)) x) v := by
  have hd := plane_laplacian_comp (H := deficit b) (H' := deficitSlope b)
    (H'' := curvature b) hu ((deficit_smooth hb).comp hu)
    (fun _ ↦ deficit_deriv hb _) (fun _ ↦ slope_deriv hb _) x
  have hg := HasDerivAt.comp_hasGradientAt
    (hu.differentiable (by norm_num) x).hasGradientAt (deficit_deriv hb (u x))
  rw [hd, hg.gradient, real_inner_smul_left]
  have hn : 0 ≤ curvature b (u x) := by
    unfold curvature
    split_ifs with h
    · exact le_rfl
    have hz := lt_of_not_ge h
    have hp := hb.trans hz
    positivity
  linarith only [mul_nonneg hn (sq_nonneg ‖gradient u x‖)]

private lemma integral_bound (hD : IsCompact D) (hN : 0 ≤ N)
    (hc : Coefficients D L V q) {k : E → ℝ} (hk : Continuous k) {A : ℝ}
    (h : ∀ x ∈ D, k x ≤ A + N * |divergence ℝ V x|) :
    (∫ x in D, k x) ≤ volume.real D * (A + N * L) := by
  have hi := (continuous_divergence hc.drift).abs.continuousOn.integrableOn_compact
    (μ := volume) hD
  have ha : IntegrableOn (fun _ ↦ A) D := integrableOn_const hD.measure_lt_top.ne
  apply (setIntegral_mono_on (hk.continuousOn.integrableOn_compact hD)
    (ha.add (hi.const_mul N)) hD.measurableSet h).trans
  erw [integral_add ha (hi.const_mul N), setIntegral_const, smul_eq_mul, integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left hc.trace hN]

/-- An integral bound for the absolute density rate on a compact set from the profile
and coefficient bounds, for nonnegative bounding constants. -/
public lemma integral_abs_rate (hD : IsCompact D) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (hu : Profile D N u) (hc : Coefficients D L V q) :
    (∫ x in D, |densityRate u V q x|) ≤ volume.real D * (N + (N * L + N * L) + N * L) := by
  apply integral_bound hD hN hc (continuous_densityRate hu.smooth hc.drift hc.reaction).abs
  intro x hx
  obtain ⟨hu', hg, ha⟩ := hu.bound x hx
  have hab : |u x| ≤ N := (abs_of_nonneg (hu.nonneg x)).le.trans hu'
  unfold densityRate
  rw [plane_div_smul (hu.smooth.differentiable (by norm_num) x)
    (hc.drift.differentiable one_ne_zero x)]
  calc
    _ ≤ |Δ u x| + (|u x * divergence ℝ V x| + |inner ℝ (gradient u x) (V x)|) +
        |q x * u x| := by
      apply (abs_sub _ _).trans
      gcongr
      exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ N + (N * |divergence ℝ V x| + N * L) + L * N := by
      rw [abs_mul, abs_mul]
      have hi := (abs_real_inner_le_norm (gradient u x) (V x)).trans
        (mul_le_mul hg (hc.speed x hx) (norm_nonneg _) hN)
      have hq := hc.loss x hx
      gcongr
    _ = _ := by ring

private lemma deficit_identity (hb : 0 < b) (hu : ContDiff ℝ 2 u)
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 1 V) (q : E → ℝ) (x : E) :
    let z := U - u
    let H := fun y ↦ deficit b (z y)
    let d := deficitSlope b (z x)
    d * densityRate u V q x + (Δ H x - divergence ℝ (fun y ↦ H y • V y) x) =
      curvature b (z x) * ‖gradient z x‖ ^ 2 + d * (Δ U x - inner ℝ (gradient U x) (V x)) -
        (d * u x + H x) * divergence ℝ V x - d * u x * q x := by
  have hd := hu.differentiable (by norm_num) x
  have hD := hU.differentiable (by norm_num) x
  have hv := hV.differentiable one_ne_zero x
  have hZ := hU.sub hu
  let H := fun y ↦ deficit b ((U - u) y)
  have hg : HasGradientAt H (deficitSlope b ((U - u) x) •
      (gradient U x - gradient u x)) x :=
    HasDerivAt.comp_hasGradientAt (hD.hasGradientAt.sub hd.hasGradientAt)
      (deficit_deriv hb (U x - u x))
  have hΔ := plane_laplacian_comp (f := U - u) (H := deficit b) (H' := deficitSlope b)
    (H'' := curvature b) hZ ((deficit_smooth hb).comp hZ)
    (fun _ ↦ deficit_deriv hb _) (fun _ ↦ slope_deriv hb _) x
  rw [hU.contDiffAt.laplacian_sub hu.contDiffAt] at hΔ
  have hdiv := plane_div_smul (f := H) hg.differentiableAt hv
  rw [hg.gradient, real_inner_smul_left, inner_sub_left] at hdiv
  dsimp only [densityRate]
  rw [hΔ, plane_div_smul hd hv, hdiv]
  unfold H
  ring

private lemma slope_times_density {x : E} (hb : 0 < b) (hu : 0 ≤ u x) (hU : U x ≤ N)
    (hN : 0 ≤ N) : deficitSlope b (U x - u x) * u x ≤ N := by
  by_cases h : U x - u x ≤ b
  · simpa [deficitSlope, h] using hN
  apply (mul_le_of_le_one_left hu (deficitSlope_mem hb _).2).trans
  linarith

private lemma profile_error (hb : 0 < b) (hN : 0 ≤ N) (hL : 0 ≤ L)
    (hu : ContDiff ℝ 2 u) (h₀ : ∀ x, 0 ≤ u x) (hU : Profile D N U)
    (hc : Coefficients D L V q) (x : E) (hx : x ∈ D) :
    let z := U - u
    let H := fun y ↦ deficit b (z y)
    let d := deficitSlope b (z x);
    -(d * densityRate u V q x + (Δ H x - divergence ℝ (fun y ↦ H y • V y) x)) ≤
      N + N * L + N * L + (N + N) * |divergence ℝ V x| := by
  intro z H d
  rw [deficit_identity hb hu hU.smooth hc.drift]
  obtain ⟨h1, h2, h3⟩ := hU.bound x hx
  obtain ⟨hd, hd'⟩ := deficitSlope_mem hb (z x)
  have hd0 : 0 ≤ d * u x := mul_nonneg hd (h₀ x)
  have hd1 : d * u x ≤ N := slope_times_density hb (h₀ x) h1 hN
  have hH : H x ≤ N := (deficit_bounds hb (z x)).2.1.trans
    (max_le ((sub_le_self _ (h₀ x)).trans h1) hN)
  have ht : (d * u x + H x) * divergence ℝ V x ≤ (N + N) * |divergence ℝ V x| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (add_nonneg hd0
      (deficit_bounds hb (z x)).1)).trans
      (mul_le_mul_of_nonneg_right (add_le_add hd1 hH) (abs_nonneg _))
  have hq := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc.loss x hx)) hd0).trans
    (mul_le_mul_of_nonneg_right hd1 hL)
  have hinner := (abs_real_inner_le_norm (gradient U x) (V x)).trans
    (mul_le_mul h2 (hc.speed x hx) (norm_nonneg _) hN)
  have ha : -(d * (Δ U x - inner ℝ (gradient U x) (V x))) ≤ N + N * L := by
    rw [← mul_neg]
    have h' : -(Δ U x - inner ℝ (gradient U x) (V x)) ≤ N + N * L :=
      (neg_le_abs _).trans ((abs_sub _ _).trans (add_le_add h3 hinner))
    exact (mul_le_mul_of_nonneg_left h' hd).trans (mul_le_of_le_one_left (by positivity) hd')
  have hn : 0 ≤ curvature b (z x) := by
    unfold curvature
    split_ifs with h
    · exact le_rfl
    have hz := lt_of_not_ge h
    have hp := hb.trans hz
    positivity
  linarith only [ht, hq, ha, mul_nonneg hn (sq_nonneg ‖gradient z x‖)]

/-- Per unit area allowance for the deficit rate when the profile bound is `N`
and the weight and coefficient bounds are `L`. -/
@[expose] public noncomputable def allowance (N L : ℝ) : ℝ :=
  N * L + L * (N * L) + L * (N + N * L + N * L) + L * (N + N) * L

/-- With nonnegative bounds the deficit allowance is nonnegative. -/
public lemma allowance_nonneg (hN : 0 ≤ N) (hL : 0 ≤ L) : 0 ≤ allowance N L := by
  unfold allowance
  positivity

/-- On a compact planar set let a nonnegative twice continuously differentiable density
have rate `densityRate u V q`. For a profile bounded as in `Profile D N`, a weight
bounded as in `Profile D L` vanishing outside the set, and coefficients bounded as
in `Coefficients D L`, the integrated rate of the negative weighted deficit plus
the per unit area allowance is nonnegative for every threshold `b > 0` and `N,L ≥ 0`. -/
public theorem integral_deficit_rate (hD : IsCompact D) (hb : 0 < b) (hN : 0 ≤ N)
    (hL : 0 ≤ L) (hu : ContDiff ℝ 2 u) (h₀ : ∀ x, 0 ≤ u x) (hU : Profile D N U)
    (hζ : Profile D L ζ) (hs : ∀ x ∉ D, ζ x = 0) (hc : Coefficients D L V q) :
    0 ≤ ∫ x in D, allowance N L + ζ x * (deficitSlope b (U x - u x) * densityRate u V q x) := by
  let H := fun x ↦ deficit b ((U - u) x)
  let F := fun x ↦ H x • V x
  let T := fun x ↦ H x * Δ ζ x + inner ℝ (gradient ζ x) (F x)
  let S := fun x ↦ ζ x * (Δ H x - divergence ℝ F x)
  let P := fun x ↦ ζ x * (deficitSlope b (U x - u x) * densityRate u V q x)
  have hH : ContDiff ℝ 2 H := (deficit_smooth hb).comp (hU.smooth.sub hu)
  have hF : ContDiff ℝ 1 F := (hH.of_le (by norm_num)).smul hc.drift
  have hT : Continuous T := (hH.continuous.mul (continuous_plane_laplacian hζ.smooth)).add
    ((plane_gradient hζ.smooth).continuous.inner hF.continuous)
  have hS : Continuous S := hζ.smooth.continuous.mul
    ((continuous_plane_laplacian hH).sub (continuous_divergence hF))
  have hP : Continuous P := hζ.smooth.continuous.mul
    (((continuous_deficitSlope hb).comp (hU.smooth.continuous.sub hu.continuous)).mul
      (continuous_densityRate hu hc.drift hc.reaction))
  have hi : (∫ x in D, S x) = ∫ x in D, T x := integral_transfer hD hH hζ.smooth hF hs
  have hbound : (∫ x in D, T x - S x - P x) ≤ volume.real D * allowance N L := by
    unfold allowance
    apply integral_bound hD (by positivity : 0 ≤ L * (N + N)) hc ((hT.sub hS).sub hP)
    intro x hx
    obtain ⟨hζ₁, hζ₂, hζ₃⟩ := hζ.bound x hx
    have hHx : H x ≤ N := (deficit_bounds hb ((U - u) x)).2.1.trans
      (max_le ((sub_le_self _ (h₀ x)).trans (hU.bound x hx).1) hN)
    have hp : 0 ≤ H x := (deficit_bounds hb _).1
    have hF' : ‖F x‖ ≤ N * L := by
      rw [show F x = H x • V x from rfl, norm_smul, Real.norm_of_nonneg hp]
      exact mul_le_mul hHx (hc.speed x hx) (norm_nonneg _) hN
    have ht : T x ≤ N * L + L * (N * L) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hζ₃) hp).trans
          (mul_le_mul_of_nonneg_right hHx hL)
      · exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
          (mul_le_mul hζ₂ hF' (norm_nonneg _) hL)
    have h := (mul_le_mul_of_nonneg_left
      (profile_error hb hN hL hu h₀ hU hc x hx) (hζ.nonneg x)).trans
        (mul_le_mul_of_nonneg_right hζ₁ (by positivity))
    dsimp only [Pi.sub_apply, P, S, F, H] at h ⊢
    linarith only [ht, h]
  have it := hT.continuousOn.integrableOn_compact (μ := volume) hD
  have is' := hS.continuousOn.integrableOn_compact (μ := volume) hD
  have ip := hP.continuousOn.integrableOn_compact (μ := volume) hD
  erw [integral_sub (it.sub is') ip, integral_sub it is', hi] at hbound
  erw [integral_add (integrableOn_const hD.measure_lt_top.ne) ip, setIntegral_const, smul_eq_mul]
  linarith only [hbound]

end FluxLimitedChemotaxis
