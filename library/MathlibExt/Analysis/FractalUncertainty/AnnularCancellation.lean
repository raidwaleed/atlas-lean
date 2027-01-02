/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cancellation for annular weights

An inverse-square moment that is constant on the sphere determines the integral of the
second directional derivative on each line through the origin. Both differentiations can
be taken over one compact set of parameters separated from zero.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace FractalUncertainty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {a b : ℝ}

private lemma ray_mem {u : E} {t : ℝ} (hu : ‖u‖ ∈ Ioo (1 / 2 : ℝ) 2)
    (ht : ‖t • u‖ ∈ Icc a b) : t ∈ Icc (-(2 * b)) (2 * b) ∩ {r : ℝ | a / 2 ≤ |r|} := by
  rw [norm_smul, Real.norm_eq_abs] at ht
  have h₁ := mul_le_mul_of_nonneg_left hu.1.le (abs_nonneg t)
  have h₂ := mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg t)
  exact ⟨abs_le.mp (by linarith [ht.2]), by change a / 2 ≤ |t|; linarith [ht.1]⟩

private lemma ray_deriv (ha : 0 < a) (hf : ContDiff ℝ 1 f)
    (hs : tsupport f ⊆ {x | ‖x‖ ∈ Icc a b}) (θ v : E) (k : ℕ) {s : ℝ}
    (hsθ : ‖θ + s • v‖ ∈ Ioo (1 / 2 : ℝ) 2) :
    HasDerivAt (fun y : ℝ ↦ ∫ t : ℝ, f (t • (θ + y • v)) / t ^ (k + 1))
      (∫ t : ℝ, fderiv ℝ f (t • (θ + s • v)) v / t ^ k) s := by
  let K := Icc (-(2 * b)) (2 * b) ∩ {r : ℝ | a / 2 ≤ |r|}
  let U := {y : ℝ | ‖θ + y • v‖ ∈ Ioo (1 / 2 : ℝ) 2}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hU : IsOpen U := isOpen_Ioo.preimage (by fun_prop : Continuous fun y : ℝ ↦ ‖θ + y • v‖)
  have ht0 (t : ℝ) (ht : t ∈ K) : t ≠ 0 :=
    abs_pos.mp ((half_pos ha).trans_le ht.2)
  let F := fun y t : ℝ ↦ f (t • (θ + y • v)) / t ^ (k + 1)
  have hc : ContDiffOn ℝ 1 F.uncurry (U ×ˢ K) := by
    have h : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ f (p.2 • (θ + p.1 • v))) :=
      hf.comp (by fun_prop : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 • (θ + p.1 • v)))
    exact h.contDiffOn.div (contDiff_snd.pow _).contDiffOn
      fun p hp ↦ pow_ne_zero _ (ht0 p.2 hp.2)
  have hd := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F)
    (hU.mem_nhds hsθ) hK hK.measure_ne_top Subset.rfl hc).hasDerivAt
  have hi : IntegrableOn (fun t ↦ fderiv ℝ (fun y ↦ F y t) s) K :=
    (ContinuousOn.uncurry_left (f := fun y t ↦ fderiv ℝ (fun z ↦ F z t) y) s hsθ
      (hc.fderiv_left (f := F) hU (n := 0)).continuousOn).integrableOn_compact hK
  rw [ContinuousLinearMap.integral_apply hi] at hd
  have hp (t : ℝ) (ht : t ∈ K) :
      fderiv ℝ (fun y ↦ F y t) s 1 = fderiv ℝ f (t • (θ + s • v)) v / t ^ k := by
    have hline : HasDerivAt (fun y : ℝ ↦ t • (θ + y • v)) (t • v) s := by
      simpa only [one_smul] using! (((hasDerivAt_id' s).smul_const v).const_add θ).const_smul t
    have h := ((hf.differentiable_one _).hasFDerivAt.comp_hasDerivAt s hline).div_const
      (t ^ (k + 1))
    rw [show fderiv ℝ (fun y ↦ F y t) s 1 = _ from h.deriv, map_smul, smul_eq_mul, pow_succ]
    have := ht0 t ht
    field_simp
  rw [setIntegral_congr_fun hK.measurableSet hp,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at hd
  · apply hd.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hsθ] with y hy
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have hz : f (t • (θ + y • v)) = 0 := by
      by_contra hn
      exact ht (ray_mem hy (hs (subset_tsupport f hn)))
    simp only [F, hz, zero_div]
  · intro t ht
    have hn : t • (θ + s • v) ∉ tsupport f := fun h ↦ ht (ray_mem hsθ (hs h))
    simp only [fderiv_of_notMem_tsupport ℝ hn, zero_apply, zero_div]

private lemma norm_deriv (θ v : E) {s : ℝ} (hs : θ + s • v ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ ‖θ + y • v‖) (⟪θ + s • v, v⟫ / ‖θ + s • v‖) s := by
  have hline : HasDerivAt (fun y : ℝ ↦ θ + y • v) v s := by
    simpa using ((hasDerivAt_id' s).smul_const v).const_add θ
  simpa only [Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using hline.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs))

/-- Let `f` be a twice continuously differentiable real function supported where
`a ≤ ‖x‖ ≤ b`, with `a > 0`. If its inverse-square line integral in every direction `u`
is `-m * ‖u‖`, then along a unit direction `θ` the integral of the second derivative
in direction `v` is `-m` times the squared length of the part of `v` orthogonal to `θ`. -/
public theorem integral_secondDeriv_of_radialMoment (ha : 0 < a) (hf : ContDiff ℝ 2 f)
    (hs : tsupport f ⊆ {x | ‖x‖ ∈ Icc a b}) {m : ℝ}
    (hm : ∀ u : E, (∫ t : ℝ, f (t • u) / t ^ 2) = -m * ‖u‖)
    {θ : E} (hθ : ‖θ‖ = 1) (v : E) :
    (∫ t : ℝ, fderiv ℝ (fun x ↦ fderiv ℝ f x v) (t • θ) v) =
      -m * (‖v‖ ^ 2 - ⟪θ, v⟫ ^ 2) := by
  have h0 : ‖θ + (0 : ℝ) • v‖ ∈ Ioo (1 / 2 : ℝ) 2 := by simp [hθ]; norm_num
  have hf' : ContDiff ℝ 1 (fun x ↦ fderiv ℝ f x v) :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hd := ray_deriv ha hf' ((tsupport_fderiv_apply_subset ℝ v).trans hs) θ v 0 h0
  simp only [zero_smul, add_zero, pow_zero, div_one, zero_add, pow_one] at hd
  have he : ∀ᶠ y : ℝ in 𝓝 0, (∫ t : ℝ, fderiv ℝ f (t • (θ + y • v)) v / t) =
      -m * (⟪θ + y • v, v⟫ / ‖θ + y • v‖) := by
    have hc : Continuous fun y : ℝ ↦ ‖θ + y • v‖ := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h0)] with y hy
    have hn : θ + y • v ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hy.1)
    have h := ray_deriv ha (hf.of_le (by norm_num)) hs θ v 1 hy
    simp only [pow_one, hm, show 1 + 1 = (2 : ℕ) from rfl] at h
    exact h.unique ((norm_deriv θ v hn).const_mul (-m))
  have hv := (norm_deriv θ v (s := 0) (by simp [norm_ne_zero_iff.mp (hθ ▸ one_ne_zero)]))
  have hline : HasDerivAt (fun y : ℝ ↦ θ + y • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add θ
  have h := (((hline.inner ℝ (hasDerivAt_const (0 : ℝ) v)).div hv
    (by simp [hθ])).const_mul (-m)).congr_of_eventuallyEq he
  simpa [real_inner_self_eq_norm_sq, hθ, pow_two] using hd.unique h

end FractalUncertainty
