/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.FrameCalculus
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ReebFlow

import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Estimates in a chart

Near every point, the derivative of a function in an extended chart is controlled by its derivatives
along the Reeb field and a contact frame, and orbits of the Reeb flow advance at unit rate at least
in the direction of a fixed linear functional.
-/

@[expose] public section

open Bundle Filter Module Set VectorField
open scoped Manifold ContDiff Topology Bundle

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/- A function continuous at a point is bounded near it, by all large constants. -/
private theorem eventually_eventually_norm_le {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F]
    {f : X → F} {x₀ : X} (hf : ContinuousAt f x₀) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ x in 𝓝 x₀, ‖f x‖ ≤ K := by
  filter_upwards [eventually_gt_atTop ‖f x₀‖] with K hK
  exact (hf.norm.eventually_lt continuousAt_const hK).mono fun x hx ↦ hx.le

variable [IsManifold I ∞ M]

/- At every point the derivatives of `s` along `R` and along the two fields of some frame of the
atlas, whose domain contains the point, are at most `κ` in absolute value. -/
def FrameGradientBound {lam : OneForm I (M := M)} {dlam : TwoForm I (M := M)}
    (𝓕 : ContactFrameAtlas lam dlam) (R : ∀ x : M, TangentSpace I x) (s : M → ℝ) (κ : ℝ) : Prop :=
  ∀ x, ∃ i, x ∈ 𝓕.W i ∧ |along R s x| ≤ κ ∧ |along (𝓕.X₁ i) s x| ≤ κ ∧ |along (𝓕.X₂ i) s x| ≤ κ

variable [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  {lam : OneForm I (M := M)} {dlam : TwoForm I (M := M)} {R : ∀ x : M, TangentSpace I x}

/- **Gradient bound in a chart.** For every point `x₀` of a contact three-manifold there are a
neighborhood of `x₀` and a constant `C` with the following property. If the derivatives of a smooth
function `s` along the contact frames are bounded by `κ` in the sense of `FrameGradientBound`, then
on this neighborhood the derivative of `s`, read in the chart at `x₀`, has norm at most `C κ`. -/
theorem exists_chart_gradient_bound (hE : finrank ℝ E = 3) (hc : IsContactForm3 I lam dlam)
    (hR : IsReebVectorField I lam dlam R) (𝓕 : ContactFrameAtlas lam dlam) (x₀ : M) :
    ∃ C : ℝ, 0 < C ∧ ∃ N ∈ 𝓝 x₀, N ⊆ (extChartAt I x₀).source ∧
      ∀ s : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ s → ∀ κ : ℝ, FrameGradientBound 𝓕 R s κ →
        ∀ y ∈ (extChartAt I x₀).target, (extChartAt I x₀).symm y ∈ N → ∀ v : E,
          |fderiv ℝ (s ∘ (extChartAt I x₀).symm) y v| ≤ C * κ * ‖v‖ := by
  have := 𝓕.fintype
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  set e := trivializationAt E (TangentSpace I (M := M)) x₀ with he
  have hbase : e.baseSet = (chartAt H x₀).source := TangentBundle.trivializationAt_baseSet x₀
  set a : M → E →L[ℝ] ℝ := fun x ↦
    (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, lam x⟩).2 with ha
  set A : M → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x, dlam x⟩).2 with hA
  have hac : ContinuousAt a x₀ := ((contMDiffAt_section_iff x₀).1 (lam.contMDiff x₀)).continuousAt
  have hAc : ContinuousAt A x₀ := ((contMDiffAt_section_iff x₀).1 (dlam.contMDiff x₀)).continuousAt
  have h1c : ∀ i, ContinuousAt (fun x ↦ (e ⟨x, 𝓕.X₁ i x⟩).2) x₀ := fun i ↦
    ((contMDiffAt_section_iff x₀).1 ((𝓕.X₁ i).contMDiff x₀)).continuousAt
  have h2c : ∀ i, ContinuousAt (fun x ↦ (e ⟨x, 𝓕.X₂ i x⟩).2) x₀ := fun i ↦
    ((contMDiffAt_section_iff x₀).1 ((𝓕.X₂ i).contMDiff x₀)).continuousAt
  obtain ⟨K, hK1, k1, k2, k3, k4⟩ := ((eventually_ge_atTop (1 : ℝ)).and <|
    (eventually_eventually_norm_le hac).and <| (eventually_eventually_norm_le hAc).and <|
    (eventually_all.2 fun i ↦ eventually_eventually_norm_le (h1c i)).and
    (eventually_all.2 fun i ↦ eventually_eventually_norm_le (h2c i))).exists
  have hsrc : (chartAt H x₀).source ∈ 𝓝 x₀ := chart_source_mem_nhds H x₀
  refine ⟨2 * K ^ 2, by positivity, _, inter_mem hsrc (k1.and <| k2.and <|
    (eventually_all.2 k3).and (eventually_all.2 k4)), ?_, ?_⟩
  · rw [extChartAt_source]
    exact inter_subset_left
  intro s hs κ hκ y hy ⟨hyN, m1, m2, m3, m4⟩ v
  set x := (extChartAt I x₀).symm y with hx
  have hxb : x ∈ e.baseSet := by rw [hbase]; exact hyN
  have hyx : extChartAt I x₀ x = y := (extChartAt I x₀).right_inv hy
  obtain ⟨i, hi, b0, b1, b2⟩ := hκ x
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans b0
  have hT : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) y v = e.symm x v := by
    have h := TangentBundle.symmL_trivializationAt (I := I) hyN
    rw [hyx] at h
    exact (congrArg (fun L : E →L[ℝ] TangentSpace I x ↦ L v) h).symm.trans
      (Trivialization.symmL_apply _ hxb v)
  rw [fderiv_comp_extChartAt_symm hs x₀ hy, hT]
  set z : TangentSpace I x := e.symm x v with hz
  have hdec := eq_frame_combination hE hc hR (𝓕.frame i) hi z
  have hval : mvfderiv I s x z = lam x z * along R s x +
      dlam x z (𝓕.X₂ i x) / 2 * along (𝓕.X₁ i) s x +
      dlam x (𝓕.X₁ i x) z / 2 * along (𝓕.X₂ i) s x := by
    conv_lhs => rw [hdec]
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    rfl
  have c0 : |lam x z| ≤ K * ‖v‖ := by
    have h : a x v = lam x z := coord_oneForm x₀ x hxb (lam x) v
    rw [← h, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right m1 (norm_nonneg _))
  have hAb : ∀ v₁ v₂ : E, |A x v₁ v₂| ≤ K * ‖v₁‖ * ‖v₂‖ := by
    intro v₁ v₂
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
    gcongr
  have c1 : |dlam x z (𝓕.X₂ i x)| ≤ K * ‖v‖ * K := by
    have h : A x v (e ⟨x, 𝓕.X₂ i x⟩).2 = dlam x z (𝓕.X₂ i x) := by
      refine (coord_twoForm x₀ x hxb (dlam x) v _).trans ?_
      rw [← he, e.symm_apply_apply_mk hxb]
    rw [← h]
    exact (hAb _ _).trans (mul_le_mul_of_nonneg_left (m4 i) (by positivity))
  have c2 : |dlam x (𝓕.X₁ i x) z| ≤ K * K * ‖v‖ := by
    have h : A x (e ⟨x, 𝓕.X₁ i x⟩).2 v = dlam x (𝓕.X₁ i x) z := by
      refine (coord_twoForm x₀ x hxb (dlam x) _ v).trans ?_
      rw [← he, e.symm_apply_apply_mk hxb]
    rw [← h]
    exact (hAb _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (m3 i) (by positivity)) (norm_nonneg _))
  rw [hval]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_two]
  have d0 := mul_le_mul c0 b0 (abs_nonneg _) (by positivity)
  have d1 := mul_le_mul c1 b1 (abs_nonneg _) (by positivity)
  have d2 := mul_le_mul c2 b2 (abs_nonneg _) (by positivity)
  have d3 : K * ‖v‖ * κ ≤ K ^ 2 * ‖v‖ * κ := by
    have : 0 ≤ K * ‖v‖ * κ := by positivity
    nlinarith
  linarith

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
/- **Transversality in a chart.** For every point `x₀` there are a neighborhood of `x₀` and a
linear functional on the model space that is at least one on the velocities, in the chart at `x₀`,
of all integral curves of a smooth Reeb field at the times when they are in this neighborhood. -/
theorem exists_chart_functional (hR1 : ContMDiff I I.tangent ∞
      (fun x ↦ (⟨x, R x⟩ : TangentBundle I M))) (hR : IsReebVectorField I lam dlam R) (x₀ : M) :
    ∃ ℓ : E →L[ℝ] ℝ, ∃ N ∈ 𝓝 x₀, N ⊆ (extChartAt I x₀).source ∧
      ∀ γ : ℝ → M, IsMIntegralCurve γ R → ∀ t, γ t ∈ N →
        ∃ w : E, HasDerivAt (extChartAt I x₀ ∘ γ) w t ∧ 1 ≤ ℓ w := by
  set e := trivializationAt E (TangentSpace I (M := M)) x₀ with he
  have hbase : e.baseSet = (chartAt H x₀).source := TangentBundle.trivializationAt_baseSet x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  set a : E →L[ℝ] ℝ :=
    (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨x₀, lam x₀⟩).2 with ha
  have hc : ContinuousAt (fun x ↦ (e ⟨x, R x⟩).2) x₀ :=
    ((contMDiffAt_section_iff x₀).1 (hR1 x₀)).continuousAt
  have hval : ((2 : ℝ) • a) (e ⟨x₀, R x₀⟩).2 = 2 := by
    have h : a (e ⟨x₀, R x₀⟩).2 = 1 := by
      refine (coord_oneForm x₀ x₀ hx₀ (lam x₀) _).trans ?_
      rw [← he, e.symm_apply_apply_mk hx₀, (hR x₀).1]
    rw [smul_apply, h]
    norm_num
  have hev : ∀ᶠ x in 𝓝 x₀, 1 ≤ ((2 : ℝ) • a) (e ⟨x, R x⟩).2 := by
    have h1 : ContinuousAt (fun x ↦ ((2 : ℝ) • a) (e ⟨x, R x⟩).2) x₀ :=
      ((2 : ℝ) • a).continuous.continuousAt.comp hc
    have h2 : (1 : ℝ) < ((2 : ℝ) • a) (e ⟨x₀, R x₀⟩).2 := by rw [hval]; norm_num
    exact (continuousAt_const.eventually_lt h1 h2).mono fun x hx ↦ hx.le
  refine ⟨(2 : ℝ) • a, _, inter_mem (chart_source_mem_nhds H x₀) hev, ?_, ?_⟩
  · rw [extChartAt_source]
    exact inter_subset_left
  intro γ hγ t ⟨ht1, ht2⟩
  have hb : γ t ∈ e.baseSet := by rw [hbase]; exact ht1
  refine ⟨(e ⟨γ t, R (γ t)⟩).2, ?_, ht2⟩
  have h1 : HasMFDerivAt I 𝓘(ℝ, E) (extChartAt I x₀) (γ t)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ t)) :=
    (mdifferentiableAt_extChartAt ht1).hasMFDerivAt
  have h2 := h1.comp t (hγ t)
  have h3 : mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ t) (R (γ t)) = (e ⟨γ t, R (γ t)⟩).2 := by
    have h5 : (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ (γ t) (R (γ t)) =
        (e ⟨γ t, R (γ t)⟩).2 := by
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hb]
    exact (congrArg (fun L : TangentSpace I (γ t) →L[ℝ] E ↦ L (R (γ t)))
      (TangentBundle.continuousLinearMapAt_trivializationAt ht1)).symm.trans h5
  set L : ℝ →L[ℝ] E := (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ t)).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (R (γ t))) with hL
  have h4 : HasFDerivAt (extChartAt I x₀ ∘ γ) L t := hasMFDerivAt_iff_hasFDerivAt.1 h2
  have h6 : L 1 = (e ⟨γ t, R (γ t)⟩).2 := by
    rw [← h3]
    exact congrArg (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (γ t)) (one_smul ℝ (R (γ t)))
  rw [← h6]
  exact h4.hasDerivAt

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
