/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.SelectedCritical
import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleTwoSided
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Two-sided selection for the truncated action

The admissible range supplies compactness at the min-max level. Near its critical points the
fields are free, so local surgery applies even though the action need not be smooth elsewhere.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ActionData.IsAdmissibleRange

variable {U V₁ V₂ : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [MeasurableSpace U] [BorelSpace U] {𝒟 : ActionData U V₁ V₂ W} {A₀ Λ : W →L[ℂ] W}
  {β₀ r₀ ρ R γ B C M L κ₁ H : ℝ} {k : ℕ}

/- Throughout the admissible range the truncated action has a selected point which is not
on a transversely nondegenerate free orbit with index strictly less than `dim U + 2k`. -/
theorem exists_selected_two_sided (h : 𝒟.IsAdmissibleRange A₀ Λ β₀ r₀ ρ R γ B C M L κ₁ H k)
    {r κ : ℝ} (hr : r ∈ Icc r₀ ρ) (hκ : κ ∈ Icc κ₁ 1) :
    ∃ x, 𝒟.IsSelected A₀ Λ R H k r κ x ∧ ¬ (x.2 ≠ 0 ∧
      (∀ v, fderiv ℝ (fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ))) x v = 0 →
        ∃ a : ℝ, v = (0, (a * Complex.I) • x.2)) ∧
      ∀ N : Submodule ℝ (U × W), (∀ y ∈ N, y ≠ 0 →
        fderiv ℝ (fderiv ℝ (𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ))) x y y < 0) →
        finrank ℝ N + 2 ≤ finrank ℝ U + 2 * k + 1) := by
  let f := 𝒟.action (A₀ + (r : ℂ) • Λ) R (confine κ)
  let a := lowerValue β₀ r₀ ρ γ B C
  have hκ0 : κ ∈ Ioc (0 : ℝ) 1 := ⟨h.mem_κ₁.1.trans_le hκ.1, hκ.2⟩
  obtain ⟨hset, hlow, _⟩ := h.value_mem hr hκ
  have hv : a ≤ setValue H k f := hlow
  have hbd (v : U) (hv' : ‖v‖ = 1) : f (H • v, 0) < setValue H k f := by
    have hH := h.one_le_H hr
    have h₁ : ‖H • v‖ = H := by rw [norm_smul, hv', mul_one, Real.norm_of_nonneg (by linarith)]
    have h₂ : H ≤ √(1 + ‖H • v‖ ^ 2) := Real.le_sqrt_of_sq_le (by rw [h₁]; linarith)
    have h₃ : (1 - a) / κ₁ ≤ √(1 + ‖H • v‖ ^ 2) - 1 := by
      have hh : (1 - a) / κ₁ + 1 ≤ H := h.le_H
      linarith
    have h₄ : 1 - a ≤ confine κ (H • v) := by
      rw [div_le_iff₀ h.mem_κ₁.1] at h₃
      refine h₃.trans ?_
      rw [confine, mul_comm]
      exact mul_le_mul_of_nonneg_right hκ.1 (by linarith)
    unfold f
    rw [𝒟.action_zero h.pos_R]
    exact lt_of_lt_of_le (by linarith) hv
  have hL : (M / 2 - (a - 1) + 1) / κ + 1 ≤ L := by
    have h₁ : (M / 2 - (a - 1) + 1) / κ ≤ (|M| - a + 2) / κ :=
      div_le_div_of_nonneg_right (by linarith [le_abs_self M, abs_nonneg M]) hκ0.1.le
    have h₂ : (|M| - a + 2) / κ + 4 ≤ L := (h.levels_le hr hκ).2
    linarith
  have hCer : IsCeramiAt f (setValue H k f) := by
    intro y hy hy'
    have := FiniteDimensional.proper ℝ U
    have := FiniteDimensional.proper ℂ W
    have hb : ∀ᶠ n in atTop, y n ∈ closedBall (0 : U × W) (max L (max B 0 + 2 / γ + 1)) := by
      filter_upwards [hy.eventually (lt_mem_nhds (show a - 1 < setValue H k f by linarith)),
        hy'.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
      have h' := h.bounds.bound_of_near_critical h.pos_R h.pos_γ hκ0 hL hr (u := (y n).1)
        (φ := (y n).2) hn.le hn'.le
      exact mem_closedBall_zero_iff.mpr (max_le_max h'.1 h'.2)
    obtain ⟨z, -, φ, hφ, hz⟩ :=
      tendsto_subseq_of_frequently_bounded isBounded_closedBall hb.frequently
    exact ⟨z, φ, hφ, hz⟩
  have hreg := 𝒟.hasFDerivAt_action _ (h.bounds.symm r) h.pos_R (contDiff_confine κ)
  have hdiff : Differentiable ℝ f := fun x =>
    (hreg.2 x.1 x.2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  obtain ⟨x, hx, hc, hi, hn⟩ := exists_critical_setValue_two_sided hdiff hreg.1
    (fun u w z hz => 𝒟.action_smul _ R _ u w z hz) hset hbd hCer (by
      intro x hx hc
      have hu := (𝒟.bound_of_isCritical h hr hκ hx hc).1
      obtain ⟨b₁, b₂, hb, h₁, h₂, -⟩ :=
        𝒟.eqs_of_fderiv_eq_zero h.bounds h.pos_R hκ0 hr (u := x.1) (φ := x.2) hu hx
      exact (𝒟.second_derivative_action _ (contDiff_confine κ) hb h₁ h₂).1)
  exact ⟨x, (𝒟.isSelected_iff h hr hκ x).mpr ⟨hx, hc, hi⟩, hn⟩

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal.ActionData.IsAdmissibleRange
