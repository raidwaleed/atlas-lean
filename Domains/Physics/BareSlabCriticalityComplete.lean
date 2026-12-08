/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-! # One-group criticality of a bare slab reactor -/

open Set

namespace WantedExt.Physics

open Real

private lemma hasDerivAt_cos_mul (A k x : ℝ) :
    HasDerivAt (fun t => A * cos (k * t)) (-(A * k * sin (k * x))) x := by
  have h1 : HasDerivAt (fun t => k * t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h2 : HasDerivAt (fun t => cos (k * t)) (-sin (k * x) * k) x :=
    (Real.hasDerivAt_cos (k * x)).comp x h1
  convert h2.const_mul A using 1
  ring

private lemma hasDerivAt_sin_mul (A k x : ℝ) :
    HasDerivAt (fun t => A * sin (k * t)) (A * k * cos (k * x)) x := by
  have h1 : HasDerivAt (fun t => k * t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have h2 : HasDerivAt (fun t => sin (k * t)) (cos (k * x) * k) x :=
    (Real.hasDerivAt_sin (k * x)).comp x h1
  convert h2.const_mul A using 1
  ring

private lemma bareSlab_sufficient {a D sa kinf A : ℝ} (ha : 0 < a) (hsa : 0 < sa)
    (hcrit : kinf = 1 + D / sa * (π / a) ^ 2) (hA : 0 < A) :
    let φ : ℝ → ℝ := fun x => A * cos (π * x / a)
    ContinuousOn φ (Icc (-a / 2) (a / 2)) ∧ ContDiffOn ℝ 2 φ (Ioo (-a / 2) (a / 2)) ∧
      (∀ x ∈ Ioo (-a / 2) (a / 2),
        D * deriv (deriv φ) x - sa * φ x + kinf * sa * φ x = 0) ∧
      φ (-a / 2) = 0 ∧ φ (a / 2) = 0 ∧ (∀ x ∈ Icc (-a / 2) (a / 2), 0 ≤ φ x) ∧
      ∃ x ∈ Icc (-a / 2) (a / 2), φ x ≠ 0 := by
  intro φ
  have hφ_eq : φ = fun x => A * cos ((π / a) * x) := by
    ext x; simp only [φ]; congr 2; ring
  have hcont : ContinuousOn φ (Icc (-a / 2) (a / 2)) := by
    rw [hφ_eq]
    exact (continuous_const.mul
      (continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
  have hc2 : ContDiffOn ℝ 2 φ (Ioo (-a / 2) (a / 2)) := by
    rw [hφ_eq]
    exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffOn
  have hderiv1 : deriv φ = fun x => (-(A * (π / a))) * sin ((π / a) * x) := by
    rw [hφ_eq]
    ext x
    have h := (hasDerivAt_cos_mul A (π / a) x).deriv
    rw [h]; ring
  have hode : ∀ x ∈ Ioo (-a / 2) (a / 2),
      D * deriv (deriv φ) x - sa * φ x + kinf * sa * φ x = 0 := by
    intro x _
    have hderiv2 : deriv (deriv φ) x = -(A * (π / a) ^ 2 * cos ((π / a) * x)) := by
      rw [hderiv1]
      have h := (hasDerivAt_sin_mul (-(A * (π / a))) (π / a) x).deriv
      rw [h]; ring
    have hφx : φ x = A * cos ((π / a) * x) := by rw [hφ_eq]
    rw [hderiv2, hφx, hcrit]
    have hsa_ne : sa ≠ 0 := hsa.ne'
    field_simp
    ring
  have hleft : φ (-a / 2) = 0 := by
    simp only [φ]
    have harg : π * (-a / 2) / a = -(π / 2) := by
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
    rw [harg, cos_neg, cos_pi_div_two, mul_zero]
  have hright : φ (a / 2) = 0 := by
    simp only [φ]
    have harg : π * (a / 2) / a = π / 2 := by
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
    rw [harg, cos_pi_div_two, mul_zero]
  have hnonneg : ∀ x ∈ Icc (-a / 2) (a / 2), 0 ≤ φ x := by
    intro x hx
    simp only [φ]
    refine mul_nonneg hA.le (cos_nonneg_of_mem_Icc ?_)
    have h1 : -(π / 2) ≤ π * x / a := by
      rw [le_div_iff₀ ha]
      have := mul_le_mul_of_nonneg_left hx.1 pi_pos.le
      linarith
    have h2 : π * x / a ≤ π / 2 := by
      rw [div_le_iff₀ ha]
      have := mul_le_mul_of_nonneg_left hx.2 pi_pos.le
      linarith
    exact ⟨h1, h2⟩
  have hnonzero : ∃ x ∈ Icc (-a / 2) (a / 2), φ x ≠ 0 := by
    refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [φ, mul_zero, zero_div, cos_zero, mul_one]
    exact hA.ne'
  exact ⟨hcont, hc2, hode, hleft, hright, hnonneg, hnonzero⟩

private lemma buckling_pos_of_flux {a D sa kinf : ℝ} {φ : ℝ → ℝ} (ha : 0 < a) (hD : 0 < D)
    (hcont : ContinuousOn φ (Icc (-a / 2) (a / 2)))
    (hc2 : ContDiffOn ℝ 2 φ (Ioo (-a / 2) (a / 2)))
    (hode : ∀ x ∈ Ioo (-a / 2) (a / 2),
      D * deriv (deriv φ) x - sa * φ x + kinf * sa * φ x = 0)
    (hleft : φ (-a / 2) = 0) (hright : φ (a / 2) = 0)
    (hnonneg : ∀ x ∈ Icc (-a / 2) (a / 2), 0 ≤ φ x)
    (hnonzero : ∃ x ∈ Icc (-a / 2) (a / 2), φ x ≠ 0) :
    0 < (kinf - 1) * sa / D := by
  have hne : (Icc (-a / 2) (a / 2)).Nonempty := ⟨0, by linarith, by linarith⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hnonzero
  have hφx₁_pos : 0 < φ x₁ := lt_of_le_of_ne (hnonneg x₁ hx₁_mem) (Ne.symm hx₁_ne)
  have hφx₀_pos : 0 < φ x₀ := lt_of_lt_of_le hφx₁_pos (hx₀_max hx₁_mem)
  have hx₀_open : x₀ ∈ Ioo (-a / 2) (a / 2) := by
    refine ⟨lt_of_le_of_ne hx₀_mem.1 ?_, lt_of_le_of_ne hx₀_mem.2 ?_⟩
    · intro heq; rw [← heq, hleft] at hφx₀_pos; linarith
    · intro heq; rw [heq, hright] at hφx₀_pos; linarith
  have hderiv_x₀ : deriv φ x₀ = 0 :=
    (hx₀_max.isLocalMax (Icc_mem_nhds hx₀_open.1 hx₀_open.2)).deriv_eq_zero
  by_contra hle
  push Not at hle
  have hderiv2_nonneg : ∀ x ∈ Ioo (-a / 2) (a / 2), 0 ≤ deriv (deriv φ) x := by
    intro x hx
    have hD_ne : D ≠ 0 := hD.ne'
    have hEq : deriv (deriv φ) x = -((kinf - 1) * sa / D) * φ x := by
      have h := hode x hx
      field_simp at h ⊢
      linarith
    rw [hEq]
    exact mul_nonneg (neg_nonneg.mpr hle) (hnonneg x (Ioo_subset_Icc_self hx))
  have hc1_deriv : ContDiffOn ℝ 1 (deriv φ) (Ioo (-a / 2) (a / 2)) :=
    hc2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hmono_deriv : MonotoneOn (deriv φ) (Ioo (-a / 2) (a / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo (-a / 2) (a / 2))
      hc1_deriv.continuousOn ?_ ?_
    · rw [interior_Ioo]
      exact hc1_deriv.differentiableOn one_ne_zero
    · rw [interior_Ioo]
      exact hderiv2_nonneg
  have hderiv_nonneg_right : ∀ x ∈ Ioo x₀ (a / 2), 0 ≤ deriv φ x := by
    intro x hx
    have hx_in : x ∈ Ioo (-a / 2) (a / 2) := ⟨lt_trans hx₀_open.1 hx.1, hx.2⟩
    have := hmono_deriv hx₀_open hx_in hx.1.le
    rwa [hderiv_x₀] at this
  have hsub_Icc : Icc x₀ (a / 2) ⊆ Icc (-a / 2) (a / 2) :=
    Icc_subset_Icc hx₀_mem.1 le_rfl
  have hsub_Ioo : Ioo x₀ (a / 2) ⊆ Ioo (-a / 2) (a / 2) :=
    Ioo_subset_Ioo hx₀_open.1.le le_rfl
  have hmono_φ : MonotoneOn φ (Icc x₀ (a / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x₀ (a / 2))
      (hcont.mono hsub_Icc) ?_ ?_
    · rw [interior_Icc]
      exact (hc2.differentiableOn (by norm_num)).mono hsub_Ioo
    · rw [interior_Icc]
      exact hderiv_nonneg_right
  have hle_end : φ x₀ ≤ φ (a / 2) :=
    hmono_φ ⟨le_rfl, hx₀_open.2.le⟩ ⟨hx₀_open.2.le, le_rfl⟩ hx₀_open.2.le
  rw [hright] at hle_end
  linarith

private lemma flux_eq_trig_combo {a ω : ℝ} {φ : ℝ → ℝ} (ha : 0 < a) (hω : 0 < ω)
    (hcont : ContinuousOn φ (Icc (-a / 2) (a / 2)))
    (hc2 : ContDiffOn ℝ 2 φ (Ioo (-a / 2) (a / 2)))
    (hode : ∀ x ∈ Ioo (-a / 2) (a / 2), deriv (deriv φ) x + ω ^ 2 * φ x = 0) :
    ∃ A B : ℝ, ∀ x ∈ Icc (-a / 2) (a / 2), φ x = A * cos (ω * x) + B * sin (ω * x) := by
  let C₁ : ℝ → ℝ := fun x => φ x * cos (ω * x) - (deriv φ x / ω) * sin (ω * x)
  let C₂ : ℝ → ℝ := fun x => φ x * sin (ω * x) + (deriv φ x / ω) * cos (ω * x)
  have hω_ne : ω ≠ 0 := hω.ne'
  have hc1_deriv : ContDiffOn ℝ 1 (deriv φ) (Ioo (-a / 2) (a / 2)) :=
    hc2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hC₁_deriv : ∀ x ∈ Ioo (-a / 2) (a / 2), HasDerivAt C₁ 0 x := by
    intro x hx
    have hφ : HasDerivAt φ (deriv φ x) x :=
      ((hc2.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hdφ : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
      ((hc1_deriv.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
    have hcos : HasDerivAt (fun t => cos (ω * t)) (-(1 * ω * sin (ω * x))) x := by
      simpa [one_mul] using hasDerivAt_cos_mul 1 ω x
    have hsin : HasDerivAt (fun t => sin (ω * t)) (1 * ω * cos (ω * x)) x := by
      simpa [one_mul] using hasDerivAt_sin_mul 1 ω x
    have ht1 := hφ.mul hcos
    have ht2 := (hdφ.div_const ω).mul hsin
    convert ht1.sub ht2 using 1
    have h := hode x hx
    field_simp
    linear_combination sin (ω * x) * h
  have hC₂_deriv : ∀ x ∈ Ioo (-a / 2) (a / 2), HasDerivAt C₂ 0 x := by
    intro x hx
    have hφ : HasDerivAt φ (deriv φ x) x :=
      ((hc2.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hdφ : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
      ((hc1_deriv.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt one_ne_zero).hasDerivAt
    have hcos : HasDerivAt (fun t => cos (ω * t)) (-(1 * ω * sin (ω * x))) x := by
      simpa [one_mul] using hasDerivAt_cos_mul 1 ω x
    have hsin : HasDerivAt (fun t => sin (ω * t)) (1 * ω * cos (ω * x)) x := by
      simpa [one_mul] using hasDerivAt_sin_mul 1 ω x
    have ht1 := hφ.mul hsin
    have ht2 := (hdφ.div_const ω).mul hcos
    convert ht1.add ht2 using 1
    have h := hode x hx
    field_simp
    linear_combination -cos (ω * x) * h
  have h0_mem : (0 : ℝ) ∈ Ioo (-a / 2) (a / 2) := ⟨by linarith, by linarith⟩
  have hconst_of : ∀ {F : ℝ → ℝ}, (∀ x ∈ Ioo (-a / 2) (a / 2), HasDerivAt F 0 x) →
      ∀ x ∈ Ioo (-a / 2) (a / 2), F x = F 0 := by
    intro F hF x hx
    have hdiff : DifferentiableOn ℝ F (Ioo (-a / 2) (a / 2)) :=
      fun y hy => (hF y hy).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn F (Ioo (-a / 2) (a / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo (-a / 2) (a / 2)) hdiff.continuousOn
        (by rwa [interior_Ioo]) (fun y hy => by rw [interior_Ioo] at hy; rw [(hF y hy).deriv])
    have hanti : AntitoneOn F (Ioo (-a / 2) (a / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Ioo (-a / 2) (a / 2)) hdiff.continuousOn
        (by rwa [interior_Ioo]) (fun y hy => by rw [interior_Ioo] at hy; rw [(hF y hy).deriv])
    rcases le_total x 0 with hle | hle
    · exact le_antisymm (hmono hx h0_mem hle) (hanti hx h0_mem hle)
    · exact le_antisymm (hanti h0_mem hx hle) (hmono h0_mem hx hle)
  have hC₁_const : ∀ x ∈ Ioo (-a / 2) (a / 2), C₁ x = C₁ 0 := hconst_of hC₁_deriv
  have hC₂_const : ∀ x ∈ Ioo (-a / 2) (a / 2), C₂ x = C₂ 0 := hconst_of hC₂_deriv
  refine ⟨C₁ 0, C₂ 0, ?_⟩
  let g : ℝ → ℝ := fun x => C₁ 0 * cos (ω * x) + C₂ 0 * sin (ω * x)
  have hg_cont : ContinuousOn g (Icc (-a / 2) (a / 2)) :=
    ((continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul
        (continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
  have heq_Ioo : EqOn φ g (Ioo (-a / 2) (a / 2)) := by
    intro x hx
    simp only [g]
    rw [← hC₁_const x hx, ← hC₂_const x hx]
    simp only [C₁, C₂]
    have hsc : cos (ω * x) ^ 2 + sin (ω * x) ^ 2 = 1 := cos_sq_add_sin_sq (ω * x)
    calc φ x = φ x * (cos (ω * x) ^ 2 + sin (ω * x) ^ 2) := by rw [hsc, mul_one]
      _ = (φ x * cos (ω * x) - deriv φ x / ω * sin (ω * x)) * cos (ω * x) +
          (φ x * sin (ω * x) + deriv φ x / ω * cos (ω * x)) * sin (ω * x) := by ring
  have hne_end : (-a / 2 : ℝ) ≠ a / 2 := by linarith
  have hclos : Icc (-a / 2) (a / 2) ⊆ closure (Ioo (-a / 2) (a / 2)) := by
    rw [closure_Ioo hne_end]
  exact heq_Ioo.of_subset_closure hcont hg_cont Ioo_subset_Icc_self hclos

private lemma flux_forces_fundamental_mode {a ω A B : ℝ} {φ : ℝ → ℝ} (ha : 0 < a) (hω : 0 < ω)
    (hform : ∀ x ∈ Icc (-a / 2) (a / 2), φ x = A * cos (ω * x) + B * sin (ω * x))
    (hleft : φ (-a / 2) = 0) (hright : φ (a / 2) = 0)
    (hnonneg : ∀ x ∈ Icc (-a / 2) (a / 2), 0 ≤ φ x)
    (hnonzero : ∃ x ∈ Icc (-a / 2) (a / 2), φ x ≠ 0) :
    ω = π / a ∧ 0 < A ∧ B = 0 := by
  have hmem_l : (-a / 2 : ℝ) ∈ Icc (-a / 2) (a / 2) := ⟨le_rfl, by linarith⟩
  have hmem_r : (a / 2 : ℝ) ∈ Icc (-a / 2) (a / 2) := ⟨by linarith, le_rfl⟩
  have h_r : A * cos (ω * (a / 2)) + B * sin (ω * (a / 2)) = 0 := by
    rw [← hform (a / 2) hmem_r, hright]
  have h_l : A * cos (ω * (a / 2)) - B * sin (ω * (a / 2)) = 0 := by
    have h := hform (-a / 2) hmem_l
    rw [hleft] at h
    have h1 : ω * (-a / 2) = -(ω * (a / 2)) := by ring
    rw [h1, cos_neg, sin_neg] at h
    linarith
  have hAcos : A * cos (ω * (a / 2)) = 0 := by linarith
  have hBsin : B * sin (ω * (a / 2)) = 0 := by linarith
  have hB : B = 0 := by
    by_contra hB_ne
    have hsin0 : sin (ω * (a / 2)) = 0 := (mul_eq_zero.mp hBsin).resolve_left hB_ne
    have hθ_pos : 0 < ω * (a / 2) := mul_pos hω (half_pos ha)
    have hθ_ge_pi : π ≤ ω * (a / 2) := by
      by_contra hlt
      push Not at hlt
      exact (sin_pos_of_pos_of_lt_pi hθ_pos hlt).ne' hsin0
    have hx_le : π / (2 * ω) ≤ a / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * ω)]
      linarith
    have hx_pos : 0 < π / (2 * ω) := div_pos pi_pos (by linarith)
    have hx1_mem : π / (2 * ω) ∈ Icc (-a / 2) (a / 2) := ⟨by linarith, hx_le⟩
    have hx2_mem : -(π / (2 * ω)) ∈ Icc (-a / 2) (a / 2) := ⟨by linarith, by linarith⟩
    have hωx1 : ω * (π / (2 * ω)) = π / 2 := by
      have hω_ne : ω ≠ 0 := hω.ne'
      field_simp
    have hωx2 : ω * (-(π / (2 * ω))) = -(π / 2) := by
      have hω_ne : ω ≠ 0 := hω.ne'
      field_simp
    have hB_nonneg : 0 ≤ B := by
      have := hnonneg _ hx1_mem
      rw [hform _ hx1_mem, hωx1, cos_pi_div_two, sin_pi_div_two] at this
      linarith
    have hB_nonpos : B ≤ 0 := by
      have := hnonneg _ hx2_mem
      rw [hform _ hx2_mem, hωx2, cos_neg, cos_pi_div_two, sin_neg, sin_pi_div_two] at this
      linarith
    exact hB_ne (le_antisymm hB_nonpos hB_nonneg)
  have hA_ne : A ≠ 0 := by
    intro hA0
    obtain ⟨x, hx_mem, hx_ne⟩ := hnonzero
    rw [hform x hx_mem, hA0, hB] at hx_ne
    simp at hx_ne
  have hA_nonneg : 0 ≤ A := by
    have h0_mem : (0 : ℝ) ∈ Icc (-a / 2) (a / 2) := ⟨by linarith, by linarith⟩
    have := hnonneg 0 h0_mem
    rw [hform 0 h0_mem, mul_zero, cos_zero, sin_zero] at this
    linarith
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA_ne)
  have hcos0 : cos (ω * (a / 2)) = 0 := (mul_eq_zero.mp hAcos).resolve_left hA_ne
  have hθ_eq : ω * (a / 2) = π / 2 := by
    rcases lt_trichotomy (ω * (a / 2)) (π / 2) with hlt | heq | hgt
    · exfalso
      have hpos : 0 < cos (ω * (a / 2)) :=
        cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hω (half_pos ha), pi_pos], hlt⟩
      exact hpos.ne' hcos0
    · exact heq
    · exfalso
      by_cases hlt3 : ω * (a / 2) < 3 * π / 2
      · have hpos : 0 < cos (ω * (a / 2) - π) :=
          cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [cos_sub_pi] at hpos
        linarith
      · push Not at hlt3
        have hx_le : π / ω ≤ a / 2 := by
          rw [div_le_iff₀ hω]
          linarith [pi_pos]
        have hx_pos : 0 < π / ω := div_pos pi_pos hω
        have hx_mem : π / ω ∈ Icc (-a / 2) (a / 2) := ⟨by linarith, hx_le⟩
        have hωx : ω * (π / ω) = π := mul_div_cancel₀ π hω.ne'
        have hnn := hnonneg _ hx_mem
        rw [hform _ hx_mem, hB, hωx, cos_pi, zero_mul, add_zero] at hnn
        linarith
  have hω_eq : ω = π / a := by
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp at hθ_eq ⊢
    linarith
  exact ⟨hω_eq, hA_pos, hB⟩

/-- Consider a homogeneous slab reactor occupying `-a / 2 ≤ x ≤ a / 2`, with `a > 0`, infinite in
the other two directions, in steady one-group neutron diffusion with diffusion coefficient `D > 0`,
macroscopic absorption cross-section `Σₐ`, written `sa > 0`, and infinite-medium multiplication
factor `k∞ > 0`. A *flux* is a function `φ`, continuous on `[-a / 2, a / 2]` and twice continuously
differentiable on `(-a / 2, a / 2)`, that satisfies
`D * φ'' x - sa * φ x + kinf * sa * φ x = 0` on the open slab and the zero-flux boundary conditions
`φ (-a / 2) = φ (a / 2) = 0`, with the extrapolation distance neglected, and that is nonnegative on
the slab and not identically zero on it. With the diffusion area `L² = D / sa` and the geometric
buckling `B = π / a`:

1. a flux exists if and only if `kinf = 1 + L² * B²`, i.e. the material buckling `(kinf - 1) / L²`
   equals the geometric buckling `B²`;
2. every flux is `φ x = A * cos (π * x / a)` on the slab, for some `A > 0`;
3. if `kinf = 1 + L² * B²`, every `A > 0` gives a flux `x ↦ A * cos (π * x / a)`, so the
   amplitude, and hence the power level, is not determined by the equation.

The criticality condition is an eigenvalue identity for an idealized model; it is no statement
about operating limits or safety.

Source: M. Ragheb, [*One Group Reactor Theory*][ragheb], lecture notes for NPRE 402 / ME 405,
University of Illinois (2019), Sections 4, 5 and 7.

[ragheb]: https://mragheb.com/NPRE%20402%20ME%20405%20Nuclear%20Power%20Engineering/One%20Group%20Reactor%20Theory.pdf -/
public theorem bareSlab_criticality {a D sa kinf : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hsa : 0 < sa) (hk : 0 < kinf) :
    let IsFlux : (ℝ → ℝ) → Prop := fun φ =>
      ContinuousOn φ (Icc (-a / 2) (a / 2)) ∧ ContDiffOn ℝ 2 φ (Ioo (-a / 2) (a / 2)) ∧
        (∀ x ∈ Ioo (-a / 2) (a / 2),
          D * deriv (deriv φ) x - sa * φ x + kinf * sa * φ x = 0) ∧
        φ (-a / 2) = 0 ∧ φ (a / 2) = 0 ∧ (∀ x ∈ Icc (-a / 2) (a / 2), 0 ≤ φ x) ∧
        ∃ x ∈ Icc (-a / 2) (a / 2), φ x ≠ 0
    ((∃ φ, IsFlux φ) ↔ kinf = 1 + D / sa * (π / a) ^ 2) ∧
    (∀ φ, IsFlux φ → ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc (-a / 2) (a / 2), φ x = A * cos (π * x / a)) ∧
    (kinf = 1 + D / sa * (π / a) ^ 2 → ∀ A : ℝ, 0 < A → IsFlux (fun x => A * cos (π * x / a))) := by
  have _ := hk
  intro IsFlux
  have hmain : ∀ φ, IsFlux φ →
      kinf = 1 + D / sa * (π / a) ^ 2 ∧
      ∃ A : ℝ, 0 < A ∧ ∀ x ∈ Icc (-a / 2) (a / 2), φ x = A * cos (π * x / a) := by
    intro φ ⟨hcont, hc2, hode, hleft, hright, hnonneg, hnonzero⟩
    have hlam_pos : 0 < (kinf - 1) * sa / D :=
      buckling_pos_of_flux ha hD hcont hc2 hode hleft hright hnonneg hnonzero
    let ω : ℝ := √((kinf - 1) * sa / D)
    have hω_pos : 0 < ω := sqrt_pos.mpr hlam_pos
    have hω_sq : ω ^ 2 = (kinf - 1) * sa / D := sq_sqrt hlam_pos.le
    have hode' : ∀ x ∈ Ioo (-a / 2) (a / 2), deriv (deriv φ) x + ω ^ 2 * φ x = 0 := by
      intro x hx
      rw [hω_sq]
      have h := hode x hx
      have hD_ne : D ≠ 0 := hD.ne'
      field_simp at h ⊢
      linarith
    obtain ⟨A, B, hform⟩ := flux_eq_trig_combo ha hω_pos hcont hc2 hode'
    obtain ⟨hω_eq, hA_pos, hB0⟩ :=
      flux_forces_fundamental_mode ha hω_pos hform hleft hright hnonneg hnonzero
    have hcrit : kinf = 1 + D / sa * (π / a) ^ 2 := by
      have hsq : (kinf - 1) * sa / D = (π / a) ^ 2 := by rw [← hω_sq, hω_eq]
      have hD_ne : D ≠ 0 := hD.ne'
      have hsa_ne : sa ≠ 0 := hsa.ne'
      field_simp at hsq ⊢
      linarith
    refine ⟨hcrit, A, hA_pos, fun x hx => ?_⟩
    rw [hform x hx, hω_eq, hB0, zero_mul, add_zero]
    congr 2
    ring
  refine ⟨⟨fun ⟨φ, hφ⟩ => (hmain φ hφ).1, fun hcrit =>
      ⟨fun x => 1 * cos (π * x / a), bareSlab_sufficient ha hsa hcrit one_pos⟩⟩,
    fun φ hφ => (hmain φ hφ).2,
    fun hcrit A hA => bareSlab_sufficient ha hsa hcrit hA⟩

end WantedExt.Physics
