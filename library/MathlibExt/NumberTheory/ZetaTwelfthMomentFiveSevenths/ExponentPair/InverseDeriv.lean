/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# The dual phase of process B and its derivatives

Let `G` have derivatives `G₁ > 0`, `G₂`, `G₃` on an open interval `I`, `G₃` continuous, and let
`Y` invert `G` on `J = G(I)`. For `F` with `F' = G` on `I`, the dual phase
`ψ(μ) = F(Y(μ)) - μ Y(μ)` is of class `C^4` on the open interval `J`, with `ψ' = -Y`,
`ψ'' = -1/G₁(Y)`, `ψ''' = G₂(Y)/G₁(Y)^3` and `ψ'''' = (G₁(Y) G₃(Y) - 3 G₂(Y)^2)/G₁(Y)^5`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Filter Set
open scoped Topology

section

variable {G G₁ G₂ G₃ : ℝ → ℝ} {p q : ℝ}

/- `G` is strictly increasing on `I`. -/
private lemma strictMonoOn_G (hG : ∀ x ∈ Ioo p q, HasDerivAt G (G₁ x) x)
    (hpos : ∀ x ∈ Ioo p q, 0 < G₁ x) : StrictMonoOn G (Ioo p q) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo p q)
    (fun x hx => (hG x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hG x hx).deriv]; exact hpos x hx

/- The image of `I` is a neighbourhood of each of its points. -/
private lemma image_mem_nhds (hG : ∀ x ∈ Ioo p q, HasDerivAt G (G₁ x) x)
    (hpos : ∀ x ∈ Ioo p q, 0 < G₁ x) {x : ℝ} (hx : x ∈ Ioo p q) :
    G '' Ioo p q ∈ 𝓝 (G x) := by
  have hmono := strictMonoOn_G hG hpos
  obtain ⟨x₁, hx₁, hx₁x⟩ : ∃ x₁, p < x₁ ∧ x₁ < x := exists_between hx.1
  obtain ⟨x₂, hxx₂, hx₂⟩ : ∃ x₂, x < x₂ ∧ x₂ < q := exists_between hx.2
  have h1 : x₁ ∈ Ioo p q := ⟨hx₁, hx₁x.trans hx.2⟩
  have h2 : x₂ ∈ Ioo p q := ⟨hx.1.trans hxx₂, hx₂⟩
  have hcont : ContinuousOn G (Icc x₁ x₂) := fun y hy =>
    (hG y ⟨hx₁.trans_le hy.1, hy.2.trans_lt hx₂⟩).continuousAt.continuousWithinAt
  have hsub : Ioo (G x₁) (G x₂) ⊆ G '' Ioo p q := by
    intro μ hμ
    obtain ⟨y, hy, hyμ⟩ := intermediate_value_Icc (hx₁x.trans hxx₂).le hcont
      (Ioo_subset_Icc_self hμ)
    exact ⟨y, ⟨hx₁.trans_le hy.1, hy.2.trans_lt hx₂⟩, hyμ⟩
  exact mem_of_superset (Ioo_mem_nhds (hmono h1 hx hx₁x) (hmono hx h2 hxx₂)) hsub

/- The inverse of `G` on `I`. -/
public def invG (G : ℝ → ℝ) (p q : ℝ) : ℝ → ℝ := Function.invFunOn G (Ioo p q)

private lemma invG_mem {μ : ℝ} (hμ : μ ∈ G '' Ioo p q) : invG G p q μ ∈ Ioo p q :=
  Function.invFunOn_mem hμ

private lemma G_invG {μ : ℝ} (hμ : μ ∈ G '' Ioo p q) : G (invG G p q μ) = μ :=
  Function.invFunOn_eq hμ

private lemma invG_G (hG : ∀ x ∈ Ioo p q, HasDerivAt G (G₁ x) x)
    (hpos : ∀ x ∈ Ioo p q, 0 < G₁ x) {x : ℝ} (hx : x ∈ Ioo p q) : invG G p q (G x) = x :=
  (strictMonoOn_G hG hpos).injOn (invG_mem ⟨x, hx, rfl⟩) hx (G_invG ⟨x, hx, rfl⟩)

private lemma isOpen_image_G (hG : ∀ x ∈ Ioo p q, HasDerivAt G (G₁ x) x)
    (hpos : ∀ x ∈ Ioo p q, 0 < G₁ x) : IsOpen (G '' Ioo p q) := by
  rw [isOpen_iff_mem_nhds]
  rintro μ ⟨x, hx, rfl⟩
  exact image_mem_nhds hG hpos hx

private lemma continuousAt_invG (hG : ∀ x ∈ Ioo p q, HasDerivAt G (G₁ x) x)
    (hpos : ∀ x ∈ Ioo p q, 0 < G₁ x) {μ : ℝ} (hμ : μ ∈ G '' Ioo p q) :
    ContinuousAt (invG G p q) μ := by
  have hmono := strictMonoOn_G hG hpos
  refine continuousAt_of_monotoneOn_of_image_mem_nhds (s := G '' Ioo p q) ?_
    ((isOpen_image_G hG hpos).mem_nhds hμ) ?_
  · intro μ₁ h1 μ₂ h2 h12
    by_contra hc
    push Not at hc
    have := hmono (invG_mem h2) (invG_mem h1) hc
    rw [G_invG h1, G_invG h2] at this
    linarith
  · have himg : invG G p q '' (G '' Ioo p q) = Ioo p q := by
      ext x; constructor
      · rintro ⟨μ, hμ', rfl⟩; exact invG_mem hμ'
      · intro hx; exact ⟨G x, ⟨x, hx, rfl⟩, invG_G hG hpos hx⟩
    rw [himg]
    exact Ioo_mem_nhds (invG_mem hμ).1 (invG_mem hμ).2

/- The derivative of the inverse. -/
private lemma hasDerivAt_invG (hG : ∀ x ∈ Ioo p q, HasDerivAt G (G₁ x) x)
    (hpos : ∀ x ∈ Ioo p q, 0 < G₁ x) {μ : ℝ} (hμ : μ ∈ G '' Ioo p q) :
    HasDerivAt (invG G p q) (G₁ (invG G p q μ))⁻¹ μ := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_invG hG hpos hμ)
    (hG _ (invG_mem hμ)) (hpos _ (invG_mem hμ)).ne' ?_
  filter_upwards [(isOpen_image_G hG hpos).mem_nhds hμ] with ν hν
  exact G_invG hν

public lemma invG_mem_of {μ : ℝ} (hμ : μ ∈ G '' Ioo p q) : invG G p q μ ∈ Ioo p q := invG_mem hμ

public lemma G_invG_of {μ : ℝ} (hμ : μ ∈ G '' Ioo p q) : G (invG G p q μ) = μ := G_invG hμ

variable (hG : ∀ x ∈ Ioo p q, HasDerivAt G (G₁ x) x) (hG₁ : ∀ x ∈ Ioo p q, HasDerivAt G₁ (G₂ x) x)
  (hG₂ : ∀ x ∈ Ioo p q, HasDerivAt G₂ (G₃ x) x) (hG₃ : ContinuousOn G₃ (Ioo p q))
  (hpos : ∀ x ∈ Ioo p q, 0 < G₁ x)
include hG hG₁ hG₂ hG₃ hpos

/- The successive derivatives of the dual phase. -/
private lemma hasDerivAt_d2 {μ : ℝ} (hμ : μ ∈ G '' Ioo p q) :
    HasDerivAt (fun ν => -(G₁ (invG G p q ν))⁻¹)
      (G₂ (invG G p q μ) / G₁ (invG G p q μ) ^ 3) μ := by
  have hY := hasDerivAt_invG hG hpos hμ
  have h1 := (hG₁ _ (invG_mem hμ)).comp μ hY
  have hne := (hpos _ (invG_mem hμ)).ne'
  have := (h1.inv hne).neg
  refine this.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp

private lemma hasDerivAt_d3 {μ : ℝ} (hμ : μ ∈ G '' Ioo p q) :
    HasDerivAt (fun ν => G₂ (invG G p q ν) / G₁ (invG G p q ν) ^ 3)
      (-(3 * G₂ (invG G p q μ) ^ 2 - G₁ (invG G p q μ) * G₃ (invG G p q μ)) /
        G₁ (invG G p q μ) ^ 5) μ := by
  have hY := hasDerivAt_invG hG hpos hμ
  have h1 := (hG₁ _ (invG_mem hμ)).comp μ hY
  have h2 := (hG₂ _ (invG_mem hμ)).comp μ hY
  have hne := (hpos _ (invG_mem hμ)).ne'
  have := h2.div (h1.pow 3) (pow_ne_zero 3 hne)
  refine this.congr_deriv ?_
  simp only [Function.comp_apply, Pi.pow_apply]
  field_simp
  ring

/- The dual phase `ψ(μ) = F(Y(μ)) - μ Y(μ)`. -/
public lemma dual_phase_props {F : ℝ → ℝ} (hF : ∀ x ∈ Ioo p q, HasDerivAt F (G x) x) :
    ContDiffOn ℝ 4 (fun μ => F (invG G p q μ) - μ * invG G p q μ) (G '' Ioo p q) ∧
    ∀ μ ∈ G '' Ioo p q, iteratedDeriv 4 (fun μ => F (invG G p q μ) - μ * invG G p q μ) μ =
      -(3 * G₂ (invG G p q μ) ^ 2 - G₁ (invG G p q μ) * G₃ (invG G p q μ)) /
        G₁ (invG G p q μ) ^ 5 := by
  set J := G '' Ioo p q with hJ
  have hJo : IsOpen J := isOpen_image_G hG hpos
  set Y := invG G p q with hYdef
  set ψ : ℝ → ℝ := fun μ => F (Y μ) - μ * Y μ with hψ
  set d1 : ℝ → ℝ := fun μ => -(Y μ) with hd1
  set d2 : ℝ → ℝ := fun ν => -(G₁ (Y ν))⁻¹ with hd2
  set d3 : ℝ → ℝ := fun ν => G₂ (Y ν) / G₁ (Y ν) ^ 3 with hd3
  set d4 : ℝ → ℝ := fun ν => -(3 * G₂ (Y ν) ^ 2 - G₁ (Y ν) * G₃ (Y ν)) / G₁ (Y ν) ^ 5 with hd4
  have hψd : ∀ μ ∈ J, HasDerivAt ψ (d1 μ) μ := by
    intro μ hμ
    have hY := hasDerivAt_invG hG hpos hμ
    have h1 := (hF _ (invG_mem hμ)).comp μ hY
    have := h1.sub ((hasDerivAt_id μ).mul hY)
    refine this.congr_deriv ?_
    simp only [hd1, id]
    rw [G_invG hμ]
    have hne := (hpos _ (invG_mem hμ)).ne'
    field_simp
    ring
  have hd1d : ∀ μ ∈ J, HasDerivAt d1 (d2 μ) μ := by
    intro μ hμ
    exact (hasDerivAt_invG hG hpos hμ).neg.congr_deriv (by simp [hd2, hYdef])
  have hd2d : ∀ μ ∈ J, HasDerivAt d2 (d3 μ) μ := fun μ hμ =>
    hasDerivAt_d2 hG hG₁ hG₂ hG₃ hpos hμ
  have hd3d : ∀ μ ∈ J, HasDerivAt d3 (d4 μ) μ := fun μ hμ =>
    hasDerivAt_d3 hG hG₁ hG₂ hG₃ hpos hμ
  have hYc : ContinuousOn Y J := fun μ hμ => (continuousAt_invG hG hpos hμ).continuousWithinAt
  have hmapsTo : MapsTo Y J (Ioo p q) := fun μ hμ => invG_mem hμ
  have hG₁c : ContinuousOn G₁ (Ioo p q) := fun x hx => (hG₁ x hx).continuousAt.continuousWithinAt
  have hG₂c : ContinuousOn G₂ (Ioo p q) := fun x hx => (hG₂ x hx).continuousAt.continuousWithinAt
  have hd4c : ContinuousOn d4 J := by
    have c1 : ContinuousOn (fun ν => G₁ (Y ν)) J := hG₁c.comp hYc hmapsTo
    have c2 : ContinuousOn (fun ν => G₂ (Y ν)) J := hG₂c.comp hYc hmapsTo
    have c3 : ContinuousOn (fun ν => G₃ (Y ν)) J := hG₃.comp hYc hmapsTo
    exact ((((c2.pow 2).const_smul (3 : ℝ)).sub (c1.mul c3)).neg).div (c1.pow 5)
      fun ν hν => pow_ne_zero 5 (hpos _ (invG_mem hν)).ne'
  -- derivatives on the open set `J`
  have hderiv : ∀ {u v : ℝ → ℝ}, (∀ μ ∈ J, HasDerivAt u (v μ) μ) → ∀ μ ∈ J, deriv u =ᶠ[𝓝 μ] v := by
    intro u v huv μ hμ
    filter_upwards [hJo.mem_nhds hμ] with ν hν
    exact (huv ν hν).deriv
  have e1 := hderiv hψd
  have e2 := hderiv hd1d
  have e3 := hderiv hd2d
  have e4 := hderiv hd3d
  constructor
  · rw [show (4 : WithTop ℕ∞) = 3 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJo]
    refine ⟨fun μ hμ => (hψd μ hμ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun μ hμ => (e1 μ hμ).eq_of_nhds
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJo]
    refine ⟨fun μ hμ => (hd1d μ hμ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun μ hμ => (e2 μ hμ).eq_of_nhds
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJo]
    refine ⟨fun μ hμ => (hd2d μ hμ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun μ hμ => (e3 μ hμ).eq_of_nhds
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hJo]
    refine ⟨fun μ hμ => (hd3d μ hμ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun μ hμ => (e4 μ hμ).eq_of_nhds
    exact contDiffOn_zero.mpr hd4c
  · intro μ hμ
    rw [iteratedDeriv_eq_iterate]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    have s1 : deriv ψ =ᶠ[𝓝 μ] d1 := e1 μ hμ
    have s2 : deriv (deriv ψ) =ᶠ[𝓝 μ] d2 := by
      filter_upwards [hJo.mem_nhds hμ] with ν hν
      rw [(e1 ν hν).deriv_eq]; exact (hd1d ν hν).deriv
    have s3 : deriv (deriv (deriv ψ)) =ᶠ[𝓝 μ] d3 := by
      filter_upwards [hJo.mem_nhds hμ] with ν hν
      have : deriv (deriv ψ) =ᶠ[𝓝 ν] d2 := by
        filter_upwards [hJo.mem_nhds hν] with ω hω
        rw [(e1 ω hω).deriv_eq]; exact (hd1d ω hω).deriv
      rw [this.deriv_eq]; exact (hd2d ν hν).deriv
    rw [s3.deriv_eq]
    exact (hd3d μ hμ).deriv

end

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
