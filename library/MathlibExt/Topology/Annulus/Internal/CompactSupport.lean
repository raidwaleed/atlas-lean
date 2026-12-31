/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.RadialScale
/-!
# The annulus cut out by a compactly supported homeomorphism

If a homeomorphism `g` of a finite-dimensional real normed space is the identity off a compact set
and maps the closed unit ball into the open unit ball, then the closed unit ball minus the image of
the open unit ball is homeomorphic to the product of the unit sphere with the unit interval.
-/

@[expose] public section

open Metric Set
open scoped unitInterval

namespace MathlibExt.Topology.Annulus.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- A homeomorphism that is the identity off a set `K` maps every set containing `K` onto itself.
private theorem image_eq_of_forall_notMem {X : Type*} [TopologicalSpace X] (g : X ≃ₜ X)
    {K S : Set X}
    (hg : ∀ x ∉ K, g x = x) (hKS : K ⊆ S) : g '' S = S := by
  have h1 : g '' Sᶜ = Sᶜ := by
    conv_rhs => rw [← image_id Sᶜ]
    exact image_congr fun x hx => hg x fun hxK => hx (hKS hxK)
  rwa [image_compl_eq g.bijective, compl_inj_iff] at h1

-- The annulus of a compactly supported homeomorphism. If a homeomorphism `g` of a proper normed
-- space is the identity off a compact set and maps the closed unit ball into the open unit ball,
-- then the closed unit ball minus the image of the open unit ball is homeomorphic to the product
-- of the unit sphere with the unit interval.
theorem nonempty_homeomorph_closedBall_sdiff_image_ball [ProperSpace E] (g : E ≃ₜ E)
    (hg : ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, g x = x)
    (hsub : g '' closedBall 0 1 ⊆ ball 0 1) :
    Nonempty (↥(closedBall (0 : E) 1 \ g '' ball 0 1) ≃ₜ sphere (0 : E) 1 × I) := by
  obtain ⟨K, hK, hgK⟩ := hg
  -- a large ball containing the support
  obtain ⟨R, hR1, hKR⟩ : ∃ R : ℝ, 1 < R ∧ K ⊆ closedBall 0 R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max R 2, lt_max_of_lt_right one_lt_two,
      hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hgR : g '' closedBall 0 R = closedBall 0 R := image_eq_of_forall_notMem g hgK hKR
  -- a slightly smaller ball containing the image
  obtain ⟨ρ, hρ0, hρ1, hgρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ g '' closedBall 0 1 ⊆ closedBall 0 ρ := by
    have hc : IsCompact (g '' closedBall (0 : E) 1) :=
      (isCompact_closedBall 0 1).image g.continuous
    have hne : (g '' closedBall (0 : E) 1).Nonempty := ⟨g 0, 0, by simp, rfl⟩
    obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
    have hx1 : ‖x‖ < 1 := by simpa using hsub hx
    refine ⟨max ‖x‖ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hx1 (by norm_num),
      fun y hy => ?_⟩
    rw [mem_closedBall_zero_iff]
    exact (hmax hy).trans (le_max_left _ _)
  have hm : 0 < (R - ρ) / (1 - ρ) := div_pos (by linarith) (by linarith)
  set T : E ≃ₜ E := radialScale ρ ((R - ρ) / (1 - ρ)) hρ0 hm with hT
  have hTball : T '' closedBall 0 1 = closedBall 0 R := by
    ext y
    obtain ⟨x, rfl⟩ := T.surjective y
    have h1 : ρ + (R - ρ) / (1 - ρ) * (1 - ρ) = R := by
      rw [div_mul_cancel₀ _ (by linarith)]; ring
    rw [T.injective.mem_set_image, mem_closedBall_zero_iff, mem_closedBall_zero_iff, ← h1, hT,
      norm_radialScale_le_iff hρ0 hm hρ1.le]
  have hTg : T '' (g '' ball 0 1) = g '' ball 0 1 := by
    conv_rhs => rw [← image_id (g '' ball 0 1)]
    refine image_congr fun x hx => radialScale_apply_of_le hρ0 hm ?_
    simpa using hgρ (image_mono ball_subset_closedBall hx)
  have hkey : T '' (closedBall 0 1 \ g '' ball 0 1) = g '' (closedBall 0 R \ ball 0 1) := by
    rw [image_sdiff T.injective, hTball, hTg, image_sdiff g.injective, hgR]
  exact ⟨(((T.image _).trans (Homeomorph.setCongr hkey)).trans (g.image _).symm).trans
    (roundAnnulusHomeomorph hR1)⟩

end MathlibExt.Topology.Annulus.Internal
