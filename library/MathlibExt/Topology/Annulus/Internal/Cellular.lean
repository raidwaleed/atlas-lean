/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.RadialScale
import MathlibExt.Geometry.Manifold.InvarianceOfDomain
/-!
# Collapsing a point inverse of a self-map of Euclidean space

Let `F` be a closed continuous self-map of `ℝⁿ` onto itself such that at most the point inverses of
two points have more than one point. If one of these two sets is compact, then it can be shrunk to
small diameter by homeomorphisms supported near it, and it is the point inverse of a point under a
continuous map of `ℝⁿ` onto itself that is injective off this set and the identity off a given
neighbourhood of it.
-/

@[expose] public section

open Metric Set Filter Topology

namespace MathlibExt.Topology.Annulus.Internal

section Push

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Let `g` be a continuous map on a compact set `Q` that has a continuous left inverse `s` over
-- the punctured ball of radius `δ` about `y₀`. Let `T` be a suitable homeomorphism that fixes `y₀`
-- and maps `g '' Q` into the ball. Then the map `G` that is the identity on the point inverse of
-- `y₀` and `s ∘ T ∘ g` elsewhere is continuous on `Q`, and it is the identity where `g` is close to
-- `y₀`.
private theorem exists_push {Q : Set X} (hQ : IsCompact Q) {g : X → E} (hg : ContinuousOn g Q)
    {y₀ : E}
    {δ : ℝ} (hδ : 0 < δ) {s : E → X} (hs : ContinuousOn s (ball y₀ δ \ {y₀}))
    (hsg : ∀ x ∈ Q, g x ∈ ball y₀ δ → g x ≠ y₀ → s (g x) = x) :
    ∃ (T : E ≃ₜ E) (G : X → X), ContinuousOn G Q ∧ T y₀ = y₀ ∧
      (∀ x ∈ Q, T (g x) ∈ ball y₀ δ) ∧
      (∀ x ∈ Q, dist (g x) y₀ ≤ δ / 2 → G x = x) ∧
      (∀ x ∈ Q, g x ≠ y₀ → G x = s (T (g x))) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ Q, ‖g x - y₀‖ ≤ M := by
    obtain ⟨M, hM⟩ :=
      (hQ.image_of_continuousOn (hg.sub continuousOn_const)).isBounded.exists_norm_le
    exact ⟨M, fun x hx => hM _ (mem_image_of_mem _ hx)⟩
  have hδ2 : 0 < δ / 2 := by positivity
  set m : ℝ := δ / 4 / (|M| + δ)
  have hm0 : 0 < m := by positivity
  set T₀ : E ≃ₜ E := radialScale (δ / 2) m hδ2 hm0 with hT₀
  set T : E ≃ₜ E := ((Homeomorph.addRight (-y₀)).trans T₀).trans (Homeomorph.addRight y₀) with hT
  have hTapp : ∀ y, T y = T₀ (y - y₀) + y₀ := fun y => by simp [hT, sub_eq_add_neg]
  have hT1 : ∀ y, dist y y₀ ≤ δ / 2 → T y = y := fun y hy => by
    rw [hTapp, hT₀, radialScale_apply_of_le hδ2 hm0 (by rwa [← dist_eq_norm]), sub_add_cancel]
  have hT0 : T y₀ = y₀ := hT1 _ (by rw [dist_self]; exact hδ2.le)
  have hT2 : ∀ x ∈ Q, T (g x) ∈ ball y₀ δ := fun x hx => by
    rw [mem_ball, dist_eq_norm, hTapp, add_sub_cancel_right]
    rcases le_total ‖g x - y₀‖ (δ / 2) with h | h
    · rw [hT₀, radialScale_apply_of_le hδ2 hm0 h]
      linarith
    · rw [hT₀, norm_radialScale_of_ge hδ2 hm0 h]
      have h1 : ‖g x - y₀‖ - δ / 2 ≤ |M| + δ := by
        have := hM x hx
        have := le_abs_self M
        linarith
      have h2 : m * (‖g x - y₀‖ - δ / 2) ≤ m * (|M| + δ) := mul_le_mul_of_nonneg_left h1 hm0.le
      have h3 : m * (|M| + δ) = δ / 4 := div_mul_cancel₀ _ (by positivity)
      linarith
  refine ⟨T, fun x => if g x = y₀ then x else s (T (g x)), ?_, hT0, hT2, ?_, ?_⟩
  · intro x hx
    by_cases hx0 : g x = y₀
    · -- near `x` the map is the identity
      have h1 : ∀ᶠ z in 𝓝[Q] x, dist (g z) y₀ < δ / 2 :=
        (hg x hx).eventually (by rw [hx0]; exact ball_mem_nhds _ hδ2)
      have h2 : (fun z => if g z = y₀ then z else s (T (g z))) =ᶠ[𝓝[Q] x] id := by
        filter_upwards [h1, self_mem_nhdsWithin] with z hz hzQ
        by_cases hz0 : g z = y₀
        · simp only [ite_eq_left hz0, id]
        · simp only [ite_eq_right hz0, id]
          rw [hT1 _ hz.le, hsg z hzQ (mem_ball.2 (by linarith)) hz0]
      refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_id h2 ?_
      simp only [ite_eq_left hx0, id]
    · have h1 : ∀ᶠ z in 𝓝[Q] x, g z ≠ y₀ := (hg x hx).eventually (isOpen_ne.mem_nhds hx0)
      have h3 : MapsTo (fun z => T (g z)) (Q ∩ {z | g z ≠ y₀}) (ball y₀ δ \ {y₀}) := by
        rintro z ⟨hzQ, hz0⟩
        refine ⟨hT2 z hzQ, fun h => hz0 (T.injective ?_)⟩
        exact (mem_singleton_iff.1 h).trans hT0.symm
      have h4 : ContinuousWithinAt (fun z => s (T (g z))) (Q ∩ {z | g z ≠ y₀}) x := by
        have h5 : ContinuousWithinAt (fun z => T (g z)) (Q ∩ {z | g z ≠ y₀}) x :=
          (T.continuous.continuousAt.comp_continuousWithinAt (hg x hx)).mono inter_subset_left
        exact ContinuousWithinAt.comp (g := s) (f := fun z => T (g z)) (t := ball y₀ δ \ {y₀})
          (hs _ (h3 ⟨hx, hx0⟩)) h5 h3
      have h6 : ContinuousWithinAt (fun z => s (T (g z))) Q x := by
        refine h4.mono_of_mem_nhdsWithin ?_
        exact inter_mem self_mem_nhdsWithin h1
      refine h6.congr_of_eventuallyEq ?_ (ite_eq_right hx0)
      filter_upwards [h1] with z hz
      exact ite_eq_right hz
  · intro x hx hd
    by_cases hx0 : g x = y₀
    · exact ite_eq_left hx0
    · simp only [ite_eq_right hx0]
      rw [hT1 _ hd, hsg x hx (mem_ball.2 (by linarith)) hx0]
  · intro x _ hx0
    exact ite_eq_right hx0

omit [NormedSpace ℝ E] in
-- A continuous map on a compact set `Q` that is injective off the point inverse of `y₀` has, off
-- this point inverse, a left inverse that is continuous on the image of `Q` minus `y₀`.
private theorem exists_continuousOn_leftInverse {Q : Set X} (hQ : IsCompact Q) (hne : Q.Nonempty)
    {g : X → E} (hg : ContinuousOn g Q) {y₀ : E}
    (hinj : ∀ x ∈ Q, ∀ y ∈ Q, g x = g y → x = y ∨ g x = y₀) :
    ∃ s : E → X, ContinuousOn s (g '' Q \ {y₀}) ∧ ∀ x ∈ Q, g x ≠ y₀ → s (g x) = x := by
  classical
  have : Nonempty X := ⟨hne.some⟩
  have hs : ∀ x ∈ Q, g x ≠ y₀ → Function.invFunOn g Q (g x) = x := fun x hx hx0 => by
    have h1 : ∃ a ∈ Q, g a = g x := ⟨x, hx, rfl⟩
    have h2 := Function.invFunOn_mem h1
    have h3 := Function.invFunOn_eq h1
    rcases hinj _ h2 _ hx h3 with h | h
    · exact h
    · exact absurd (h3.symm.trans h) hx0
  refine ⟨Function.invFunOn g Q, ?_, hs⟩
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨g '' (Q ∩ t), ?_, ?_⟩
  · exact ((hQ.inter_right ht).image_of_continuousOn (hg.mono inter_subset_left)).isClosed
  · ext y
    constructor
    · rintro ⟨hyt, ⟨x, hx, rfl⟩, hx0⟩
      refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, ⟨x, hx, rfl⟩, hx0⟩
      rwa [mem_preimage, hs x hx hx0] at hyt
    · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, h2, hx0⟩
      refine ⟨?_, h2, hx0⟩
      rw [mem_preimage, hs x hx hx0]
      exact hxt

-- Let `F` be a closed continuous map of a proper real normed space onto itself that is injective
-- off the point inverses of two points `α ≠ β`. Then every closed ball about the origin whose
-- interior contains `F ⁻¹' {α}` embeds into any given neighbourhood of that set by a map fixing the
-- set pointwise.
private theorem exists_embedding_fixing_fiber [ProperSpace E] {F : E → E} (hF : Continuous F)
    (hcl : IsClosedMap F) (hsurj : Function.Surjective F) {α β : E} (hαβ : α ≠ β)
    (hinj : ∀ x y, F x = F y → x = y ∨ F x = α ∨ F x = β) {R : ℝ} (hR : 0 < R)
    (hA : F ⁻¹' {α} ⊆ ball 0 R) {U : Set E} (hU : IsOpen U) (hAU : F ⁻¹' {α} ⊆ U) :
    ∃ G : E → E, ContinuousOn G (closedBall 0 R) ∧ InjOn G (closedBall 0 R) ∧
      MapsTo G (closedBall 0 R) U ∧ ∀ x ∈ F ⁻¹' {α}, G x = x := by
  have hQ : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hQne : (closedBall (0 : E) R).Nonempty := ⟨0, by simpa using hR.le⟩
  -- a right inverse of `F`, continuous off `α` and `β`
  set s := Function.surjInv hsurj
  have hFs : ∀ y, F (s y) = y := Function.surjInv_eq hsurj
  have hsF : ∀ x, F x ≠ α → F x ≠ β → s (F x) = x := fun x h1 h2 => by
    rcases hinj (s (F x)) x (hFs _) with h | h | h
    · exact h
    · exact absurd ((hFs _).symm.trans h) h1
    · exact absurd ((hFs _).symm.trans h) h2
  have hscont : ContinuousOn s ({α, β}ᶜ) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨F '' t, hcl t ht, ?_⟩
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      exact ⟨⟨s y, hy1, hFs y⟩, hy2⟩
    · rintro ⟨⟨x, hx, rfl⟩, hy2⟩
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy2
      refine ⟨?_, by simpa using hy2⟩
      rw [mem_preimage, hsF x hy2.1 hy2.2]
      exact hx
  -- first push: towards `β`
  have hδ : 0 < dist α β := dist_pos.2 hαβ
  have hαball : α ∉ ball β (dist α β) := by simp
  have hsub : ball β (dist α β) \ {β} ⊆ {α, β}ᶜ := by
    rintro y ⟨hy1, hy2⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => hαball (h ▸ hy1), hy2⟩
  obtain ⟨T, G, hG, hT0, hT, hG1, hG2⟩ := exists_push hQ hF.continuousOn hδ (hscont.mono hsub)
    (fun x _ hx1 hx2 => hsF x (fun h => hαball (h ▸ hx1)) hx2)
  have hTβ : ∀ y, T y = β → y = β := fun y hy => T.injective (hy.trans hT0.symm)
  have hFG : ∀ x ∈ closedBall (0 : E) R, F (G x) = T (F x) := fun x hx => by
    by_cases h : F x = β
    · rw [hG1 x hx (by rw [h, dist_self]; positivity), h, hT0]
    · rw [hG2 x hx h, hFs]
  set a := s (T α) with ha
  have hGA : ∀ x ∈ closedBall (0 : E) R, G x = a ↔ F x = α := fun x hx => by
    constructor
    · intro h
      have h1 := hFG x hx
      rw [h, ha, hFs] at h1
      exact (T.injective h1).symm
    · intro h
      rw [hG2 x hx (by rw [h]; exact hαβ), h]
  have hGinj : ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R, G x = G y →
      x = y ∨ G x = a := fun x hx y hy hxy => by
    have h1 : F x = F y := T.injective (by rw [← hFG x hx, ← hFG y hy, hxy])
    rcases hinj x y h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr ((hGA x hx).2 h)
    · refine Or.inl ?_
      rwa [hG1 x hx (by rw [h, dist_self]; positivity),
        hG1 y hy (by rw [← h1, h, dist_self]; positivity)] at hxy
  -- `G` maps neighbourhoods of `F ⁻¹' {α}` onto neighbourhoods of `a`
  obtain ⟨δ, hδ0, hδ1⟩ : ∃ δ > 0, ball a δ ⊆ G '' (U ∩ ball 0 R) := by
    rw [← Metric.mem_nhds_iff]
    set W := U ∩ ball (0 : E) R
    have hWo : IsOpen W := hU.inter isOpen_ball
    set V := (F '' Wᶜ)ᶜ
    have hVo : IsOpen V := (hcl _ hWo.isClosed_compl).isOpen_compl
    have hαV : α ∈ V := by
      rintro ⟨x, hx, hxα⟩
      exact hx ⟨hAU hxα, hA hxα⟩
    have hNo : IsOpen (F ⁻¹' (T '' (V \ {β}))) :=
      (T.isOpenMap _ (hVo.sdiff isClosed_singleton)).preimage hF
    refine Filter.mem_of_superset (hNo.mem_nhds ?_) ?_
    · rw [mem_preimage, ha, hFs]
      exact ⟨α, ⟨hαV, hαβ⟩, rfl⟩
    · rintro y ⟨v, ⟨hv1, hv2⟩, hvy⟩
      obtain ⟨u, rfl⟩ := hsurj v
      have hu : u ∈ W := by
        by_contra h
        exact hv1 ⟨u, h, rfl⟩
      have huQ : u ∈ closedBall (0 : E) R := ball_subset_closedBall hu.2
      refine ⟨u, hu, ?_⟩
      rw [hG2 u huQ hv2, hvy]
      refine hsF y ?_ ?_
      · rw [← hvy]
        exact fun h => hαball (h ▸ hT u huQ)
      · rw [← hvy]
        exact fun h => hv2 (hTβ _ h)
  -- second push: towards `a`
  obtain ⟨s', hs'1, hs'2⟩ := exists_continuousOn_leftInverse hQ hQne hG hGinj
  have hWQ : U ∩ ball (0 : E) R ⊆ closedBall 0 R :=
    inter_subset_right.trans ball_subset_closedBall
  obtain ⟨T', G', hG', hT'0, hT', hG'1, hG'2⟩ := exists_push hQ hG hδ0
    (hs'1.mono (sdiff_subset_sdiff_left (hδ1.trans (image_mono hWQ))))
    (fun x hx _ hx2 => hs'2 x hx hx2)
  -- `G' x` is the point of `U` over `T' (G x)`
  have hkey : ∀ x ∈ closedBall (0 : E) R, G x ≠ a →
      G' x ∈ U ∩ ball 0 R ∧ G (G' x) = T' (G x) := fun x hx hxa => by
    obtain ⟨u, hu, hux⟩ := hδ1 (hT' x hx)
    have h1 : G u ≠ a := by
      rw [hux]
      exact fun h => hxa (T'.injective (h.trans hT'0.symm))
    rw [hG'2 x hx hxa, ← hux, hs'2 u (hWQ hu) h1]
    exact ⟨hu, rfl⟩
  have hfix : ∀ x ∈ closedBall (0 : E) R, G x = a → G' x = x := fun x hx hxa =>
    hG'1 x hx (by rw [hxa, dist_self]; positivity)
  have hGG' : ∀ x ∈ closedBall (0 : E) R, G (G' x) = T' (G x) := fun x hx => by
    by_cases hxa : G x = a
    · rw [hfix x hx hxa, hxa, hT'0]
    · exact (hkey x hx hxa).2
  refine ⟨G', hG', ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 : G x = G y := T'.injective (by rw [← hGG' x hx, ← hGG' y hy, hxy])
    rcases hGinj x hx y hy h1 with h | h
    · exact h
    · rwa [hfix x hx h, hfix y hy (h1 ▸ h)] at hxy
  · intro x hx
    by_cases hxa : G x = a
    · rw [hfix x hx hxa]
      exact hAU ((hGA x hx).1 hxa)
    · exact (hkey x hx hxa).1.1
  · intro x hx
    have hxQ : x ∈ closedBall (0 : E) R := ball_subset_closedBall (hA hx)
    exact hfix x hxQ ((hGA x hxQ).2 hx)

end Push

section Shrink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

-- Invariance of domain for a map that is continuous and injective on an open subset of a
-- finite-dimensional real normed space.
theorem isOpen_image_of_continuousOn_of_injOn {W : Set E} (hW : IsOpen W) {f : E → E}
    (hf : ContinuousOn f W) (hinj : InjOn f W) : IsOpen (f '' W) := by
  have h1 := Geometry.Manifold.InvarianceOfDomainWanted.invarianceOfDomain_chartedSpace
    (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E)
      (M := (⟨W, hW⟩ : TopologicalSpace.Opens E))
    (N := E) rfl rfl (fun x => f x) (continuousOn_iff_continuous_domRestrict.1 hf)
    (injOn_iff_injective.1 hinj)
  have h2 := h1.isOpen_range
  rwa [show range (fun x : (⟨W, hW⟩ : TopologicalSpace.Opens E) => f x) = f '' W from by
    ext y; simp] at h2

-- Conjugation by an embedded ball: if `G` embeds the closed ball of radius `R` and `ρ` is a
-- homeomorphism that is the identity off the open ball of radius `r < R`, then `G ∘ ρ ∘ G⁻¹`
-- extends by the identity to a homeomorphism of the whole space.
private theorem exists_homeomorph_conj {G : E → E} {r R : ℝ} (hrR : r < R)
    (hG : ContinuousOn G (closedBall 0 R)) (hinj : InjOn G (closedBall 0 R)) (ρ : E ≃ₜ E)
    (hρ : ∀ x, r ≤ ‖x‖ → ρ x = x) :
    ∃ θ : E ≃ₜ E, (∀ x ∈ closedBall (0 : E) R, θ (G x) = G (ρ x)) ∧
      ∀ y ∉ G '' ball 0 r, θ y = y := by
  classical
  -- the construction for one homeomorphism
  have key : ∀ ρ : E ≃ₜ E, (∀ x, r ≤ ‖x‖ → ρ x = x) → ∃ θ : E → E, Continuous θ ∧
      (∀ x ∈ closedBall (0 : E) R, θ (G x) = G (ρ x)) ∧ ∀ y ∉ G '' ball 0 r, θ y = y := by
    intro ρ hρ
    have hρR : ∀ x ∈ closedBall (0 : E) R, ρ x ∈ closedBall (0 : E) R := by
      intro x hx
      by_contra h
      have h1 : R < ‖ρ x‖ := by simpa using h
      have h2 := ρ.injective (hρ _ (hrR.le.trans h1.le))
      exact h (by rw [h2]; exact hx)
    set K := G '' closedBall (0 : E) R
    have hKc : IsCompact K := (isCompact_closedBall 0 R).image_of_continuousOn hG
    set θ : E → E := fun y => if y ∈ K then G (ρ (Function.invFunOn G (closedBall 0 R) y)) else y
      with hθ
    have hθ1 : ∀ x ∈ closedBall (0 : E) R, θ (G x) = G (ρ x) := by
      intro x hx
      rw [hθ]
      simp only
      rw [hinj.leftInvOn_invFunOn hx]
      exact ite_eq_left (mem_image_of_mem G hx)
    have hθ2 : ∀ y ∉ G '' ball 0 r, θ y = y := by
      intro y hy
      by_cases hyK : y ∈ K
      · obtain ⟨x, hx, rfl⟩ := hyK
        have h1 : r ≤ ‖x‖ := by
          by_contra! h
          exact hy ⟨x, by simpa using h, rfl⟩
        rw [hθ1 x hx, hρ x h1]
      · exact ite_eq_right hyK
    refine ⟨θ, ?_, hθ1, hθ2⟩
    have hopen : IsOpen (G '' ball 0 r) :=
      isOpen_image_of_continuousOn_of_injOn isOpen_ball
        (hG.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)))
        (hinj.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)))
    have hcover : K ∪ (G '' ball 0 r)ᶜ = univ := by
      rw [eq_univ_iff_forall]
      intro y
      by_cases hy : y ∈ G '' ball 0 r
      · exact Or.inl (image_mono
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)) hy)
      · exact Or.inr hy
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr hθ2) hKc.isClosed
      hopen.isClosed_compl
    -- continuity on the compact image
    rw [continuousOn_iff_isClosed]
    intro t ht
    refine ⟨G '' (closedBall 0 R ∩ (fun x => G (ρ x)) ⁻¹' t), ?_, ?_⟩
    · have h1 : ContinuousOn (fun x => G (ρ x)) (closedBall 0 R) :=
        hG.comp ρ.continuous.continuousOn hρR
      have h2 : IsCompact (closedBall 0 R ∩ (fun x => G (ρ x)) ⁻¹' t) :=
        (isCompact_closedBall 0 R).of_isClosed_subset
          (h1.preimage_isClosed_of_isClosed isClosed_closedBall ht) inter_subset_left
      exact (h2.image_of_continuousOn (hG.mono inter_subset_left)).isClosed
    · ext y
      constructor
      · rintro ⟨hy, ⟨x, hx, rfl⟩⟩
        refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, ⟨x, hx, rfl⟩⟩
        rwa [mem_preimage, hθ1 x hx] at hy
      · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, h2⟩
        refine ⟨?_, h2⟩
        rw [mem_preimage, hθ1 x hx]
        exact hxt
  have hρ' : ∀ x, r ≤ ‖x‖ → ρ.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hρ x hx]
  obtain ⟨θ, hθc, hθ1, hθ2⟩ := key ρ hρ
  obtain ⟨θ', hθ'c, hθ'1, hθ'2⟩ := key ρ.symm hρ'
  have hinv : ∀ (ρ : E ≃ₜ E) (θ θ' : E → E), (∀ x, r ≤ ‖x‖ → ρ x = x) →
      (∀ x ∈ closedBall (0 : E) R, θ (G x) = G (ρ x)) → (∀ y ∉ G '' ball 0 r, θ y = y) →
      (∀ x ∈ closedBall (0 : E) R, θ' (G x) = G (ρ.symm x)) → (∀ y ∉ G '' ball 0 r, θ' y = y) →
      ∀ y, θ' (θ y) = y := by
    intro ρ θ θ' hρ h1 h2 h3 h4 y
    by_cases hy : y ∈ G '' ball 0 r
    · obtain ⟨x, hx, rfl⟩ := hy
      have hx' : ‖x‖ < r := by simpa using hx
      have hxR : x ∈ closedBall (0 : E) R := by simpa using (hx'.trans hrR).le
      have h5 : ρ x ∈ closedBall (0 : E) R := by
        by_contra h
        have h6 : R < ‖ρ x‖ := by simpa using h
        have h7 := ρ.injective (hρ _ (hrR.le.trans h6.le))
        exact h (by rw [h7]; exact hxR)
      rw [h1 x hxR, h3 _ h5, ρ.symm_apply_apply]
    · rw [h2 y hy, h4 y hy]
  exact ⟨⟨⟨θ, θ', hinv ρ θ θ' hρ hθ1 hθ2 hθ'1 hθ'2,
    hinv ρ.symm θ' θ hρ' hθ'1 hθ'2 (by simpa using hθ1) hθ2⟩, hθc, hθ'c⟩, hθ1, hθ2⟩

-- Shrinking a point inverse. Let `F` be a closed continuous map of a finite-dimensional real
-- normed space onto itself that is injective off the point inverses of two points `α ≠ β`, the
-- first one compact. Then `F ⁻¹' {α}` can be moved into arbitrarily small balls by homeomorphisms
-- supported in any given neighbourhood of it.
theorem exists_homeomorph_shrink {F : E → E} (hF : Continuous F) (hcl : IsClosedMap F)
    (hsurj : Function.Surjective F) {α β : E} (hαβ : α ≠ β)
    (hinj : ∀ x y, F x = F y → x = y ∨ F x = α ∨ F x = β) (hA : IsCompact (F ⁻¹' {α}))
    {U : Set E} (hU : IsOpen U) (hAU : F ⁻¹' {α} ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ : E ≃ₜ E, (∀ x ∉ U, θ x = x) ∧ ∃ p, θ '' (F ⁻¹' {α}) ⊆ ball p ε := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨a, ha0, hAa⟩ : ∃ a : ℝ, 0 < a ∧ F ⁻¹' {α} ⊆ closedBall 0 a := by
    obtain ⟨a, ha⟩ := hA.isBounded.subset_closedBall 0
    exact ⟨max a 1, lt_max_of_lt_right one_pos,
      ha.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hAR : F ⁻¹' {α} ⊆ ball 0 (a + 2) :=
    hAa.trans (closedBall_subset_ball (by linarith))
  obtain ⟨G, hG, hGi, hGU, hGA⟩ := exists_embedding_fixing_fiber hF hcl hsurj hαβ hinj
    (by linarith : (0 : ℝ) < a + 2) hAR hU hAU
  -- a small ball mapped by `G` near `G 0`
  obtain ⟨b, hb0, hb1, hb⟩ : ∃ b > 0, b < a + 1 ∧ ∀ x : E, ‖x‖ ≤ b → G x ∈ ball (G 0) ε := by
    have h1 : ContinuousAt G 0 := hG.continuousAt (closedBall_mem_nhds _ (by linarith))
    obtain ⟨b, hb0, hb⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (ball_mem_nhds _ hε))
    refine ⟨min (b / 2) a, by positivity, (min_le_right _ _).trans_lt (by linarith), ?_⟩
    intro x hx
    refine hb ?_
    rw [dist_zero_right]
    exact (hx.trans (min_le_left _ _)).trans_lt (by linarith)
  obtain ⟨θ, hθ1, hθ2⟩ := exists_homeomorph_conj (by linarith : a + 1 < a + 2) hG hGi
    (ballPush a b (a + 1) ha0 hb0 (by linarith) hb1)
    (fun x hx => ballPush_apply_of_ge ha0 hb0 (by linarith) hb1 hx)
  refine ⟨θ, fun x hx => hθ2 x ?_, G 0, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact hx (hGU (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hy))
  · rintro _ ⟨x, hx, rfl⟩
    have hxa := hAa hx
    rw [← hGA x hx, hθ1 x (closedBall_subset_closedBall (by linarith) hxa)]
    exact hb _ (norm_ballPush_le ha0 hb0 (by linarith) hb1 (by simpa using hxa))

end Shrink

section Collapse

variable {E : Type*} [MetricSpace E] [ProperSpace E]

-- One step of the shrinking process of `exists_collapse`.
private theorem exists_collapse_step {A : Set E} (hA : IsCompact A) (hne : A.Nonempty)
    (hsh : ∀ V, IsOpen V → A ⊆ V → ∀ ε > 0, ∃ θ : E ≃ₜ E, (∀ x ∉ V, θ x = x) ∧
      ∃ p, θ '' A ⊆ ball p ε) (Θ : E ≃ₜ E) {V : Set E} (hV : IsOpen V) (hAV : A ⊆ V) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (Θ' : E ≃ₜ E) (V' : Set E), IsOpen V' ∧ A ⊆ V' ∧ closure V' ⊆ V ∧ V' ⊆ thickening ε A ∧
      (∀ x ∉ V, Θ' x = Θ x) ∧ Θ' '' V = Θ '' V ∧ ∃ p, Θ' '' V' ⊆ ball p ε := by
  obtain ⟨a, ha⟩ := hne
  -- a neighbourhood of `A` with compact closure in `V`, on which `Θ` is uniformly continuous
  obtain ⟨W, hWo, hAW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hA hV hAV
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, ∀ x ∈ closure W, ∀ y ∈ closure W, dist x y < η →
      dist (Θ x) (Θ y) < ε := by
    have h1 := hWc.uniformContinuousOn_of_continuous Θ.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at h1
    exact h1 ε hε
  obtain ⟨θ, hθ, p, hp⟩ := hsh W hWo hAW (η / 2) (by positivity)
  have hθW : θ '' W = W := by
    have h1 : θ '' Wᶜ = Wᶜ := by
      conv_rhs => rw [← image_id Wᶜ]
      exact image_congr fun x hx => hθ x hx
    rwa [image_compl_eq θ.bijective, compl_inj_iff] at h1
  have hθV : θ '' V = V := by
    have h1 : θ '' Vᶜ = Vᶜ := by
      conv_rhs => rw [← image_id Vᶜ]
      exact image_congr fun x hx => hθ x fun h => hx (hWV (subset_closure h))
    rwa [image_compl_eq θ.bijective, compl_inj_iff] at h1
  set O : Set E := (θ.trans Θ) ⁻¹' ball ((θ.trans Θ) a) ε ∩ (W ∩ thickening ε A)
  have hOo : IsOpen O :=
    (isOpen_ball.preimage (θ.trans Θ).continuous).inter (hWo.inter isOpen_thickening)
  have hAO : A ⊆ O := by
    intro x hx
    refine ⟨?_, hAW hx, self_subset_thickening hε A hx⟩
    have h1 : θ x ∈ closure W := subset_closure (hθW ▸ mem_image_of_mem θ (hAW hx))
    have h2 : θ a ∈ closure W := subset_closure (hθW ▸ mem_image_of_mem θ (hAW ha))
    refine hη _ h1 _ h2 ?_
    have h3 := hp (mem_image_of_mem θ hx)
    have h4 := hp (mem_image_of_mem θ ha)
    rw [mem_ball] at h3 h4
    calc dist (θ x) (θ a) ≤ dist (θ x) p + dist (θ a) p := dist_triangle_right _ _ _
      _ < η := by linarith
  obtain ⟨V', hV'o, hAV', hV'O, -⟩ := exists_open_between_and_isCompact_closure hA hOo hAO
  refine ⟨θ.trans Θ, V', hV'o, hAV', ?_, ?_, ?_, ?_, (θ.trans Θ) a, ?_⟩
  · exact hV'O.trans (fun x hx => hWV (subset_closure hx.2.1))
  · exact (subset_closure.trans hV'O).trans fun x hx => hx.2.2
  · intro x hx
    rw [Homeomorph.trans_apply, hθ x fun h => hx (hWV (subset_closure h))]
  · rw [show (θ.trans Θ : E → E) = Θ ∘ θ from rfl, image_comp, hθV]
  · rintro _ ⟨x, hx, rfl⟩
    exact (hV'O (subset_closure hx)).1

-- Collapsing a shrinkable compact set. Let `A` be a nonempty compact subset of a proper metric
-- space that can be moved into arbitrarily small balls by homeomorphisms supported in any given
-- neighbourhood of it. Then for every neighbourhood `U` of `A` there is a continuous map of the
-- space onto itself that is the identity off `U`, sends exactly the points of `A` to one point and
-- is injective off `A`.
theorem exists_collapse {A U : Set E} (hA : IsCompact A) (hne : A.Nonempty) (hU : IsOpen U)
    (hAU : A ⊆ U) (hsh : ∀ V, IsOpen V → A ⊆ V → ∀ ε > 0, ∃ θ : E ≃ₜ E, (∀ x ∉ V, θ x = x) ∧
      ∃ p, θ '' A ⊆ ball p ε) :
    ∃ κ : E → E, Continuous κ ∧ Function.Surjective κ ∧ (∀ x ∉ U, κ x = x) ∧
      ∃ p, (∀ x, κ x = p ↔ x ∈ A) ∧ ∀ x y, κ x = κ y → x = y ∨ x ∈ A := by
  obtain ⟨U₀, hU₀o, hAU₀, hU₀U, hU₀c⟩ := exists_open_between_and_isCompact_closure hA hU hAU
  -- the sequence of homeomorphisms and neighbourhoods
  choose! Θ' V' hV'o hAV' hV'V hV'th hΘ'1 hΘ'2 hΘ'3 using
    fun (Θ : E ≃ₜ E) (V : Set E) (h : IsOpen V ∧ A ⊆ V) (ε : ℝ) (hε : 0 < ε) =>
      exists_collapse_step hA hne hsh Θ h.1 h.2 hε
  let S : ℕ → (E ≃ₜ E) × Set E := fun j =>
    Nat.rec (Homeomorph.refl E, U₀)
      (fun j s => (Θ' s.1 s.2 ((1 / 2) ^ j), V' s.1 s.2 ((1 / 2) ^ j))) j
  set Θ : ℕ → E ≃ₜ E := fun j => (S j).1
  set V : ℕ → Set E := fun j => (S j).2
  have hε : ∀ j : ℕ, (0 : ℝ) < (1 / 2) ^ j := fun j => by positivity
  have hVS : ∀ j, IsOpen (V j) ∧ A ⊆ V j := by
    intro j
    induction j with
    | zero => exact ⟨hU₀o, hAU₀⟩
    | succ j ih => exact ⟨hV'o _ _ ih _ (hε j), hAV' _ _ ih _ (hε j)⟩
  have h1 : ∀ j, closure (V (j + 1)) ⊆ V j := fun j => hV'V _ _ (hVS j) _ (hε j)
  have h2 : ∀ j, V (j + 1) ⊆ thickening ((1 / 2) ^ j) A := fun j => hV'th _ _ (hVS j) _ (hε j)
  have h3 : ∀ j, ∀ x ∉ V j, Θ (j + 1) x = Θ j x := fun j => hΘ'1 _ _ (hVS j) _ (hε j)
  have h5 : ∀ j, ∃ p, Θ (j + 1) '' V (j + 1) ⊆ ball p ((1 / 2) ^ j) :=
    fun j => hΘ'3 _ _ (hVS j) _ (hε j)
  have hanti : ∀ i j, i ≤ j → V j ⊆ V i := by
    intro i j hij
    induction hij with
    | refl => exact subset_rfl
    | step _ ih => exact (subset_closure.trans (h1 _)).trans ih
  -- the later homeomorphisms agree with the `j`-th off `V j` and preserve the image of `V j`
  have hoff : ∀ j i, j ≤ i → ∀ x ∉ V j, Θ i x = Θ j x := by
    intro j i hij x hx
    induction hij with
    | refl => rfl
    | step hji ih => rw [h3 _ x fun h => hx (hanti _ _ hji h), ih]
  have himg : ∀ j i, j ≤ i → Θ i '' V j = Θ j '' V j := by
    intro j i hij
    have h6 : Θ i '' (V j)ᶜ = Θ j '' (V j)ᶜ := image_congr fun x hx => hoff j i hij x hx
    rwa [image_compl_eq (Θ i).bijective, image_compl_eq (Θ j).bijective, compl_inj_iff] at h6
  have hdist : ∀ j i, j + 1 ≤ i → ∀ x, dist (Θ i x) (Θ (j + 1) x) ≤ 2 * (1 / 2) ^ j := by
    intro j i hij x
    by_cases hx : x ∈ V (j + 1)
    · obtain ⟨p, hp⟩ := h5 j
      have h6 := hp (himg _ _ hij ▸ mem_image_of_mem (Θ i) hx)
      have h7 := hp (mem_image_of_mem (Θ (j + 1)) hx)
      rw [mem_ball] at h6 h7
      linarith [dist_triangle_right (Θ i x) (Θ (j + 1) x) p]
    · rw [hoff _ _ hij x hx, dist_self]
      positivity
  have htend0 : Tendsto (fun j : ℕ => 2 * ((1 : ℝ) / 2) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2
  -- the limit
  have hcauchy : ∀ x, CauchySeq fun i => Θ i x := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε'
    obtain ⟨j, hj⟩ := (htend0.eventually (gt_mem_nhds hε')).exists
    exact ⟨j + 1, fun i hi => (hdist j i hi x).trans_lt hj⟩
  choose κ hκ using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  have hκdist : ∀ j x, dist (κ x) (Θ (j + 1) x) ≤ 2 * (1 / 2) ^ j := by
    intro j x
    refine le_of_tendsto ((hκ x).dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop (j + 1)] with i hi
    exact hdist j i hi x
  have hκoff : ∀ j, ∀ x ∉ V j, κ x = Θ j x := by
    intro j x hx
    refine tendsto_nhds_unique (hκ x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop j] with i hi
    exact (hoff j i hi x hx).symm
  have hκcont : Continuous κ := by
    have h6 : TendstoUniformly (fun j x => Θ (j + 1) x) κ atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε'
      filter_upwards [htend0.eventually (gt_mem_nhds hε')] with j hj x
      exact (hκdist j x).trans_lt hj
    exact h6.continuous (Frequently.of_forall fun j => (Θ (j + 1)).continuous)
  -- points off `A` leave the neighbourhoods
  have hleave : ∀ x ∉ A, ∃ j, x ∉ V j := by
    intro x hx
    have h6 : 0 < infDist x A := (hA.isClosed.notMem_iff_infDist_pos hne).1 hx
    obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).eventually (gt_mem_nhds h6)).exists
    refine ⟨j + 1, fun h => ?_⟩
    have h7 := h2 j h
    rw [mem_thickening_iff_infDist_lt hne] at h7
    linarith
  obtain ⟨a, ha⟩ := hne
  have hκA : ∀ x ∈ A, κ x = κ a := by
    intro x hx
    have h6 : Tendsto (fun j => dist (Θ (j + 1) x) (Θ (j + 1) a)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) htend0
      obtain ⟨p, hp⟩ := h5 j
      have h7 := hp (mem_image_of_mem _ ((hVS (j + 1)).2 hx))
      have h8 := hp (mem_image_of_mem _ ((hVS (j + 1)).2 ha))
      rw [mem_ball] at h7 h8
      linarith [dist_triangle_right (Θ (j + 1) x) (Θ (j + 1) a) p]
    have h7 := ((hκ x).comp (tendsto_add_atTop_nat 1)).dist ((hκ a).comp (tendsto_add_atTop_nat 1))
    exact dist_eq_zero.1 (tendsto_nhds_unique h7 h6)
  have hκa : ∀ x, κ x = κ a ↔ x ∈ A := by
    refine fun x => ⟨fun h => ?_, hκA x⟩
    by_contra hx
    obtain ⟨j, hj⟩ := hleave x hx
    have hj' : x ∉ V (j + 1) := fun h => hj (hanti _ _ (Nat.le_succ j) h)
    have h6 : κ a ∈ closure (Θ (j + 1) '' V (j + 1)) := by
      refine mem_closure_of_tendsto (hκ a) ?_
      filter_upwards [eventually_ge_atTop (j + 1)] with i hi
      rw [← himg _ _ hi]
      exact mem_image_of_mem _ ((hVS (j + 1)).2 ha)
    rw [← (Θ (j + 1)).image_closure, ← h, hκoff (j + 1) x hj'] at h6
    exact hj (h1 j (((Θ (j + 1)).injective.mem_set_image).1 h6))
  refine ⟨κ, hκcont, ?_, ?_, κ a, hκa, ?_⟩
  · intro y
    by_cases hy : y ∈ V 0
    · -- a limit point of the preimages under the homeomorphisms
      have h6 : ∀ j, (Θ (j + 1)).symm y ∈ closure (V 0) := by
        intro j
        have h7 : y ∈ Θ (j + 1) '' V 0 := by
          rw [himg 0 (j + 1) (Nat.zero_le _)]
          exact ⟨y, hy, rfl⟩
        obtain ⟨x, hx, rfl⟩ := h7
        rw [Homeomorph.symm_apply_apply]
        exact subset_closure hx
      obtain ⟨x, -, φ, hφ, hx⟩ := hU₀c.tendsto_subseq h6
      refine ⟨x, ?_⟩
      have h7 : Tendsto (fun j => κ ((Θ (φ j + 1)).symm y)) atTop (𝓝 (κ x)) :=
        (hκcont.tendsto x).comp hx
      have h8 : Tendsto (fun j => κ ((Θ (φ j + 1)).symm y)) atTop (𝓝 y) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (htend0.comp hφ.tendsto_atTop)
        have h9 := hκdist (φ j) ((Θ (φ j + 1)).symm y)
        rwa [Homeomorph.apply_symm_apply] at h9
      exact tendsto_nhds_unique h7 h8
    · exact ⟨y, hκoff 0 y hy⟩
  · intro x hx
    exact hκoff 0 x fun h => hx (hU₀U (subset_closure h))
  · intro x y hxy
    by_cases hx : x ∈ A
    · exact Or.inr hx
    · have hy : y ∉ A := fun hy => hx ((hκa x).1 (hxy.trans (hκA y hy)))
      obtain ⟨i, hi⟩ := hleave x hx
      obtain ⟨j, hj⟩ := hleave y hy
      refine Or.inl ((Θ (max i j)).injective ?_)
      rw [← hκoff _ x fun h => hi (hanti _ _ (le_max_left _ _) h),
        ← hκoff _ y fun h => hj (hanti _ _ (le_max_right _ _) h), hxy]

end Collapse

end MathlibExt.Topology.Annulus.Internal
