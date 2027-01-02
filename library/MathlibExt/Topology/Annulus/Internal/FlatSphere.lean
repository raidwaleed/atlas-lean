/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Annulus.Internal.Collar
public import MathlibExt.Topology.Annulus.Internal.Schoenflies
public import MathlibExt.Topology.Annulus.Internal.SideFunction
import MathlibExt.Geometry.Manifold.InvarianceOfDomain
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import MathlibExt.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Contractible
/-!
# The generalized Schoenflies theorem for locally flat spheres

A continuous injection of the unit sphere of `ℝⁿ`, `n ≥ 2`, into `ℝⁿ` whose image is locally flat
extends to a homeomorphism of `ℝⁿ`. The theorem is due to M. Brown, *A proof of the generalized
Schoenflies theorem*, Bull. Amer. Math. Soc. 66 (1960), and *Locally flat imbeddings of topological
manifolds*, Ann. of Math. 75 (1962), and is formalized here.
-/

@[expose] public section

open Metric Set Filter Topology OnePoint

namespace MathlibExt.Topology.Annulus.Internal

variable {n : ℕ} [NeZero n]

private theorem reflectFirst_apply_zero (y : EuclideanSpace ℝ (Fin n)) : reflectFirst y 0 =
    -y 0 := by
  rw [reflectFirst_apply, add_smul_single_apply_zero]
  ring

private theorem flatCylinder_subset_ball (q : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    flatCylinder q r ⊆ ball q (2 * r) := by
  rintro y ⟨h1, h2⟩
  rw [mem_ball_iff_norm]
  have h3 : y - q = (flatten y - q) + y 0 • EuclideanSpace.single 0 1 := by
    rw [flatten]
    abel
  rw [h3]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  linarith

-- Around a point of `K` in a flat chart there is a collar chart for each of the two sides.
private theorem exists_isCollarChart {X : Type*} [TopologicalSpace X] {K : Set X} {s : X → ℤˣ}
    {h : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} (hK : IsFlatChart K h) {x : X}
    (hx : x ∈ h.source) (hxK : x ∈ K) {ε₀ : ℤˣ}
    (hs : ∀ᶠ y in 𝓝 x, (0 < h y 0 → s y = ε₀) ∧ (h y 0 < 0 → s y = -ε₀)) (ε : ℤˣ) :
    ∃ (h : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))) (q : EuclideanSpace ℝ (Fin n))
      (r : ℝ), IsCollarChart {y | y ∈ K ∨ s y = ε} K h q r ∧
        x ∈ h.source ∩ h ⁻¹' flatCylinder q r := by
  -- the statement for a chart whose positive side is the given side
  have key : ∀ h : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), IsFlatChart K h →
      x ∈ h.source → (∀ᶠ y in 𝓝 x, (0 < h y 0 → s y = ε) ∧ (h y 0 < 0 → s y = -ε)) →
      ∃ (q : EuclideanSpace ℝ (Fin n)) (r : ℝ), IsCollarChart {y | y ∈ K ∨ s y = ε} K h q r ∧
        x ∈ h.source ∩ h ⁻¹' flatCylinder q r := by
    intro h hK hx hs
    have h1 : h.target ∩ h.symm ⁻¹' {y | (0 < h y 0 → s y = ε) ∧ (h y 0 < 0 → s y = -ε)} ∈
        𝓝 (h x) := by
      refine inter_mem (h.open_target.mem_nhds (h.map_source hx)) ?_
      refine (h.continuousAt_symm (h.map_source hx)).preimage_mem_nhds ?_
      rw [h.left_inv hx]
      exact hs
    obtain ⟨r, hr0, hr⟩ := Metric.mem_nhds_iff.1 h1
    have h2 : flatCylinder (h x) (r / 2) ⊆ ball (h x) r := by
      have := flatCylinder_subset_ball (h x) (r / 2)
      rwa [mul_div_cancel₀ _ two_ne_zero] at this
    have hx0 : h x 0 = 0 := (hK x hx).1 hxK
    refine ⟨h x, r / 2, ⟨by positivity, fun y hy => (hr (h2 hy)).1, fun y hy _ => hK y hy, ?_⟩,
      hx, ?_⟩
    · intro y hy hyc
      have h3 := (hr (h2 hyc)).2
      rw [mem_preimage, h.left_inv hy] at h3
      constructor
      · rintro (hyK | hys)
        · exact ((hK y hy).1 hyK).ge
        · by_contra! h4
          exact (by decide : ∀ a : ℤˣ, a ≠ -a) ε (hys.symm.trans (h3.2 h4))
      · intro h4
        rcases h4.eq_or_lt with h4 | h4
        · exact Or.inl ((hK y hy).2 h4.symm)
        · exact Or.inr (h3.1 h4)
    · rw [mem_preimage]
      refine ⟨?_, ?_⟩
      · rw [flatten_of_apply_zero hx0, sub_self, norm_zero]
        positivity
      · rw [hx0, abs_zero]
        positivity
  by_cases hε : ε₀ = ε
  · subst hε
    obtain ⟨q, r, hq⟩ := key h hK hx hs
    exact ⟨h, q, r, hq⟩
  · have hε' : ε₀ = -ε := (by decide : ∀ a b : ℤˣ, a ≠ b → a = -b) ε₀ ε hε
    subst hε'
    let ρ := (reflectFirst (n := n)).toHomeomorph.toOpenPartialHomeomorph
    have h1 : ∀ y, (h.trans ρ) y = reflectFirst (h y) := fun y => rfl
    have h2 : (h.trans ρ).source = h.source := by simp [ρ]
    obtain ⟨q, r, hq⟩ := key (h.trans ρ) (by
      intro y hy
      rw [h2] at hy
      rw [h1, reflectFirst_apply_zero, neg_eq_zero]
      exact hK y hy) (by rwa [h2]) (by
      filter_upwards [hs] with y hy
      rw [h1, reflectFirst_apply_zero]
      constructor
      · intro h3
        rw [hy.2 (by linarith), neg_neg]
      · intro h3
        exact hy.1 (by linarith))
    exact ⟨_, q, r, hq⟩

-- In dimension at least two the complement of an open ball about the origin is preconnected.
theorem isPreconnected_compl_ball_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : 1 < Module.rank ℝ E) {R : ℝ} (hR : 0 < R) : IsPreconnected (ball (0 : E) R)ᶜ := by
  simpa only [closure_compl, interior_closedBall _ hR.ne'] using
    (isConnected_compl_closedBall h (0 : E) R).isPreconnected.closure

/-- The radial projection of the punctured space to the unit sphere. -/
private noncomputable def toSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : {x : E // x ≠ 0}) : sphere (0 : E) 1 := (homeomorphUnitSphereProd E x).1

private theorem continuous_toSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (toSphere : {x : E // x ≠ 0} → sphere (0 : E) 1) :=
  continuous_fst.comp (homeomorphUnitSphereProd E).continuous

private theorem eq_of_toSphere_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : {x : E // x ≠ 0}} (h : toSphere x = toSphere y) (hn : ‖(x : E)‖ = ‖(y : E)‖) :
    x = y :=
  (homeomorphUnitSphereProd E).injective (Prod.ext h (Subtype.ext
    ((homeomorphUnitSphereProd_apply_snd_coe E x).trans
      (hn.trans (homeomorphUnitSphereProd_apply_snd_coe E y).symm))))

private theorem toSphere_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : {x : E // x ≠ 0}} (h : ‖(x : E)‖ = 1) : (toSphere x : E) = x :=
  (homeomorphUnitSphereProd_apply_fst_coe E x).trans (by rw [h, inv_one, one_smul])

-- A continuous injection of the punctured space into the space is an open map.
private theorem isOpenMap_of_injective_punctured {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {b : {x : E // x ≠ 0} → E} (hb : Continuous b)
    (hbi : Function.Injective b) : IsOpenMap b :=
  Geometry.Manifold.InvarianceOfDomainWanted.invarianceOfDomain_chartedSpace
    (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E)
    (M := (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E)) rfl rfl b hb hbi

section Assemble

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- Two one-sided collars of an embedded sphere fit together to an open embedding of the punctured
-- space.
private theorem exists_isOpenEmbedding_of_collars {f : sphere (0 : E) 1 → E} (hf : Continuous f)
    (hfi : Function.Injective f) {P₁ P₂ : Set E} (hP : Disjoint P₁ P₂) {c₁ c₂ : E × ℝ → E}
    (h1c : ContinuousOn c₁ (range f ×ˢ Icc 0 1)) (h1i : InjOn c₁ (range f ×ˢ Icc 0 1))
    (h1z : ∀ x ∈ range f, c₁ (x, 0) = x)
    (h1s : ∀ p ∈ range f ×ˢ Icc (0 : ℝ) 1, 0 < p.2 → c₁ p ∈ P₁ \ range f)
    (h2c : ContinuousOn c₂ (range f ×ˢ Icc 0 1)) (h2i : InjOn c₂ (range f ×ˢ Icc 0 1))
    (h2z : ∀ x ∈ range f, c₂ (x, 0) = x)
    (h2s : ∀ p ∈ range f ×ˢ Icc (0 : ℝ) 1, 0 < p.2 → c₂ p ∈ P₂ \ range f) :
    ∃ b : {x : E // x ≠ 0} → E, IsOpenEmbedding b ∧
      (∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 → b x = f (toSphere x)) ∧
      (∀ x : {x : E // x ≠ 0}, 1 < ‖(x : E)‖ → b x ∈ P₁ \ range f) ∧
      ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ < 1 → b x ∈ P₂ \ range f := by
  classical
  let b : {x : E // x ≠ 0} → E := fun x =>
    if 1 ≤ ‖(x : E)‖ then c₁ (f (toSphere x), 1 - ‖(x : E)‖⁻¹)
    else c₂ (f (toSphere x), 1 - ‖(x : E)‖)
  have hb1 : ∀ x : {x : E // x ≠ 0}, 1 ≤ ‖(x : E)‖ →
      b x = c₁ (f (toSphere x), 1 - ‖(x : E)‖⁻¹) := fun x hx => ite_eq_left hx
  have hb2 : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ < 1 → b x = c₂ (f (toSphere x), 1 - ‖(x : E)‖) :=
    fun x hx => ite_eq_right (not_le.2 hx)
  have hpos : ∀ x : {x : E // x ≠ 0}, 0 < ‖(x : E)‖ := fun x => norm_pos_iff.2 x.2
  have hm1 : ∀ x : {x : E // x ≠ 0}, 1 ≤ ‖(x : E)‖ →
      ((f (toSphere x), 1 - ‖(x : E)‖⁻¹) : E × ℝ) ∈ range f ×ˢ Icc (0 : ℝ) 1 := fun x hx => by
    have h1 := inv_le_one_of_one_le₀ hx
    have h2 := inv_nonneg.2 (hpos x).le
    exact ⟨mem_range_self _, by constructor <;> simp only <;> linarith⟩
  have hm2 : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ ≤ 1 →
      ((f (toSphere x), 1 - ‖(x : E)‖) : E × ℝ) ∈ range f ×ˢ Icc (0 : ℝ) 1 := fun x hx => by
    have h2 := (hpos x).le
    exact ⟨mem_range_self _, by constructor <;> simp only <;> linarith⟩
  have hbS : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 → b x = f (toSphere x) := fun x hx => by
    rw [hb1 x hx.ge, hx, inv_one, sub_self, h1z _ (mem_range_self _)]
  have hbW : ∀ x : {x : E // x ≠ 0}, 1 < ‖(x : E)‖ → b x ∈ P₁ \ range f := fun x hx => by
    rw [hb1 x hx.le]
    refine h1s _ (hm1 x hx.le) ?_
    have := inv_lt_one_of_one_lt₀ hx
    simp only
    linarith
  have hbV : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ < 1 → b x ∈ P₂ \ range f := fun x hx => by
    rw [hb2 x hx]
    exact h2s _ (hm2 x hx.le) (by simp only; linarith)
  have hbc : Continuous b := by
    refine continuous_if_le continuous_const (continuous_subtype_val.norm) ?_ ?_ ?_
    · refine h1c.comp (Continuous.continuousOn ?_) fun x hx => hm1 x hx
      exact (hf.comp continuous_toSphere).prodMk (continuous_const.sub
        (continuous_subtype_val.norm.inv₀ fun x => norm_ne_zero_iff.2 x.2))
    · refine h2c.comp (Continuous.continuousOn ?_) fun x hx => hm2 x hx
      exact (hf.comp continuous_toSphere).prodMk (continuous_const.sub continuous_subtype_val.norm)
    · intro x hx
      rw [← hx, inv_one, sub_self, h1z _ (mem_range_self _), h2z _ (mem_range_self _)]
  have hbi : Function.Injective b := by
    have h1 : ∀ x y : {x : E // x ≠ 0}, 1 ≤ ‖(x : E)‖ → ‖(y : E)‖ < 1 → b x ≠ b y := by
      intro x y hx hy hxy
      obtain ⟨h2, h3⟩ := hbV y hy
      rcases hx.eq_or_lt with hx | hx
      · rw [← hxy, hbS x hx.symm] at h3
        exact h3 (mem_range_self _)
      · rw [← hxy] at h2
        exact disjoint_left.1 hP (hbW x hx).1 h2
    intro x y hxy
    rcases le_or_gt 1 ‖(x : E)‖ with hx | hx <;> rcases le_or_gt 1 ‖(y : E)‖ with hy | hy
    · rw [hb1 x hx, hb1 y hy] at hxy
      have h2 := h1i (hm1 x hx) (hm1 y hy) hxy
      simp only [Prod.mk.injEq, sub_right_inj, inv_inj] at h2
      exact eq_of_toSphere_eq (hfi h2.1) h2.2
    · exact absurd hxy (h1 x y hx hy)
    · exact absurd hxy.symm (h1 y x hy hx)
    · rw [hb2 x hx, hb2 y hy] at hxy
      have h2 := h2i (hm2 x hx.le) (hm2 y hy.le) hxy
      simp only [Prod.mk.injEq, sub_right_inj] at h2
      exact eq_of_toSphere_eq (hfi h2.1) h2.2
  exact ⟨b, .of_continuous_injective_isOpenMap hbc hbi (isOpenMap_of_injective_punctured hbc hbi),
    hbS, hbW, hbV⟩

-- An embedded sphere with a two-sided collar and bounded inner side extends to a homeomorphism
-- of the space.
private theorem exists_homeomorph_of_isOpenEmbedding [Nontrivial E] {f : sphere (0 : E) 1 → E}
    (hf : Continuous f) {V W : Set E} (hV : IsOpen V) (hW : IsOpen W) (hVW : Disjoint V W)
    (hun : V ∪ W = (range f)ᶜ) (hVb : Bornology.IsBounded V) {b : {x : E // x ≠ 0} → E}
    (hb : IsOpenEmbedding b)
    (hbS : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ = 1 → b x = f (toSphere x))
    (hbW : ∀ x : {x : E // x ≠ 0}, 1 < ‖(x : E)‖ → b x ∈ W)
    (hbV : ∀ x : {x : E // x ≠ 0}, ‖(x : E)‖ < 1 → b x ∈ V) :
    ∃ H : E ≃ₜ E, ∀ x : sphere (0 : E) 1, H x = f x := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hKc : IsCompact (range f) := isCompact_range hf
  have hnorm : ∀ x : sphere (0 : E) 1, ‖(x : E)‖ = 1 := fun x => by simp
  have hne : ∀ x : sphere (0 : E) 1, (x : E) ≠ 0 := fun x => by
    rw [← norm_pos_iff, hnorm]
    exact one_pos
  have hbS' : ∀ x : sphere (0 : E) 1, b ⟨x, hne x⟩ = f x := fun x => by
    rw [hbS _ (hnorm x)]
    congr 1
    exact Subtype.ext (toSphere_of_norm_eq_one (x := ⟨(x : E), hne x⟩) (hnorm x))
  have hbK : b '' {x | ‖(x : E)‖ = 1} = range f := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hbS x hx]
      exact mem_range_self _
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x, hne x⟩, hnorm x, hbS' x⟩
  have hcompl : range f ∪ V = Wᶜ := by
    have h1 := disjoint_left.1 hVW
    ext x
    have h2 : x ∈ V ∪ W ↔ x ∈ (range f)ᶜ := by rw [hun]
    simp only [mem_union, mem_compl_iff] at h2 ⊢
    have h3 := @h1 x
    tauto
  let B : Bicollar E :=
    { e := fun x => (b x : OnePoint E)
      V := (↑) '' V
      W := ((↑) '' (range f ∪ V))ᶜ
      isOpenEmbedding := OnePoint.isOpenEmbedding_coe.comp hb
      isOpen_V := OnePoint.isOpenMap_coe _ hV
      isOpen_W := by
        have h2 : IsClosed (range f ∪ V) := by
          rw [hcompl]
          exact hW.isClosed_compl
        rw [OnePoint.isOpen_compl_image_coe]
        exact ⟨h2, Metric.isCompact_of_isClosed_isBounded h2 (hKc.isBounded.union hVb)⟩
      disjoint := by
        rw [disjoint_compl_right_iff_subset]
        exact image_mono subset_union_right
      union_eq := by
        have h1 : (fun x : {x : E // x ≠ 0} => (b x : OnePoint E)) '' {x | ‖(x : E)‖ = 1} =
            (↑) '' range f := by
          rw [← hbK, image_image]
        have hVK : ∀ x ∈ V, x ∉ range f := fun x hx => by
          have h2 : x ∈ V ∪ W := Or.inl hx
          rwa [hun] at h2
        rw [h1]
        ext u
        simp only [mem_union, mem_compl_iff, image_union]
        constructor
        · rintro (⟨x, hx, rfl⟩ | h)
          · rintro ⟨y, hy, hyx⟩
            exact hVK x hx (OnePoint.coe_injective hyx ▸ hy)
          · exact fun h' => h (Or.inl h')
        · intro h
          by_cases h' : u ∈ (↑) '' V
          · exact Or.inl h'
          · exact Or.inr fun h'' => h''.elim h h'
      mem_V := fun x hx => ⟨b x, hbV x hx, rfl⟩
      mem_W := fun x hx => by
        rintro ⟨y, hy, hyx⟩
        have h1 : y = b x := OnePoint.coe_injective hyx
        subst h1
        rw [hcompl] at hy
        exact hy (hbW x hx) }
  obtain ⟨H, hH⟩ := B.exists_homeomorph_of_ne_infty fun x _ => coe_ne_infty _
  refine ⟨H, fun x => ?_⟩
  rw [← hbS' x]
  exact OnePoint.coe_injective (hH ⟨x, hne x⟩ (hnorm x))

end Assemble

-- Generalized Schoenflies theorem for locally flat spheres. Let `n ≥ 2` and let `f` be a
-- continuous injection of the unit sphere of `ℝⁿ` into `ℝⁿ` such that every point of its image
-- lies in the source of a flat chart of the image. Then `f` extends to a homeomorphism of `ℝⁿ`.
theorem exists_homeomorph_extending_flat_sphere (hn : 2 ≤ n)
    {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)} (hf : Continuous f)
    (hfi : Function.Injective f)
    (hflat : ∀ x ∈ range f,
      ∃ h : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        x ∈ h.source ∧ IsFlatChart (range f) h) :
    ∃ H : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, H x = f x := by
  classical
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    rw [← rank_pos_iff_nontrivial (R := ℝ)]
    exact zero_lt_one.trans hrank
  have hKc : IsCompact (range f) := isCompact_range hf
  -- the side function, equal to `1` far away
  obtain ⟨R, hR0, hKR⟩ : ∃ R : ℝ, 0 < R ∧ range f ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_ball 0
    exact ⟨max R 1, lt_max_of_lt_right one_pos, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨s, hs, hs', hsR⟩ : ∃ s : EuclideanSpace ℝ (Fin n) → ℤˣ, ContinuousOn s (range f)ᶜ ∧
      (∀ h : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
        IsFlatChart (range f) h → ∀ x ∈ h.source, x ∈ range f → ∃ ε : ℤˣ, ∀ᶠ y in 𝓝 x,
          (0 < h y 0 → s y = ε) ∧ (h y 0 < 0 → s y = -ε)) ∧ ∀ x ∉ ball 0 R, s x = 1 := by
    obtain ⟨s, hs, hs'⟩ := exists_side_function hKc.isClosed hflat
    have h1 : (ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ⊆ (range f)ᶜ := compl_subset_compl.2 hKR
    obtain ⟨a, ha⟩ : ∃ a, a ∉ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      obtain ⟨a, ha⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) hR0.le
      exact ⟨a, by simp [ha]⟩
    refine ⟨fun x => s a * s x, continuousOn_const.mul hs, ?_, ?_⟩
    · intro h hh x hx hxK
      obtain ⟨ε, hε⟩ := hs' h hh x hx hxK
      refine ⟨s a * ε, ?_⟩
      filter_upwards [hε] with y hy
      refine ⟨fun h1 => by rw [hy.1 h1], fun h1 => by rw [hy.2 h1, mul_neg]⟩
    · intro x hx
      have h2 := (isPreconnected_compl_ball_zero hrank hR0).constant (hs.mono h1) hx ha
      simp only [h2]
      exact Int.units_mul_self _
  -- the two one-sided collars
  have hcollar : ∀ ε : ℤˣ, ∃ c : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n),
      ContinuousOn c (range f ×ˢ Icc 0 1) ∧ InjOn c (range f ×ˢ Icc 0 1) ∧
        (∀ x ∈ range f, c (x, 0) = x) ∧
        ∀ p ∈ range f ×ˢ Icc (0 : ℝ) 1, 0 < p.2 → c p ∈ {x | s x = ε} \ range f := by
    intro ε
    obtain ⟨c, h1, h2, h3, h4⟩ := exists_collar (C := {y | y ∈ range f ∨ s y = ε}) hKc (by
      intro x hxK
      obtain ⟨h, hx, hh⟩ := hflat x hxK
      obtain ⟨ε₀, hε₀⟩ := hs' h hh x hx hxK
      exact exists_isCollarChart hh hx hxK hε₀ ε)
    refine ⟨c, h1, h2, h3, fun p hp hp0 => ?_⟩
    obtain ⟨h5, h6⟩ := h4 p hp hp0
    exact ⟨h5.resolve_left h6, h6⟩
  obtain ⟨c₁, h1c, h1i, h1z, h1s⟩ := hcollar 1
  obtain ⟨c₂, h2c, h2i, h2z, h2s⟩ := hcollar (-1)
  have hneg : ∀ x, s x = 1 → s x = -1 → False := fun x h1 h2 =>
    (by decide : (1 : ℤˣ) ≠ -1) (h1.symm.trans h2)
  obtain ⟨b, hb, hbS, hbW, hbV⟩ := exists_isOpenEmbedding_of_collars hf hfi
    (P₁ := {x | s x = 1}) (P₂ := {x | s x = -1}) (disjoint_left.2 hneg) h1c h1i h1z h1s h2c h2i
    h2z h2s
  have hside : ∀ ε : ℤˣ, IsOpen ({x | s x = ε} \ range f) := fun ε => by
    have h1 := hs.isOpen_inter_preimage hKc.isClosed.isOpen_compl (isOpen_discrete {ε})
    rwa [inter_comm] at h1
  refine exists_homeomorph_of_isOpenEmbedding hf (hside (-1)) (hside 1)
    (disjoint_left.2 fun x h1 h2 => hneg x h2.1 h1.1) ?_ ?_ hb hbS hbW hbV
  · rw [← union_sdiff_distrib, compl_eq_univ_sdiff]
    congr 1
    refine eq_univ_of_forall fun x => ?_
    rcases Int.units_eq_one_or (s x) with h | h
    · exact Or.inr h
    · exact Or.inl h
  · refine (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).subset fun x hx => ?_
    by_contra h3
    exact hneg x (hsR x h3) hx.1

end MathlibExt.Topology.Annulus.Internal
