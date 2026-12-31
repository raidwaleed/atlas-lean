/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Morphisms from universally closed schemes of finite type to affine schemes

Let `k` be a field, `X` a `k`-scheme whose structure morphism is universally closed and locally of
finite type (for example a proper `k`-scheme), `Y` an affine `k`-scheme and `h : X ⟶ Y` a
`k`-morphism.

* `AlgebraicGeometry.finite_range_of_isProper_of_isAffine`: the image of `h` is a finite set of
  closed points of `Y`;
* `AlgebraicGeometry.exists_range_eq_singleton_of_isProper_of_isAffine`: if `X` is connected, the
  image of `h` is a single closed point;
* `AlgebraicGeometry.eq_comp_of_range_subset_range`: if `X` is reduced, `Y` is any `k`-scheme
  (not necessarily affine) and `h` maps `X` into the image of a `k`-rational point
  `p : Spec k ⟶ Y`, then `h` factors as `X ⟶ Spec k ⟶ Y` through `p`; with the previous
  statement this applies when `X` is connected and the single point of the image is `k`-rational.

For the first statement, `h` is universally closed, hence so is the map from the
scheme-theoretic image `Z` of `h` to `Spec k`; as `Z` is affine, `Γ(Z)` is integral over `k`, so
every point of `Z` is closed. Since `X` is Noetherian, it has finitely many irreducible
components, and each one maps onto a single (generic, hence closed) point of `Z`. For the last
one, after replacing `Y` by an affine open neighbourhood of the rational point, a global section
that vanishes at the rational point pulls back to a section of the reduced scheme `X` vanishing at
every point, hence to zero. Neither separatedness of `X` nor finiteness of `Y` over `k` is
needed. Conrad's "any map from a proper `k`-scheme to an affine `k`-scheme of finite type has
finite image" (B. Conrad, *Semistable reduction for abelian varieties*, Stanford seminar notes,
2011, Example 2.4) is the special case where `X` is proper and `Y` is of finite type over `k`, and
the last statement is the vanishing in the proof of his Theorem 3.1.
-/

@[expose] public section

open CategoryTheory Limits Topology

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- Let `k` be a field, `X` a `k`-scheme whose structure morphism is universally closed and
locally of finite type, `Y` an affine `k`-scheme and `h : X ⟶ Y` a `k`-morphism. Then the image of
`h` is a finite set of closed points of `Y`. Conrad's statement for a proper `k`-scheme `X` and an
affine `k`-scheme `Y` of finite type (Example 2.4) is a special case. -/
theorem finite_range_of_isProper_of_isAffine (sX : X ⟶ Spec (CommRingCat.of k))
    (sY : Y ⟶ Spec (CommRingCat.of k)) [UniversallyClosed sX] [LocallyOfFiniteType sX]
    [IsAffine Y] (h : X ⟶ Y) (hh : h ≫ sY = sX) :
    (Set.range h).Finite ∧ ∀ y ∈ Set.range h, IsClosed ({y} : Set Y) := by
  have : UniversallyClosed (h ≫ sY) := by rw [hh]; infer_instance
  have : UniversallyClosed h := UniversallyClosed.of_comp_of_isSeparated h sY
  set i := h.imageι
  set t := h.toImage
  have hti : t ≫ i = h := h.toImage_imageι
  have : UniversallyClosed (t ≫ i) := by rw [hti]; infer_instance
  have : UniversallyClosed t := UniversallyClosed.of_comp_of_isSeparated t i
  have : Surjective t := Surjective.of_universallyClosed_of_isDominant t
  have : IsAffine h.image := isAffine_of_isAffineHom i
  have : UniversallyClosed (t ≫ i ≫ sY) := by
    rw [← Category.assoc, hti, hh]
    infer_instance
  have : UniversallyClosed (i ≫ sY) := UniversallyClosed.of_comp_surjective t (i ≫ sY)
  -- `Γ(image)` is integral over `k`, so every point of the image is closed.
  have hint := isIntegral_appTop_of_universallyClosed (i ≫ sY)
  let φ : k →+* Γ(h.image, ⊤) :=
    ((i ≫ sY).appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hφ : φ.IsIntegral :=
    RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2) hint
  have hmax : ∀ P : PrimeSpectrum Γ(h.image, ⊤), P.asIdeal.IsMaximal := by
    intro P
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap φ hφ P.asIdeal ?_
    rw [Ideal.eq_bot_of_prime (Ideal.comap φ P.asIdeal)]
    exact Ideal.bot_isMaximal
  have hcl : ∀ z : h.image, IsClosed ({z} : Set h.image) := by
    intro z
    have h1 : IsClosed ({h.image.isoSpec.hom z} : Set (Spec Γ(h.image, ⊤))) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (hmax _)
    have h2 := h.image.isoSpec.inv.isClosedEmbedding.isClosedMap _ h1
    rw [Set.image_singleton, ← Scheme.Hom.comp_apply, Iso.hom_inv_id] at h2
    exact h2
  have : T1Space h.image := ⟨hcl⟩
  -- `X` is a Noetherian space, so it has finitely many irreducible components, and each one
  -- maps to a single point of the image.
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : CompactSpace X := compactSpace_of_universallyClosed sX
  have : IsNoetherian X := ⟨⟩
  have hZ : (Set.univ : Set h.image).Finite := by
    refine (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)).biUnion
      (t := fun C => t '' C) (fun C hC => ?_) |>.subset ?_
    · have hirr : IsIrreducible (t '' C) := hC.1.image t t.continuous.continuousOn
      obtain ⟨η, hη⟩ := QuasiSober.sober hirr.closure isClosed_closure
      refine (Set.finite_singleton η).subset fun z hz => ?_
      have hη' : closure ({η} : Set h.image) = closure (t '' C) := hη
      rw [closure_singleton] at hη'
      rw [hη']
      exact subset_closure hz
    · intro z _
      obtain ⟨x, rfl⟩ := t.surjective z
      obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {x}
        isIrreducible_singleton
      exact Set.mem_biUnion hC ⟨x, hxC rfl, rfl⟩
  have hrange : Set.range h = i '' Set.univ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨t x, trivial, by rw [← Scheme.Hom.comp_apply, hti]⟩
    · rintro ⟨z, -, rfl⟩
      obtain ⟨x, rfl⟩ := t.surjective z
      exact ⟨x, by rw [← Scheme.Hom.comp_apply, hti]⟩
  refine ⟨hrange ▸ hZ.image _, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hc : IsClosed (i '' {t x}) := i.isClosedEmbedding.isClosedMap _ (hcl _)
  rwa [Set.image_singleton, ← Scheme.Hom.comp_apply, hti] at hc

/-- Let `k` be a field, `X` a connected `k`-scheme whose structure morphism is universally closed
and locally of finite type, `Y` an affine `k`-scheme and `h : X ⟶ Y` a `k`-morphism. Then the image
of `h` is a single closed point of `Y`. The case of a connected proper `k`-scheme `X` and an affine
`k`-scheme `Y` of finite type is a special case. -/
theorem exists_range_eq_singleton_of_isProper_of_isAffine (sX : X ⟶ Spec (CommRingCat.of k))
    (sY : Y ⟶ Spec (CommRingCat.of k)) [UniversallyClosed sX] [LocallyOfFiniteType sX]
    [IsAffine Y] [ConnectedSpace X] (h : X ⟶ Y) (hh : h ≫ sY = sX) :
    ∃ y : Y, Set.range h = {y} ∧ IsClosed ({y} : Set Y) := by
  obtain ⟨hfin, hcl⟩ := finite_range_of_isProper_of_isAffine sX sY h hh
  obtain ⟨x⟩ : Nonempty X := inferInstance
  refine ⟨h x, ?_, hcl _ ⟨x, rfl⟩⟩
  have hconn : _root_.IsPreconnected (Set.range h) := isPreconnected_range h.continuous
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨x, rfl⟩, fun y hy => ?_⟩
  by_contra hne
  have hrest : IsClosed (Set.range h \ {h x}) := by
    have hfin' : (Set.range h \ {h x}).Finite := hfin.subset Set.sdiff_subset
    rw [← Set.biUnion_of_singleton (Set.range h \ {h x})]
    exact hfin'.isClosed_biUnion fun z hz => hcl z hz.1
  obtain ⟨w, hw, hw'⟩ := isPreconnected_closed_iff.mp hconn {h x} (Set.range h \ {h x})
    (hcl _ ⟨x, rfl⟩) hrest (fun z hz => by
      by_cases hzx : z = h x
      · exact Or.inl hzx
      · exact Or.inr ⟨hz, hzx⟩)
    ⟨h x, ⟨x, rfl⟩, rfl⟩ ⟨y, hy, hy, hne⟩
  exact hw'.2.2 hw'.1

/-- Let `k` be a field, `X` a reduced `k`-scheme, `Y` a `k`-scheme, `p : Spec k ⟶ Y` a
`k`-rational point of `Y` and `h : X ⟶ Y` a `k`-morphism whose image is contained in the image of
`p`. Then `h` factors through `p`: `h = sX ≫ p`. The case of an affine `k`-scheme `Y` is a special
case. -/
theorem eq_comp_of_range_subset_range [IsReduced X]
    (sX : X ⟶ Spec (CommRingCat.of k)) (sY : Y ⟶ Spec (CommRingCat.of k)) (h : X ⟶ Y)
    (hh : h ≫ sY = sX) (p : Spec (CommRingCat.of k) ⟶ Y) (hp : p ≫ sY = 𝟙 _)
    (hrange : Set.range h ⊆ Set.range p) : h = sX ≫ p := by
  have happ : ∀ {A B C : Scheme} (f : A ⟶ B) (g : B ⟶ C) (r : Γ(C, ⊤)),
      (f ≫ g).appTop.hom r = f.appTop.hom (g.appTop.hom r) := by
    intro A B C f g r
    rw [Scheme.Hom.comp_appTop]
    rfl
  -- The statement for an affine target.
  have aff : ∀ {Y : Scheme.{u}} [IsAffine Y] (sY : Y ⟶ Spec (CommRingCat.of k)) (h : X ⟶ Y),
      h ≫ sY = sX → ∀ (p : Spec (CommRingCat.of k) ⟶ Y), p ≫ sY = 𝟙 _ →
      Set.range h ⊆ Set.range p → h = sX ≫ p := by
    intro Y _ sY h hh p hp hrange
    have hps : ∀ c, p.appTop.hom (sY.appTop.hom c) = c := by
      intro c
      rw [← happ, hp, Scheme.Hom.id_appTop]
      rfl
    apply ext_of_isAffine
    ext a
    set c := p.appTop.hom a
    have hd : h.appTop.hom (a - sY.appTop.hom c) = 0 := by
      rw [← basicOpen_eq_bot_iff, eq_bot_iff]
      intro x hx
      rw [← Scheme.preimage_basicOpen_top] at hx
      obtain ⟨z, hz⟩ := hrange ⟨x, rfl⟩
      change h x ∈ Y.basicOpen (a - sY.appTop.hom c) at hx
      rw [← hz, ← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, map_sub, hps,
        sub_self, Scheme.basicOpen_zero] at hx
      exact hx.elim
    have : h.appTop.hom a = h.appTop.hom (sY.appTop.hom c) := by
      rw [map_sub, sub_eq_zero] at hd
      exact hd
    rw [this, ← happ, hh]
    change sX.appTop.hom c = (sX ≫ p).appTop.hom a
    rw [happ]
  -- Reduce to an affine open neighbourhood of the rational point.
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  obtain ⟨U₀, hU, hpz, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show p z ∈ (⊤ : Y.Opens) from trivial)
  let U : Y.Opens := U₀
  have : IsAffine U := hU
  have hpU : Set.range p ⊆ Set.range U.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim w z]
    exact hpz
  let p' := IsOpenImmersion.lift U.ι p hpU
  let h' := IsOpenImmersion.lift U.ι h (hrange.trans hpU)
  have hp'fac : p' ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  have hh'fac : h' ≫ U.ι = h := IsOpenImmersion.lift_fac _ _ _
  have key : h' = sX ≫ p' := by
    refine aff (U.ι ≫ sY) h' ?_ p' ?_ ?_
    · rw [← Category.assoc, hh'fac, hh]
    · rw [← Category.assoc, hp'fac, hp]
    · rintro _ ⟨x, rfl⟩
      obtain ⟨w, hw⟩ := hrange ⟨x, rfl⟩
      refine ⟨w, U.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hp'fac, hh'fac, hw]
  rw [← hh'fac, key, Category.assoc, hp'fac]

end AlgebraicGeometry
