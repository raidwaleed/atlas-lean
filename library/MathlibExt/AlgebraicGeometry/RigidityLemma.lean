/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
import MathlibExt.AlgebraicGeometry.FlatDirectImageSections
import MathlibExt.AlgebraicGeometry.InvariantSchemeDescent

/-!
# The rigidity lemma

Let `S` be a connected and locally Noetherian scheme and `π : V ⟶ S` a proper flat morphism such
that every geometric fibre of `π` has only constant global functions. Let `V'` be a separated scheme
over `S` and `α : V ⟶ V'` a morphism over `S`. If `α` maps one fibre of `π` to a point, then `α`
factors through `π` (`exists_section_comp_eq`).

## Proof

Suppose that `α` maps the fibre over a point `t` of `S` to a point `v'` of `V'`. Let `U'` be an
affine open neighbourhood of `v'`. Since `π` is closed, there is an affine open neighbourhood `W` of
`t` such that `α` maps `π⁻¹(W)` to `U'`. The functions on `W` are the functions on `π⁻¹(W)`
(`FlatDirectImage.bijective_app`), and a morphism to an affine scheme is given by a homomorphism of
rings of functions. So the restriction of `α` to `π⁻¹(W)` factors through `W`. In particular, `α`
maps the fibre over every point of `W` to a point.

So the set `T` of the points `t` of `S` such that `α` maps the fibre over `t` to a point is open. It
is also closed. Let `E` be the inverse image of the diagonal of `V' ×_S V'` under
`α × α : V ×_S V ⟶ V' ×_S V'`. It is closed because `V'` is separated over `S`. A point `t` is in
`T` if and only if the fibre of `V ×_S V` over `t` is contained in `E`. The morphism from `V ×_S V`
to `S` is flat and locally of finite presentation, so it is open. Therefore the complement of `T`,
which is the image of the complement of `E`, is open.

Since `S` is connected, `T` is empty or equal to `S`. If `T = S`, then `α` factors through `π`
locally on `S`. The factorizations agree on intersections, because `π` is an epimorphism over every
open subset of `S`. So they glue.

## References

* Related work: [J. S. Milne, *Abelian Varieties* (Proposition 20.1)][milne2022abelianvarieties]
  (not read; unverified).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

namespace MathlibExt.AlgebraicGeometry.RigidityLemma

-- A morphism to an affine scheme factors through every morphism which induces an isomorphism on
-- global functions.
private theorem exists_eq_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsIso f.appTop] [IsAffine Z]
    (g : X ⟶ Z) : ∃ β : Y ⟶ Z, g = f ≫ β := by
  refine ⟨Y.toSpecΓ ≫ inv (Spec.map f.appTop) ≫ Spec.map g.appTop ≫ inv Z.toSpecΓ, ?_⟩
  rw [← Category.assoc f, Scheme.toSpecΓ_naturality, Category.assoc, IsIso.hom_inv_id_assoc,
    ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

section Local

variable {S V V' : Scheme.{u}} [IsLocallyNoetherian S] (π : V ⟶ S) [IsProper π] [Flat π]
  (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ S),
    HasConstantGlobalSections (pullback.snd π p))
include h

omit [IsLocallyNoetherian S] [IsProper π] [Flat π] in
-- The fibres are not empty.
private theorem surjective : Surjective π := ⟨fun s ↦ by
  let Ω := AlgebraicClosure (S.residueField s)
  let p : Spec (.of Ω) ⟶ S :=
    Spec.map (CommRingCat.ofHom (algebraMap (S.residueField s) Ω)) ≫ S.fromSpecResidueField s
  have := h Ω p
  have h₁ : Nontrivial Γ(pullback π p, ⊤) :=
    (HasConstantGlobalSections.bijective (f := pullback.snd π p)).1.nontrivial
  have h₂ : Nonempty ↥(pullback π p) := by
    by_contra h₂
    rw [not_nonempty_iff] at h₂
    exact not_subsingleton _ (inferInstance : Subsingleton Γ(pullback π p, ⊤))
  obtain ⟨x⟩ := h₂
  refine ⟨pullback.fst π p x, ?_⟩
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact S.fromSpecResidueField_apply s _⟩

-- Suppose that `α` maps the fibre at `t` to a point. Then `α` factors through `π` over a
-- neighbourhood of `t`.
private theorem exists_local (α : V ⟶ V') {t : S} {v' : V'} (ht : ∀ v, π v = t → α v = v') :
    ∃ W : S.Opens, t ∈ W ∧ ∃ β : (W : Scheme.{u}) ⟶ V',
      pullback.fst π W.ι ≫ α = pullback.snd π W.ι ≫ β := by
  obtain ⟨U', hU', hvU', -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Opens.mem_top v')
  let W₀ : S.Opens := ⟨(π '' (α ⁻¹ᵁ U' : Set V)ᶜ)ᶜ,
    (π.isClosedMap _ (α ⁻¹ᵁ U').isOpen.isClosed_compl).isOpen_compl⟩
  have htW₀ : t ∈ W₀ := by
    rintro ⟨v, hv, hvt⟩
    exact hv (show α v ∈ U' from (ht v hvt).symm ▸ hvU')
  obtain ⟨W, hW, htW, hWW₀⟩ := exists_isAffineOpen_mem_and_subset htW₀
  have hle : π ⁻¹ᵁ W ≤ α ⁻¹ᵁ U' := fun v hv ↦ by
    by_contra h₁
    exact hWW₀ hv ⟨v, h₁, rfl⟩
  have := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have hi : IsIso (π ∣_ W).appTop := by
    have : IsIso (π.app W) := (ConcreteCategory.isIso_iff_bijective _).2
      (FlatDirectImage.bijective_app π hW fun Ω _ _ p _ ↦ h Ω p)
    rw [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top,
      Scheme.Hom.appLE_eq_app]
    infer_instance
  have : IsAffine U' := hU'
  obtain ⟨β, hβ⟩ := exists_eq_comp (π ∣_ W) (α.resLE U' (π ⁻¹ᵁ W) hle)
  refine ⟨W, htW, β ≫ U'.ι, ?_⟩
  rw [← pullbackRestrictIsoRestrict_hom_ι, Category.assoc, ← Scheme.Hom.resLE_comp_ι α hle, hβ,
    Category.assoc, pullbackRestrictIsoRestrict_hom_morphismRestrict_assoc]

end Local

section Main

variable {S V V' : Scheme.{u}} [IsLocallyNoetherian S] (π : V ⟶ S) [IsProper π] [Flat π]
  (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ S),
    HasConstantGlobalSections (pullback.snd π p))
  (π' : V' ⟶ S) [IsSeparated π'] {α : V ⟶ V'} (hα : α ≫ π' = π)
include h hα

-- The set of the points of `S` such that `α` maps the fibre to a point is closed.
private theorem isClosed_setOf : IsClosed {t : S | ∃ v', ∀ v, π v = t → α v = v'} := by
  let ρ := pullback.fst π π ≫ π
  let m : pullback π π ⟶ pullback π' π' :=
    pullback.lift (pullback.fst π π ≫ α) (pullback.snd π π ≫ α) (by
      rw [Category.assoc, Category.assoc, hα, pullback.condition])
  let E : Set ↥(pullback π π) := m ⁻¹' Set.range (pullback.diagonal π')
  have hE : IsClosed E :=
    (pullback.diagonal π').isClosedEmbedding.isClosed_range.preimage m.continuous
  have : LocallyOfFinitePresentation π := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2
    inferInstance
  have hρ : IsOpenMap ρ := ρ.isOpenMap
  have hs := surjective π h
  convert (hρ _ hE.isOpen_compl).isClosed_compl using 1
  ext t
  constructor
  · rintro ⟨v', hv'⟩ ⟨z, hz, rfl⟩
    obtain ⟨W, hW, β, hβ⟩ := exists_local π h α hv'
    obtain ⟨z', rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := ρ) (g := W.ι) z
      ⟨ρ z, hW⟩ rfl
    refine hz ⟨(pullback.snd ρ W.ι ≫ β) z', ?_⟩
    have key (q : pullback π π ⟶ V) (hq : q ≫ π = ρ) :
        pullback.fst ρ W.ι ≫ q ≫ α = pullback.snd ρ W.ι ≫ β := by
      let l := pullback.lift (pullback.fst ρ W.ι ≫ q) (pullback.snd ρ W.ι) (by
        rw [Category.assoc, hq, pullback.condition])
      have h₁ : l ≫ pullback.fst π W.ι = pullback.fst ρ W.ι ≫ q := pullback.lift_fst _ _ _
      have h₂ : l ≫ pullback.snd π W.ι = pullback.snd ρ W.ι := pullback.lift_snd _ _ _
      rw [← Category.assoc, ← h₁, Category.assoc, hβ, ← Category.assoc, h₂]
    have h₁ : (pullback.snd ρ W.ι ≫ β) ≫ pullback.diagonal π' = pullback.fst ρ W.ι ≫ m := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Category.assoc,
          pullback.lift_fst, key _ rfl]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, Category.assoc,
          pullback.lift_snd, key _ pullback.condition.symm]
    rw [← Scheme.Hom.comp_apply, h₁, Scheme.Hom.comp_apply]
  · intro ht
    obtain ⟨v₀, rfl⟩ := hs.surj t
    refine ⟨α v₀, fun v hv ↦ ?_⟩
    obtain ⟨z, rfl, hz⟩ := Scheme.Pullback.exists_preimage_pullback v v₀ hv
    have h₁ : z ∈ E := by
      by_contra h₁
      exact ht ⟨z, h₁, (Scheme.Hom.comp_apply _ _ _).trans hv⟩
    obtain ⟨x, hx⟩ := h₁
    have h₂ : pullback.fst π' π' (m z) = pullback.snd π' π' (m z) := by
      rw [← hx, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.diagonal_fst,
        pullback.diagonal_snd]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst, pullback.lift_snd,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz] at h₂
    exact h₂

/- The rigidity lemma for a base which need not be connected: it suffices that no other open and
closed subset of `S` than `S` contains all points `t` such that `α` maps the fibre over `t` to a
point. -/
theorem Internal.exists_section_comp_eq_of_isClopen
    (hT : ∀ T : Set S, IsClopen T → (∀ t, (∃ v', ∀ v, π v = t → α v = v') → t ∈ T) →
      T = Set.univ) : ∃ α' : S ⟶ V', α' ≫ π' = 𝟙 S ∧ π ≫ α' = α := by
  have := surjective π h
  have h₁ : {t : S | ∃ v', ∀ v, π v = t → α v = v'} = Set.univ := by
    refine hT _ ⟨isClosed_setOf π h π' hα, isOpen_iff_mem_nhds.2 ?_⟩ fun _ ↦ id
    rintro t ⟨v', hv'⟩
    obtain ⟨W, hW, β, hβ⟩ := exists_local π h α hv'
    refine Filter.mem_of_superset (W.isOpen.mem_nhds hW) fun t' ht' ↦ ⟨β ⟨t', ht'⟩, ?_⟩
    rintro v rfl
    obtain ⟨z, rfl, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := π) (g := W.ι) v
      ⟨π v, ht'⟩ rfl
    rw [← Scheme.Hom.comp_apply, hβ, Scheme.Hom.comp_apply, hz]
  choose v' hv' using fun t ↦ h₁.ge (Set.mem_univ t)
  choose W hW β hβ using fun t ↦ exists_local π h α (hv' t)
  let 𝒰 : S.OpenCover := S.openCoverOfIsOpenCover W
    (.mk (eq_top_iff.2 fun t _ ↦ Opens.mem_iSup.2 ⟨t, hW t⟩))
  have he {U : Scheme.{u}} (g : U ⟶ S) : Epi (pullback.snd π g) :=
    Flat.epi_of_flat_of_surjective _
  obtain ⟨α', hα'⟩ := Scheme.Hom.exists_comp_eq_of_openCover π (fun U g _ ↦ he g) 𝒰 α β hβ
  refine ⟨α', ?_, hα'⟩
  have : Epi π := Flat.epi_of_flat_of_surjective _
  rw [← cancel_epi π, ← Category.assoc, hα', hα, Category.comp_id]

/-- **The rigidity lemma.** Let `S` be a connected and locally Noetherian scheme, and let
`π : V ⟶ S` be a proper flat morphism such that every geometric fibre has only constant global
functions: for every algebraically closed field `Ω` and every morphism `p : Spec Ω ⟶ S`, the global
functions on the pullback of `V` along `p` are the elements of `Ω` (`HasConstantGlobalSections`).
Let `π' : V' ⟶ S` be a separated morphism and `α : V ⟶ V'` a morphism over `S`. Suppose that, for
some point `s` of `S`, `α` maps all points of the fibre over `s` to one point `v'` of `V'`. Then
there is a section `α' : S ⟶ V'` of `π'` such that `α` is the composite of `π` and `α'`.

The theorem is stated for preconnected `S`; the point `s` shows that `S` is not empty.

Related work: [J. S. Milne, *Abelian Varieties* (Proposition 20.1)][milne2022abelianvarieties]
(not read; unverified). -/
theorem exists_section_comp_eq [PreconnectedSpace S] {s : S} {v' : V'}
    (hs : ∀ v, π v = s → α v = v') : ∃ α' : S ⟶ V', α' ≫ π' = 𝟙 S ∧ π ≫ α' = α :=
  Internal.exists_section_comp_eq_of_isClopen π h π' hα fun _ hT h₁ ↦
    hT.eq_univ ⟨s, h₁ s ⟨v', hs⟩⟩

end Main

end MathlibExt.AlgebraicGeometry.RigidityLemma
