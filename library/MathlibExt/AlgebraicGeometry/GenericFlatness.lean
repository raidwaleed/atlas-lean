/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
import MathlibExt.RingTheory.Flat.GenericFlatness
import MathlibExt.AlgebraicGeometry.FibreDimension

/-!
# Generic flatness for schemes

For a morphism of finite type to an integral Noetherian scheme, there is a neighbourhood of
the generic point of the target over which the morphism is flat. The ring result
`Module.Flat.exists_ne_zero_flat_localization_tensorProduct` supplies one basic open on the
target of each affine chart. A finite source cover makes the neighbourhood uniform over
the entire inverse image.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Filter
open WantedExt.AlgebraicGeometry.FibreDimension.Internal (affine_charts)
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

-- Record a witness to flatness near a source point without fixing its affine presentation.
private def FlatNear (x : X) : Prop :=
  ∃ (Z : Scheme.{u}) (i : Z ⟶ X), IsOpenImmersion i ∧ Flat (i ≫ f) ∧ x ∈ Set.range i

private lemma flat_on_open {V : Y.Opens} (h : ∀ x : X, f x ∈ V → FlatNear f x) :
    Flat (f ∣_ V) := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Flat.{u}) (Q := @RingHom.Flat)
  have := HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat.{u}) (Q := @RingHom.Flat)
  let W := f ⁻¹ᵁ V
  have hw : Flat (W.ι ≫ f) := by
    choose Z j hj hf hmem using fun x : W ↦ h x.val x.property
    let U (x : W) := W.ι ⁻¹ᵁ (j x).opensRange
    refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat) U ?_ fun x ↦ ?_
    · exact top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hmem x⟩
    · have hr : Set.range ((U x).ι ≫ W.ι) ⊆ Set.range (j x) := by
        rintro _ ⟨a, rfl⟩
        exact a.property
      let p := IsOpenImmersion.lift (j x) ((U x).ι ≫ W.ι) hr
      have hcomp : p ≫ j x = (U x).ι ≫ W.ι := IsOpenImmersion.lift_fac _ _ _
      rw [← Category.assoc, ← hcomp, Category.assoc]
      exact IsZariskiLocalAtSource.comp (P := @Flat) (hf x) p
  exact IsZariskiLocalAtTarget.of_isPullback (P := @Flat)
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 _) (g := V.ι)
      ⟨(Category.id_comp _).trans (morphismRestrict_ι f V).symm⟩) hw

-- A basic open of the target chart on which a single source chart is flat.
private lemma flat_localization {A B : CommRingCat.{u}} [IsDomain A] [IsNoetherianRing A]
    (g : A ⟶ B) (hft : g.hom.FiniteType) :
    ∃ a : A, a ≠ 0 ∧ Flat (Spec.map (CommRingCat.ofHom (algebraMap B
      (Localization.Away (g a)))) ≫ Spec.map g) := by
  let : Algebra A B := g.hom.toAlgebra
  have : Algebra.FiniteType A B := hft
  obtain ⟨a, ha, hflat⟩ := Module.Flat.exists_ne_zero_flat_localization_tensorProduct
    (A := A) (B := B) (M := B)
  let C := Localization.Away (g a)
  have hC : Module.Flat A C :=
    (Module.Flat.equiv_iff ((TensorProduct.rid B C).restrictScalars A)).mp hflat
  refine ⟨a, ha, ?_⟩
  rw [← Spec.map_comp, Flat.SpecMap_iff]
  exact (RingHom.flat_algebraMap_iff (R := A) (S := C)).mpr hC

variable [IsIntegral Y] [IsLocallyNoetherian Y] [LocallyOfFiniteType f]

private lemma flat_on_chart (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ᶠ y in 𝓝 (genericPoint Y),
      ∀ z ∈ U, f z = y → FlatNear f z := by
  obtain ⟨A, B, i, j, g, hi, hj, hx, he, hft⟩ := affine_charts f x
  have : Nonempty (Spec A) := ⟨Spec.map g hx.choose⟩
  have : IsDomain A := (affine_isIntegral_iff A).mp (isIntegral_of_isOpenImmersion j)
  have : IsNoetherianRing A := isLocallyNoetherian_Spec.mp
    (LocallyOfFiniteType.isLocallyNoetherian j)
  obtain ⟨a, ha, hflat⟩ := flat_localization g hft
  let D : Set (Spec A) := (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
  have ho : IsOpen (j '' D) := j.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen a).isOpen
  have hm : genericPoint Y ∈ j '' D :=
    (genericPoint_specializes (j ⟨⊥, Ideal.isPrime_bot⟩)).mem_open ho ⟨_, ha, rfl⟩
  refine ⟨Set.range i, i.isOpenEmbedding.isOpen_range, hx, ?_⟩
  filter_upwards [ho.mem_nhds hm] with y hy
  rintro _ ⟨b, rfl⟩ rfl
  obtain ⟨p, hp, heq⟩ := hy
  have hbp : p = Spec.map g b := j.isOpenEmbedding.injective
    (heq.trans ((congrArg (fun φ : Spec B ⟶ Y ↦ φ b) he)))
  subst p
  let C := Localization.Away (g a)
  let l := Spec.map (CommRingCat.ofHom (algebraMap B C))
  have : IsOpenImmersion l := Scheme.isOpenImmersion_SpecMap_localizationAway (g a)
  have hb : b ∈ Set.range l := by
    change b ∈ Set.range (PrimeSpectrum.comap (algebraMap B C))
    rw [PrimeSpectrum.localization_away_comap_range C (g a)]
    exact hp
  obtain ⟨c, rfl⟩ := hb
  refine ⟨_, l ≫ i, inferInstance, ?_, ⟨c, rfl⟩⟩
  rw [Category.assoc, he, ← Category.assoc]
  exact Flat.comp _ _

-- Compactness of the source gives a common neighbourhood for all charts.
private lemma eventually_flat_near [CompactSpace X] :
    ∀ᶠ y in 𝓝 (genericPoint Y), ∀ x : X, f x = y → FlatNear f x := by
  choose U ho hm h using flat_on_chart f
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hm x⟩)
  have h' : ∀ᶠ y in 𝓝 (genericPoint Y), ∀ x ∈ s, ∀ z ∈ U x, f z = y → FlatNear f z :=
    (eventually_all_finset s).mpr fun x _ ↦ h x
  filter_upwards [h'] with y hy z hz
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ z))
  exact hy x hx z hzx hz

/-- **Generic flatness for a morphism of finite type.** Let `f : X ⟶ Y` be a morphism of finite
type with `Y` integral and Noetherian. Some open neighbourhood `V` of the generic point of `Y`
has the property that the restriction of `f` from its full inverse image to `V` is flat.
There is no reducedness or irreducibility assumption on `X`.

Source: [The Stacks Project authors, *The Stacks Project* (Proposition 29.28.1,
Tag 052A)][stacks-project]. Only the conclusion on flatness of the morphism is formalized here, with
the extra assumption that the target is Noetherian. -/
theorem exists_flat_restrict_of_finiteType [QuasiCompact f] [CompactSpace Y] :
    ∃ V : Y.Opens, genericPoint Y ∈ V ∧ Flat (f ∣_ V) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  obtain ⟨V, hV, ho, hη⟩ := mem_nhds_iff.mp (eventually_flat_near f)
  exact ⟨⟨V, ho⟩, hη, flat_on_open f fun x hx ↦ hV hx x rfl⟩

end AlgebraicGeometry
