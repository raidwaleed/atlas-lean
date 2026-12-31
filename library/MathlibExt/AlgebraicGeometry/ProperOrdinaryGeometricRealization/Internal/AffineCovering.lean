/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.AffineCompactCriterion
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.AffineCoveringTests
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.CellCoveringExact
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.CellDiagram
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.CompactTestSums
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.ModulePoint
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryLineComparison

/-!
# Affine étale coverings and sections of associated modules

The covering resolution of the affine étale site, and the sections of associated modules on affine
tests.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Gluing sections on a disjoint union of étale tests

The component inclusions are an étale covering. Any two distinct components have empty
overlap, where all module sections agree because the ring of sections is trivial. Thus lifts
of a section on the individual components combine to one lift on the disjoint union.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {R : Sheaf X.smallEtaleTopology RingCat.{u}}
    (M : SheafOfModules.{u} R)

/- The forgetful functor from the small étale site of `X` to schemes. -/
abbrev forgetEtale (X : Scheme.{u}) := Scheme.Etale.forget X ⋙ Over.forget X

/- The underlying presheaf of sets of `M`. -/
abbrev elements : X.Etaleᵒᵖ ⥤ Type u := M.val.presheaf ⋙ forget AddCommGrpCat

/- The sets of sections of `M` form a sheaf for the étale topology. -/
theorem elements_sheaf : Presieve.IsSheaf X.smallEtaleTopology (elements M) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    (((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj
      ((SheafOfModules.toSheaf R).obj M)).property)

/- Two sections over an empty étale scheme are equal. -/
theorem empty_equal (W : X.Etale) (hw : IsEmpty W.left)
    (x y : (elements M).obj (op W)) : x = y := by
  let U : Empty → X.Etale := Empty.elim
  let f : ∀ i, U i ⟶ W := fun i => i.elim
  have h : Sieve.ofArrows U f ∈ X.smallEtaleTopology W := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext z
    exact (hw.false z).elim
  apply (elements_sheaf M _ h).isSeparatedFor.ext
  intro V g hg
  obtain ⟨_, _, _, ⟨i⟩, _⟩ := hg
  exact i.elim

variable {ι : Type u} {W : X.Etale} (Z : ι → X.Etale) (f : ∀ i, Z i ⟶ W)

/- The disjoint union of the `Z i`. -/
abbrev total (Z : ι → X.Etale) := ∐ fun i => (Z i).left

private abbrev sumOver : total Z ⟶ W.left := Sigma.desc (fun i => (f i).left)

private instance sum_etale : Etale (sumOver Z f) :=
  IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun i => inferInstanceAs (Etale (f i).left))

private def unionTest : X.Etale :=
  letI : Etale W.hom := W.prop
  Scheme.Etale.mk (sumOver Z f ≫ W.hom)

private def unionMap : unionTest Z f ⟶ W := MorphismProperty.Over.homMk (sumOver Z f) rfl

private def injection (i : ι) : Z i ⟶ unionTest Z f :=
  MorphismProperty.Over.homMk (Sigma.ι (fun j => (Z j).left) i) (by
    change Sigma.ι (fun j => (Z j).left) i ≫ Sigma.desc (fun j => (f j).left) ≫ W.hom = _
    rw [Sigma.ι_comp_desc_assoc, MorphismProperty.Over.w])

private theorem injection_union (i : ι) : injection Z f i ≫ unionMap Z f = f i :=
  (forgetEtale X).map_injective (Sigma.ι_comp_desc (fun j => (f j).left) i)

private theorem cover :
    Sieve.ofArrows Z (injection Z f) ∈ X.smallEtaleTopology (unionTest Z f) := by
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact (sigmaOpenCover (fun j => (Z j).left)).iUnion_range

private theorem compatible (x : ∀ i, (elements M).obj (op (Z i))) :
    Presieve.Arrows.Compatible (elements M) (injection Z f) x := by
  intro i j V a b h
  have e : a.left ≫ Sigma.ι (fun k => (Z k).left) i = b.left ≫ Sigma.ι (fun k => (Z k).left) j :=
    (forgetEtale X).congr_map h
  by_cases hij : i = j
  · subst j
    have he : a = b := by
      apply (forgetEtale X).map_injective
      change a.left = b.left
      exact (cancel_mono (Sigma.ι (fun k => (Z k).left) i)).1 e
    rw [he]
  · exact empty_equal M V (isEmpty_of_commSq_sigmaι_of_ne ⟨e⟩ hij) _ _

private theorem glue (x : ∀ i, (elements M).obj (op (Z i))) :
    ∃! y : (elements M).obj (op (unionTest Z f)),
      ∀ i, (elements M).map (injection Z f i).op y = x i :=
  (Presieve.isSheafFor_arrows_iff _ _).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (elements_sheaf M _ (cover Z f)))
    x (compatible M Z f x)

variable {M} {N : SheafOfModules.{u} R}

private theorem glue_lift (q : M ⟶ N) (y : N.val.obj (op W))
    (h : ∀ i, ∃ x : M.val.obj (op (Z i)),
      (q.val.app _).hom x = (N.val.map (f i).op).hom y) :
    ∃ x : M.val.obj (op (unionTest Z f)),
      (q.val.app _).hom x = (N.val.map (unionMap Z f).op).hom y := by
  choose x hx using h
  obtain ⟨z, hz, _⟩ := glue M Z f x
  refine ⟨z, ?_⟩
  let v (i : ι) : (elements N).obj (op (Z i)) := (N.val.map (f i).op).hom y
  apply (glue N Z f v).unique
  · intro i
    refine (PresheafOfModules.naturality_apply q.val (injection Z f i).op z).symm.trans ?_
    exact (congrArg (q.val.app _).hom (hz i)).trans (hx i)
  · intro i
    change ((elements N).map (unionMap Z f).op ≫ (elements N).map (injection Z f i).op) y =
      (elements N).map (f i).op y
    rw [← Functor.map_comp, ← op_comp, injection_union]

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Local lifts over a single affine étale cover

Use surjectivity of the stalks of an epimorphism to lift a section over a covering sieve.
On an affine test, choose finitely many affine neighbourhoods in this sieve, then glue the
lifts over their disjoint union. The resulting map is surjective and étale.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.ModulePoint

universe u

variable {X : Scheme.{u}} {R : Sheaf X.smallEtaleTopology RingCat.{u}}
    {M N : SheafOfModules.{u} R} (q : M ⟶ N) [Epi q]

private theorem lifts_locally : Presheaf.IsLocallySurjective X.smallEtaleTopology
    ((PresheafOfModules.toPresheaf R.obj).map q.val) := by
  apply (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointly_reflect_isLocallySurjective
  intro p
  have h := (ModuleCat.epi_iff_surjective ((stalk R p.obj).map q)).mp inferInstance
  intro y
  obtain ⟨z, hz⟩ := h y
  obtain ⟨U, x, t, rfl⟩ := representative R p.obj M z
  refine ⟨germModule R p.obj M U x t, ?_⟩
  exact (p.obj.toPresheafFiber_naturality_apply ((PresheafOfModules.toPresheaf R.obj).map q.val)
    U x t).trans ((germ_natural R p.obj q U x t).symm.trans hz)

variable {W : X.Etale} (S : Sieve W) (hs : S ∈ X.smallEtaleTopology W)

include hs in
private theorem point_neighbourhood (x : W.left) : ∃ (U : X.Etale) (f : U ⟶ W),
    IsAffine U.left ∧ S f ∧ x ∈ Set.range f.left := by
  obtain ⟨𝒰, h𝒰, h, hS⟩ := (Scheme.mem_smallGrothendieckTopology W S).mp hs
  obtain ⟨i, z, hz⟩ := 𝒰.exists_eq x
  have he : ∃ (V : X.Etale) (g : V ⟶ W) (y : V.left), S g ∧ g.left y = x := by
    refine ⟨_, _, z, hS _ _ ⟨i⟩, hz⟩
  obtain ⟨V, g, y, hg, hy⟩ := he
  obtain ⟨A, j, hj, ⟨v, hv⟩, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := y) (U := ⊤) (by simp)
  have := V.prop
  let U := Scheme.Etale.mk (j ≫ V.hom)
  let a : U ⟶ V := MorphismProperty.Over.homMk j rfl
  refine ⟨U, a ≫ g, inferInstanceAs (IsAffine (Spec A)), S.downward_closed hg a, v, ?_⟩
  change g.left (j v) = x
  rw [hv, hy]

include hs in
private theorem finite_refinement [IsAffine W.left] : ∃ (ι : Type u) (_ : Finite ι)
    (Z : ι → X.Etale) (f : ∀ i, Z i ⟶ W), (∀ i, IsAffine (Z i).left) ∧
      (∀ i, S (f i)) ∧ (⋃ i, Set.range (f i).left) = Set.univ := by
  choose Z f ha hf hx using point_neighbourhood S hs
  let U (x : W.left) := Set.range (f x).left
  have ho (x : W.left) : IsOpen (U x) := (f x).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨t, inferInstance, fun i => Z i.val, fun i => f i.val, fun i => ha i.val,
    fun i => hf i.val, Set.eq_univ_of_forall ?_⟩
  intro y
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxy⟩

private theorem lift_on_affine [IsAffine W.left] (y : N.val.obj (op W)) :
    ∃ (U : X.Etale) (f : U ⟶ W), IsAffine U.left ∧ Surjective f.left ∧
      ∃ x : M.val.obj (op U), (q.val.app _).hom x = (N.val.map f.op).hom y := by
  let b := (PresheafOfModules.toPresheaf R.obj).map q.val
  have hb := lifts_locally q
  have hs := Presheaf.imageSieve_mem X.smallEtaleTopology b (U := op W) y
  obtain ⟨ι, hι, Z, f, ha, hf, hu⟩ := finite_refinement _ hs
  exact ⟨unionTest Z f, unionMap Z f, inferInstanceAs (IsAffine (total Z)),
    Surjective.sigmaDesc_of_union_range_eq_univ hu, glue_lift Z f q y hf⟩

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Scalar extension for affine étale coverings

The section ring on a fibre product is the extension of scalars of the section ring on the
original test. We keep the structure over the original base, and record the reflection of
exactness for the resulting change of rings when the cover is surjective.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open scoped AlgebraicGeometry TensorProduct ChangeOfRings

universe u

section Rings

variable {R S A B : CommRingCat.{u}}

/- The ring `A`, as a module over `R` through `f`. -/
abbrev moduleOf (f : R ⟶ A) := (ModuleCat.restrictScalars f.hom).obj (ModuleCat.of A A)

/- Base change along `f`, followed by restriction of scalars back to `R`. -/
abbrev baseExtension (f : R ⟶ S) : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  ModuleCat.extendScalars f.hom ⋙ ModuleCat.restrictScalars f.hom

variable {f : R ⟶ S} {g : R ⟶ A} {a : S ⟶ B} {b : A ⟶ B} (h : IsPushout f g a b)

include h in
private theorem exists_extension : ∃ e : (baseExtension f).obj (moduleOf g) ≅ moduleOf (f ≫ a),
    ∀ (x : S) (y : A), e.hom.hom (x ⊗ₜ[R,f.hom] (show moduleOf g from y)) = a.hom x * b.hom y := by
  let fs := f.hom.toAlgebra
  let ga := g.hom.toAlgebra
  let sa := a.hom.toAlgebra
  let ab := b.hom.toAlgebra
  let rb := (f ≫ a).hom.toAlgebra
  have h₁ : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' rfl
  have h₂ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom h.w)
  have hp : Algebra.IsPushout R S A B := CommRingCat.isPushout_iff_isPushout.mp h
  let e := Algebra.IsPushout.equiv R S A B
  let i : ModuleCat.of R (S ⊗[R] A) ≅ ModuleCat.of R B :=
    (e.toLinearEquiv.restrictScalars R).toModuleIso
  refine ⟨i, fun x y => ?_⟩
  change e (x ⊗ₜ[R] y) = _
  exact Algebra.IsPushout.equiv_tmul _ _ _ _ x y

end Rings

private theorem exact_of_image {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]
    (F : A ⥤ D) [F.Additive] [F.ReflectsIsomorphisms] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (S : ShortComplex A) (h : (S.map F).Exact) : S.Exact := by
  have hz := ((ShortComplex.exact_iff_isZero_homology _).mp h).of_iso (S.mapHomologyIso F).symm
  have hm : IsIso (F.map (0 : S.homology ⟶ S.homology)) := by
    rw [hz.eq_of_src (F.map (0 : S.homology ⟶ S.homology)) (𝟙 _)]
    infer_instance
  have hi : IsIso (0 : S.homology ⟶ S.homology) := isIso_of_reflects_iso _ F
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero,
    ← cancel_mono (0 : S.homology ⟶ S.homology), Category.id_comp, zero_comp]

/- The functor `baseExtension f` is additive. -/
instance baseExtension_additive {R S : CommRingCat.{u}} (f : R ⟶ S) :
    (baseExtension f).Additive := by
  have ha : (ModuleCat.extendScalars.{u, u, u} f.hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj f.hom).isLeftAdjoint
  have hb : PreservesBinaryBiproducts (baseExtension f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

private theorem reflect_change {R S : CommRingCat.{u}} (f : R ⟶ S) (hf : f.hom.FaithfullyFlat)
    (K : ShortComplex (ModuleCat.{u} R)ᵒᵖ) (h : (K.map (baseExtension f).op).Exact) :
    K.Exact := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf.flat
  have := ModuleCat.reflectsIsomorphisms_extendScalars_of_faithfullyFlat hf
  rw [← ShortComplex.exact_unop_iff]
  exact exact_of_image (baseExtension f) K.unop h.unop

variable {B V : Scheme.{u}} [IsAffine B] [IsAffine V] (p : V ⟶ B) [Etale p]

private theorem pushout (U : Tests B) : IsPushout p.appTop (leg U).appTop (first p U).appTop
    (second p U).appTop := isPushout_appTop_of_isPullback (square p U)

/- The functions on the test `U`, base-changed along `p`. -/
abbrev sectionsChanged (U : Tests B) := (baseExtension p.appTop).obj (moduleOf (leg U).appTop)

/- Base-changed functions on `U` are the functions on `step p U`, by `x ⊗ y ↦ x * y`. -/
theorem change_exists (U : Tests B) : ∃ e : sectionsChanged p U ≅ moduleOf (leg (step p U)).appTop,
    ∀ (x : Γ(V, ⊤)) (y : Γ(base U, ⊤)),
      e.hom.hom (x ⊗ₜ[Γ(B, ⊤),p.appTop.hom] (show moduleOf (leg U).appTop from y)) =
        (first p U).appTop.hom x * (second p U).appTop.hom y := by
  have h : (leg (step p U)).appTop = p.appTop ≫ (first p U).appTop := by
    rw [← Scheme.Hom.comp_appTop, first_over]
  rw [h]
  exact exists_extension (pushout p U)

/- The comparison map given by `change_exists p U`. -/
def change (U : Tests B) := (change_exists p U).choose

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Finite support of sections on affine étale tests

The finite refinement property of the affine tests gives finite support for morphisms from
their cells, and preservation of direct sums by evaluation at them.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SumSections
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.FiniteSupport
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.StrictModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction

universe u

variable {X : Scheme.{u}} {R : Sheaf X.smallEtaleTopology RingCat.{u}}
    {I : Type u} (V : I → SheafOfModules.{u} R) {M : SheafOfModules.{u} R}
    (ι : ∀ i, V i ⟶ M) (h : IsColimit (Cofan.mk M ι))

private theorem finite_etale (W : X.Etale) [IsAffine W.left] :
    FiniteRefinements.{u} X.smallEtaleTopology W := by
  intro S hs
  obtain ⟨J, hJ, Z, f, -, hf, hu⟩ := finite_refinement S hs
  exact ⟨J, Fintype.ofFinite J, Z, f, hf, (Scheme.ofArrows_mem_smallEtaleTopology_iff f).2 hu⟩

include h in
/- Maps from the free cell on an affine étale scheme to a coproduct have finite support. -/
theorem cell_supported (W : X.Etale) [IsAffine W.left] (f : cell R W ⟶ M) : Supported ι f := by
  obtain ⟨s, hs⟩ := finite_on V ι h (finite_etale W) (sections R W M f)
  refine ⟨s, fun a ha => (sections R W M).injective ?_⟩
  rw [sections_post, sections_zero, hs a ha]

private theorem unit_supported [IsAffine X] (P : ObjectProperty (SheafOfModules.{u} R)) :
    SectionFinite.{_, _, u} P (SheafOfModules.unit R) := by
  intro J V M ι h _ f
  have : IsAffine (Scheme.Etale.mk (𝟙 X)).left := inferInstanceAs (IsAffine X)
  have e := (cell_supported V ι h _ ((unitCell R).inv ≫ f)).pre (unitCell R).hom
  rwa [Iso.hom_inv_id_assoc] at e

private theorem preserves_eval (R : Sheaf X.smallEtaleTopology RingCat.{u}) (W : X.Etale)
    [IsAffine W.left] (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (SheafOfModules.evaluation.{u} R (op W)) :=
  eval_sums R (finite_etale W) I

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Direct sums of affine associated modules

On an affine étale test the comparison with the Zariski inverse image preserves coproducts:
the test is quasi-compact, so that taking its sections commutes with sums. The affine tests
detect isomorphisms of sheaves, giving the same conclusion for the associated module functor.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SumSections (FiniteRefinements)

universe u

private theorem zariski_finite (X : Type u) [TopologicalSpace X] [CompactSpace X] :
    FiniteRefinements.{u} (Opens.grothendieckTopology X) ⊤ := by
  classical
  intro S h
  choose U f hf hx using (fun x : X => h x trivial)
  let V (x : X) : Set X := U x
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V (fun x => (U x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨s, inferInstance, fun i => U i.val, fun i => f i.val, fun i => hf i.val, ?_⟩
  intro x _
  obtain ⟨y, hy, e⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
  exact ⟨U y, f y, (Sieve.mem_ofArrows_iff _ _ _).mpr
    ⟨⟨y, hy⟩, 𝟙 _, (Category.id_comp _).symm⟩, e⟩

variable {X : Scheme.{u}} {R : Sheaf X.smallEtaleTopology RingCat.{u}}
    {O : ∀ S : Scheme.{u}, EtaleStructureSource S} {A : CommRingCat.{u}}
    (J : AffineEtaleModuleSource O A) (I : Type u)

private theorem zar_sums (U : (Spec A).Etale) [IsAffine U.left] :
    PreservesColimitsOfShape (Discrete I) (zarAtEtaleTest A U) := by
  have : (Scheme.Modules.pullback U.hom).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction U.hom).isLeftAdjoint
  have := SumSections.eval_sums U.left.ringCatSheaf
    (zariski_finite U.left) I
  unfold zarAtEtaleTest
  infer_instance

/- Maps of modules that agree on affine étale schemes are equal. -/
theorem affine_test_ext {M N : SheafOfModules.{u} R} {a b : M ⟶ N}
    (h : ∀ W : X.Etale, IsAffine W.left → a.val.app (op W) = b.val.app (op W)) : a = b := by
  apply SheafOfModules.hom_ext
  apply (PresheafOfModules.toPresheaf R.obj).map_injective
  let f := (PresheafOfModules.toPresheaf R.obj).map a.val
  let g := (PresheafOfModules.toPresheaf R.obj).map b.val
  refine NatTrans.ext (funext fun W => ?_)
  let B := W.unop.left.affineOpenCover
  have := W.unop.prop
  let Z (i : B.I₀) := Scheme.Etale.mk (B.f i ≫ W.unop.hom)
  let k (i : B.I₀) : Z i ⟶ W.unop := MorphismProperty.Over.homMk (B.f i) rfl
  have hc : Sieve.ofArrows Z k ∈ X.smallEtaleTopology W.unop := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, y, hy⟩ := B.openCover.exists_eq x
    exact Set.mem_iUnion.mpr ⟨i, y, hy⟩
  refine Presheaf.IsSheaf.hom_ext_ofArrows N.isSheaf k hc fun i => ?_
  have e : f.app (op (Z i)) = g.app (op (Z i)) := congrArg
    (fun t => (forget₂ (ModuleCat (R.obj.obj (op (Z i)))) AddCommGrpCat).map t)
    (h (Z i) (inferInstanceAs (IsAffine (Spec (B.X i)))))
  exact (f.naturality (k i).op).symm.trans ((congrArg (fun t => M.val.presheaf.map (k i).op ≫
    t) e).trans
    (g.naturality (k i).op))

private theorem affine_test_iso {M N : SheafOfModules.{u} R} (a : M ⟶ N)
    (h : ∀ W : X.Etale, IsAffine W.left → IsIso (a.val.app (op W))) : IsIso a := by
  have he : Epi a := ⟨fun b c e => affine_test_ext fun W hw => by
    have := h W hw
    exact (cancel_epi (a.val.app (op W))).mp (congrArg (fun t => t.val.app (op W)) e)⟩
  have hm : Mono a := ⟨fun b c e => affine_test_ext fun W hw => by
    have := h W hw
    exact (cancel_mono (a.val.app (op W))).mp (congrArg (fun t => t.val.app (op W)) e)⟩
  exact isIso_of_mono_of_epi a

attribute [local instance high]
  MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.sums

/- The functor to associated étale modules preserves coproducts. -/
theorem associated_sums : PreservesColimitsOfShape (Discrete I) J.functor := by
  have (V : I → ModuleCat.{u} A) : PreservesColimit (Discrete.functor V) J.functor := by
    have he : IsIso (sigmaComparison J.functor V) := by
      apply affine_test_iso
      intro W hw
      let F := SheafOfModules.evaluation.{u} (etaleStructureRing O (Spec A)) (op W)
      have := preserves_eval (etaleStructureRing O (Spec A)) W I
      have := zar_sums I W
      have : PreservesColimitsOfShape (Discrete I) (J.functor ⋙ F) :=
        preservesColimitsOfShape_of_natIso (J.testIso W).symm
      let H := isColimitOfHasCoproductOfPreservesColimit (J.functor ⋙ F) V
      let G := isColimitOfHasCoproductOfPreservesColimit F (fun i => J.functor.obj (V i))
      have e : F.map (sigmaComparison J.functor V) = (G.coconePointUniqueUpToIso H).hom := by
        refine Cofan.IsColimit.hom_ext G _ _ fun i => ?_
        change F.map (Sigma.ι (fun j => J.functor.obj (V j)) i) ≫
          F.map (sigmaComparison J.functor V) = _
        rw [← F.map_comp, ι_comp_sigmaComparison]
        exact (G.comp_coconePointUniqueUpToIso_hom H ⟨i⟩).symm
      change IsIso (F.map (sigmaComparison J.functor V))
      rw [e]
      infer_instance
    exact PreservesCoproduct.of_iso_comparison J.functor V
  exact preservesColimitsOfShape_of_discrete J.functor

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Sections of a module over an affine test

For a test over the base of a covering, regard the sections as a module over the base ring.
Restriction along the second projection extends to the comparison from scalar extension by
the section ring of the cover. On the structure sheaf this is the affine pushout comparison.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction
  (line)
open scoped AlgebraicGeometry TensorProduct ChangeOfRings

universe u

variable {X B V : Scheme.{u}} {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    (w : B ⟶ X) [Etale w] (M : EtaleModules O X)

/- Sections of étale modules at the test `U`, as modules over the functions on `B`. -/
abbrev onTest (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (U : Tests B) :
    EtaleModules O X ⥤ ModuleCat.{u} Γ(B, ⊤) :=
  SheafOfModules.evaluation (etaleStructureRing O X) (op ((toSite w).obj U)) ⋙
    ModuleCat.restrictScalars (leg U).appTop.hom

/- The sections of `M` at the test `U`, as a module over the functions on `B`. -/
abbrev readAt (U : Tests B) := (onTest w O U).obj M

/- Restriction of sections along a map of tests. -/
def readMap {U U' : Tests B} (f : U ⟶ U') : readAt w M U' ⟶ readAt w M U :=
  ModulePoint.bundled (X := readAt w M U') (Y := readAt w M U)
    { toFun := fun y => (M.val.map ((toSite w).map f).op).hom y
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun r y => by
        have he : (leg U').appTop ≫ (arrow f).appTop = (leg U).appTop := by
          rw [← Scheme.Hom.comp_appTop, over]
        let a := ((toSite w).map f).op
        have hr : ((etaleStructureRing O X).obj.map a).hom ((leg U').appTop.hom r) =
            (leg U).appTop.hom r := congrArg (fun φ => φ.hom r) he
        change (M.val.map a).hom ((leg U').appTop.hom r •
          (show M.val.obj (op ((toSite w).obj U')) from y)) =
            (leg U).appTop.hom r • (show M.val.obj (op ((toSite w).obj U)) from (M.val.map a).hom y)
        rw [M.val.map_smul, hr] }

private def moduleDiagram : Tests B ⥤ (ModuleCat.{u} Γ(B, ⊤))ᵒᵖ where
  obj U := op (readAt w M U)
  map f := (readMap w M f).op
  map_id U := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (M.val.map ((toSite w).map (𝟙 U)).op).hom x = x
    rw [CategoryTheory.Functor.map_id, op_id, M.val.map_id]
    rfl
  map_comp {U U' U''} f g := by
    apply Quiver.Hom.unop_inj
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (M.val.map ((toSite w).map (f ≫ g)).op).hom x =
      (M.val.map ((toSite w).map f).op).hom ((M.val.map ((toSite w).map g).op).hom x)
    rw [Functor.map_comp, op_comp, M.val.map_comp_apply]

variable [IsAffine B] [IsAffine V] (p : V ⟶ B) [Etale p]

/- The sections of `M` over `step p U`, as a module over the functions on `V`. -/
abbrev overCover (U : Tests B) := (ModuleCat.restrictScalars (first p U).appTop.hom).obj
  (M.val.obj (op ((toSite w).obj (step p U))))

/- The two ways to view the sections over `step p U` as a module over `B` agree. -/
def ringIdentity (U : Tests B) :
    readAt w M (step p U) ≅ (ModuleCat.restrictScalars p.appTop.hom).obj (overCover w M p U) :=
  ModuleCat.restrictScalarsComp'App p.appTop.hom (first p U).appTop.hom
    (leg (step p U)).appTop.hom (by
      have e : (leg (step p U)).appTop = p.appTop ≫ (first p U).appTop := by
        rw [← Scheme.Hom.comp_appTop, first_over]
      exact congrArg CommRingCat.Hom.hom e) _

/- The map from the base change of the sections at `U` to those at `step p U`. -/
def scalarMap (U : Tests B) : (baseExtension p.appTop).obj (readAt w M U) ⟶ readAt w M (step p U) :=
  (ModuleCat.restrictScalars p.appTop.hom).map
    (((ModuleCat.extendRestrictScalarsAdj p.appTop.hom).homEquiv _ (overCover w M p U)).symm
      (readMap w M (drop p U) ≫ (ringIdentity w M p U).hom)) ≫ (ringIdentity w M p U).inv

private theorem scalarMap_tmul (U : Tests B) (x : Γ(V, ⊤)) (y : readAt w M U) :
    (scalarMap w M p U).hom (x ⊗ₜ[Γ(B, ⊤),p.appTop.hom] y) =
      (first p U).appTop.hom x • (show M.val.obj (op ((toSite w).obj (step p U))) from
        (readMap w M (drop p U)).hom y) := by
  rfl

private theorem scalarMap_line (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (U : Tests B) :
    scalarMap w (line O X) p U = (change p U).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let alg := p.appTop.hom.toAlgebra
  change Γ(V, ⊤) ⊗[Γ(B, ⊤)] (moduleOf (leg U).appTop) at z
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => rw [map_add, map_add, hz, ht]
  | tmul x y => exact ((change_exists p U).choose_spec x y).symm

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Change of the covering diagram with module coefficients

The change of sections is natural both in the module and in the test. A module with
invertible comparisons therefore has an exact alternating section complex on every
surjective affine étale covering: after faithfully flat base extension the diagonal gives
a contraction.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex
open scoped AlgebraicGeometry TensorProduct ChangeOfRings

universe u

variable {X B V : Scheme.{u}} {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    (w : B ⟶ X) [Etale w] (M : EtaleModules O X)
    [IsAffine B] [IsAffine V] (p : V ⟶ B) [Etale p]

/- The comparison maps `scalarMap` are natural in the module. -/
theorem scalarMap_natural {N : EtaleModules O X} (a : M ⟶ N) (U : Tests B) :
    (baseExtension p.appTop).map ((onTest w O U).map a) ≫ scalarMap w N p U =
      scalarMap w M p U ≫ (onTest w O (step p U)).map a := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let alg := p.appTop.hom.toAlgebra
  change Γ(V, ⊤) ⊗[Γ(B, ⊤)] (readAt w M U) at z
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => rw [map_add, map_add, hz, ht]
  | tmul x y =>
    let W := op ((toSite w).obj (step p U))
    change (scalarMap w N p U).hom (x ⊗ₜ[Γ(B, ⊤),p.appTop.hom] ((onTest w O U).map a).hom y) =
      (a.val.app W).hom ((scalarMap w M p U).hom (x ⊗ₜ[Γ(B, ⊤),p.appTop.hom] y))
    rw [scalarMap_tmul, scalarMap_tmul, map_smul]
    exact congrArg (fun z : N.val.obj W => (first p U).appTop.hom x • z)
      (PresheafOfModules.naturality_apply a.val ((toSite w).map (drop p U)).op y).symm

/- The scalar maps along `p`, as a natural transformation between sections. -/
def comparisonMap (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (U : Tests B) :
    onTest w O U ⋙ baseExtension p.appTop ⟶ onTest w O (step p U) where
  app M := scalarMap w M p U
  naturality _ _ a := scalarMap_natural w _ p a U

private theorem drop_square {U U' : Tests B} (a : U ⟶ U') (y : readAt w M U') :
    (readMap w M (drop p U)).hom ((readMap w M a).hom y) =
      (readMap w M (extend p a)).hom ((readMap w M (drop p U')).hom y) := by
  have h := (projection p).naturality a
  have e := congrArg (fun f => (M.val.presheaf.map ((toSite w).map f).op).hom y) h
  simp only [Functor.map_comp, op_comp] at e
  exact e.symm

private theorem scalarMap_test {U U' : Tests B} (a : U ⟶ U') :
    (baseExtension p.appTop).map (readMap w M a) ≫ scalarMap w M p U =
      scalarMap w M p U' ≫ readMap w M (extend p a) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let alg := p.appTop.hom.toAlgebra
  change Γ(V, ⊤) ⊗[Γ(B, ⊤)] (readAt w M U') at z
  induction z using TensorProduct.inductionOn with
  | add z t hz ht => rw [map_add, map_add, hz, ht]
  | tmul x y =>
    let b := ((toSite w).map (extend p a)).op
    have e : (first p U').appTop ≫ (arrow (extend p a)).appTop = (first p U).appTop := by
      rw [← Scheme.Hom.comp_appTop, extend_first]
    have he : ((etaleStructureRing O X).obj.map b).hom ((first p U').appTop.hom x) =
        (first p U).appTop.hom x := congrArg (fun φ => φ.hom x) e
    change (scalarMap w M p U).hom (x ⊗ₜ[Γ(B, ⊤),p.appTop.hom] (readMap w M a).hom y) =
      (M.val.map b).hom ((scalarMap w M p U').hom (x ⊗ₜ[Γ(B, ⊤),p.appTop.hom] y))
    rw [scalarMap_tmul, scalarMap_tmul, M.val.map_smul, he, drop_square]
    rfl

/- The étale modules whose comparison maps `comparisonMap w p O U` are all isomorphisms. -/
def Cartesian (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (X : Scheme.{u}) :
    ObjectProperty (EtaleModules O X) := fun M =>
  ∀ ⦃B V : Scheme.{u}⦄ (w : B ⟶ X) [Etale w] [IsAffine B] [IsAffine V]
    (p : V ⟶ B) [Etale p] (U : Tests B), IsIso ((comparisonMap w p O U).app M)

variable (h : Cartesian O X M)

include h in
private def moduleChange : moduleDiagram w M ⋙ (baseExtension p.appTop).op ≅
    product p ⋙ moduleDiagram w M := by
  have hi (U : Tests B) : IsIso (scalarMap w M p U) := h w p U
  refine NatIso.ofComponents (fun U => (asIso (scalarMap w M p U)).symm.op) ?_
  intro U U' f
  apply Quiver.Hom.unop_inj
  change inv (scalarMap w M p U') ≫ (baseExtension p.appTop).map (readMap w M f) =
    readMap w M (extend p f) ≫ inv (scalarMap w M p U)
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← scalarMap_test, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

include h in
private theorem module_exact [Surjective p] (n : ℕ) :
    (short (projection p) (top B) (moduleDiagram w M) n).Exact := by
  have hf : p.appTop.hom.FaithfullyFlat :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine p).mp ⟨inferInstance, inferInstance⟩
  apply reflect_change p.appTop hf
  rw [ShortComplex.exact_iff_of_iso (shortMap _ _ _ _ _),
    ShortComplex.exact_iff_of_iso (shortIso _ _ (moduleChange w M p h) _)]
  refine MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex.exact _ _ _
    (Functor.whiskerRight (diagonal p) (moduleDiagram w M)) ?_ n
  intro U
  change (moduleDiagram w M).map ((diagonal p).app U) ≫
    (moduleDiagram w M).map ((product p).map ((projection p).app U)) = _
  rw [← Functor.map_comp, diagonal_projection, CategoryTheory.Functor.map_id]
  rfl

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Closure properties of the affine section comparison

Evaluation on affine tests preserves kernels and direct sums. As the covering is flat,
scalar extension preserves kernels too. The locus where every comparison is invertible
therefore contains the unit and is closed under kernels and direct sums.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction
  (line)
open scoped AlgebraicGeometry ZeroObject

universe u

/- A map of left exact functors that is invertible at `X` and `Y` is so at the kernel of `f`. -/
theorem at_kernel {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    {F G : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteLimits G] (a : F ⟶ G)
    {X Y : C} (f : X ⟶ Y) (k : KernelFork f) (h : IsLimit k)
    (hx : IsIso (a.app X)) (hy : IsIso (a.app Y)) : IsIso (a.app k.pt) := by
  have ha : IsIso (Functor.whiskerLeft (parallelPair f 0) a) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    rintro (_ | _)
    · exact hx
    · exact hy
  let l := isLimitOfPreserves F h
  let r := isLimitOfPreserves G h
  let e := l.conePointsIsoOfNatIso r (asIso (Functor.whiskerLeft (parallelPair f 0) a))
  have he : a.app k.pt = e.hom := by
    apply r.hom_ext
    intro j
    exact (a.naturality (k.π.app j)).symm.trans
      (r.map_π (F.mapCone k) (Functor.whiskerLeft (parallelPair f 0) a) j).symm
  rw [he]
  infer_instance

/- A map of colimit-preserving functors invertible on a diagram is so on its colimit. -/
theorem at_sum {C D J : Type*} [Category* C] [Category* D] [Category* J]
    {F G : C ⥤ D} [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G]
    (a : F ⟶ G) {K : J ⥤ C} {c : Cocone K} (hc : IsColimit c) (h : ∀ j, IsIso (a.app (K.obj j))) :
    IsIso (a.app c.pt) := by
  have : IsIso (Functor.whiskerLeft K a) := (NatTrans.isIso_iff_isIso_app _).2 h
  exact isIso_app_coconePt_of_preservesColimit K a c hc

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (X : Scheme.{u})

/- The structure sheaf is cartesian. -/
theorem line_cartesian : Cartesian O X (line O X) := by
  intro B V w _ _ _ p _ U
  change IsIso (scalarMap w (line O X) p U)
  rw [scalarMap_line]
  infer_instance

/- Cartesian modules are closed under isomorphisms. -/
instance cartesianIso : (Cartesian O X).IsClosedUnderIsomorphisms where
  of_iso e h := by
    intro B V w _ _ _ p _ U
    let a := comparisonMap w p O U
    have hi : IsIso (a.app _) := h w p U
    exact IsIso.of_isIso_fac_left (a.naturality e.hom)

/- Taking sections at a test is left exact. -/
local instance eval_left {B : Scheme.{u}} (w : B ⟶ X) [Etale w] (U : Tests B) :
    PreservesFiniteLimits (onTest w O U) := by
  let R := etaleStructureRing O X
  let W := op ((toSite w).obj U)
  have h : PreservesFiniteLimits (SheafOfModules.evaluation.{u} R W) :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits R W
  have g : PreservesFiniteLimits (ModuleCat.restrictScalars.{u, u, u} (leg U).appTop.hom) := by
    infer_instance
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ (SheafOfModules.evaluation.{u} R W)
    (ModuleCat.restrictScalars (leg U).appTop.hom) h g

/- Cartesian modules are closed under kernels. -/
instance cartesianKernels : (Cartesian O X).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hf⟩ B V w _ _ _ p _ U
    have hp := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (Scheme.Hom.flat_appTop p)
    have : PreservesFiniteLimits (baseExtension p.appTop) := by unfold baseExtension; infer_instance
    exact at_kernel (comparisonMap w p O U) f k hk (hf.1 w p U) (hf.2 w p U)

private theorem eval_sums {B : Scheme.{u}} (w : B ⟶ X) [Etale w] (U : Tests B) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (onTest w O U) := by
  have hu : IsAffine ((toSite w).obj U).left := affine_base U
  have := preserves_eval (etaleStructureRing O X) ((toSite w).obj U) I
  unfold onTest
  infer_instance

private theorem comparison_sums {B V : Scheme.{u}} (w : B ⟶ X) [Etale w] [IsAffine B]
    [IsAffine V] (p : V ⟶ B) [Etale p] (U : Tests B) {I : Type u}
    {K : Discrete I ⥤ EtaleModules O X} {c : Cocone K} (hc : IsColimit c)
    (h : ∀ j, IsIso ((comparisonMap w p O U).app (K.obj j))) :
    IsIso ((comparisonMap w p O U).app c.pt) := by
  have he₁ := eval_sums O X w U I
  have he₂ := eval_sums O X w (step p U) I
  have hL : (ModuleCat.extendScalars.{u, u, u} p.appTop.hom).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj p.appTop.hom).isLeftAdjoint
  have hb : PreservesColimitsOfShape (Discrete I) (baseExtension p.appTop) := by
    unfold baseExtension
    infer_instance
  exact at_sum (comparisonMap w p O U) hc h

/- Cartesian modules are closed under coproducts. -/
instance cartesianSums (I : Type u) : (Cartesian O X).IsClosedUnderColimitsOfShape
    (Discrete I) where
  colimitsOfShape_le := by
    rintro M ⟨c⟩ B V w _ _ _ p _ U
    exact comparison_sums O X w p U (K := c.diag) (c := c.cocone) c.isColimit
      (fun j => c.prop_diag_obj j w p U)

private theorem small_sums (I : Type) : (Cartesian O X).IsClosedUnderColimitsOfShape (Discrete I) :=
  ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
    (Discrete.equivalence (Equiv.ulift : ULift.{u} I ≃ I))

/- Cartesian modules are closed under binary coproducts. -/
instance cartesianBinarySums : (Cartesian O X).IsClosedUnderBinaryCoproducts :=
    small_sums O X WalkingPair

/- The zero module is cartesian. -/
instance cartesianZero : (Cartesian O X).ContainsZero := by
  have := small_sums O X PEmpty
  exact ⟨0, isZero_zero _, (Cartesian O X).prop_of_isInitial _ (isZero_zero _).isInitial⟩

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Dual exactness for modules with cartesian sections

Under evaluation on the standard generator of each cell, the alternating differentials of
the section complex agree with precomposition. Hence its exactness supplies the required
extensions of maps from kernels in a covering resolution.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

universe u

variable {X B V : Scheme.{u}} [IsAffine B] [IsAffine V] (p : V ⟶ B) [Etale p]
    (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z) (w : B ⟶ X) [Etale w]

private abbrev cellAt (U : Tests B) := cell (etaleStructureRing O X) ((toSite w).obj U)
private abbrev diagram := toSite w ⋙ cells (etaleStructureRing O X)

variable {O} (M : EtaleModules O X)

private def coordinate (U : Tests B) : (cellAt O w U ⟶ M) ≃ readAt w M U :=
  sections (etaleStructureRing O X) ((toSite w).obj U) _

omit [IsAffine B] in
private theorem coordinate_zero (U : Tests B) : coordinate w M U 0 = 0 := sections_zero _ _ _

omit [IsAffine B] in
private theorem coordinate_sub (U : Tests B) (a b : cellAt O w U ⟶ M) :
    coordinate w M U (a - b) = coordinate w M U a - coordinate w M U b := sections_sub _ _ _

omit [IsAffine B] in
private theorem coordinate_map {U U' : Tests B} (f : U ⟶ U') (a : cellAt O w U' ⟶ M) :
    coordinate w M U ((diagram O w).map f ≫ a) = (readMap w M f).hom (coordinate w M U' a) :=
  sections_pre _ ((toSite w).map f) a

private theorem coordinate_d (L : Tests B ⥤ Tests B) (n : ℕ)
    (a : cellAt O w (L.obj (obj (product p) (top B) n)) ⟶ M) :
    coordinate w M _ (d (projection p) (top B) (L ⋙ diagram O w) n ≫ a) =
      (d (projection p) (top B) (L ⋙ moduleDiagram w M) n).unop.hom (coordinate w M _ a) := by
  induction n generalizing L with
  | zero => exact coordinate_map w M (L.map ((projection p).app (top B))) a
  | succ n ih =>
    let U := obj (product p) (top B) (n + 1)
    rw [d_succ, d_succ, Preadditive.sub_comp, coordinate_sub]
    exact congrArg₂ (· - ·) (coordinate_map w M (L.map ((projection p).app U)) a)
      (ih (product p ⋙ L) a)

private theorem dual [Surjective p] (h : Cartesian O X M) (n : ℕ)
    (a : (diagram O w).obj (obj (product p) (top B) (n + 2)) ⟶ M)
    (ha : d (projection p) (top B) (diagram O w) (n + 2) ≫ a = 0) :
    ∃ b : (diagram O w).obj (obj (product p) (top B) (n + 1)) ⟶ M,
      d (projection p) (top B) (diagram O w) (n + 1) ≫ b = a := by
  let K := (short (projection p) (top B) (moduleDiagram w M) (n + 1)).unop
  let u : K.X₂ := coordinate w M _ a
  have hu : K.g.hom u = 0 := by
    refine (coordinate_d p w M (𝟭 _) (n + 2) a).symm.trans ?_
    change coordinate w M _ (d (projection p) (top B) (diagram O w) (n + 2) ≫ a) = 0
    rw [ha, coordinate_zero]
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff K).mp (module_exact w M p h (n + 1)).unop u hu
  let U := obj (product p) (top B) (n + 1)
  let b := (coordinate w M U).symm v
  refine ⟨b, (coordinate w M _).injective ?_⟩
  refine (coordinate_d p w M (𝟭 _) (n + 1) b).trans ?_
  change K.f.hom (coordinate w M U ((coordinate w M U).symm v)) = u
  rw [Equiv.apply_symm_apply]
  exact hv

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## A covering resolution on the affine étale site

For one surjective affine étale map, the alternating complex on free cells is exact, and
its dual with values in a module with cartesian sections
is exact in positive degrees. This supplies the
resolution for the higher Ext criterion whenever the prescribed epimorphism admits a lift
on such a cover.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open MathlibExt.CategoryTheory.OrdinaryRealization.Internal
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringVanishing
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

universe u

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z)
    {X B V : Scheme.{u}} (w : B ⟶ X) [Etale w] [IsAffine B]
    (p : V ⟶ B) [Etale p] [IsAffine V] [Surjective p]
    {M : EtaleModules O X}

private def resolution (h : Cartesian O X M) : Resolution (OnAffine O X) M where
  obj n := (diagram O w).obj (obj (product p) (top B) n)
  d n := d (projection p) (top B) (diagram O w) n
  good n := ⟨(toSite w).obj (obj (product p) (top B) (n + 1)),
    affine_base (obj (product p) (top B) (n + 1)), ⟨Iso.refl _⟩⟩
  sq n := CoveringComplex.square (projection p) (top B) (diagram O w) n
  exact n := by
    refine exact_cells (etaleStructureRing O X)
      (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X)
      (toSite w) (projection p) (top B) ?_ n
    rintro ⟨_, ⟨x⟩⟩
    exact ⟨pointSection w p _, pointSection_projection w p _⟩
  dual := dual p w M h

private theorem resolution_epi (h : Cartesian O X M) : Epi ((resolution O w p h).d 0) := by
  refine epi_cells (etaleStructureRing O X) (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X)
    (toSite w) (projection p) (top B) ?_
  rintro ⟨_, ⟨x⟩⟩
  exact ⟨pointSection w p _, pointSection_projection w p _⟩

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## The covering fork on affine tests

The first two maps of a covering resolution give an equalizer on sections of every
module sheaf. The same is true after taking the product of the diagram with another
affine test: on each geometric fibre the added coordinate is simply retained.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex
  MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells
open scoped AlgebraicGeometry

universe u

variable {X B V D : Scheme.{u}} [IsAffine B] [IsAffine V] [IsAffine D]
    (w : B ⟶ X) [Etale w] (p : V ⟶ B) [Etale p] (q : D ⟶ B) [Etale q] [Surjective q]

section Point

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (U : Tests B) (z : (points w x).obj (step p U))

private abbrev lower := (points w x).map (drop p U) z

private theorem lower_leg : (lower w p x U z).left ≫ leg U = z.left ≫ leg (step p U) :=
  Category.assoc ..

private theorem augment_over : (augment w q x U (lower w p x U z)).left ≫ leg (step q U) =
    (z.left ≫ first p U) ≫ p := by
  have h₁ := augment_second w q x U (lower w p x U z)
  have h₂ := lower_leg w p x U z
  exact (Category.assoc _ (second q U) (leg U)).symm.trans
    ((congrArg (fun a => a ≫ leg U) h₁).trans (h₂.trans
      ((congrArg (fun a => z.left ≫ a) (first_over p U)).symm.trans (Category.assoc ..).symm)))

private def withCoordinate : (points w x).obj (step p (step q U)) := by
  let y := augment w q x U (lower w p x U z)
  let a := (square p (step q U)).lift (z.left ≫ first p U) y.left (augment_over w p q x U z).symm
  refine Over.homMk a ?_
  change a ≫ leg (step p (step q U)) ≫ w = x
  have h : a ≫ second p (step q U) = y.left := (square p (step q U)).lift_snd _ _ _
  rw [← second_over, Category.assoc (second p _), ← Category.assoc, h]
  exact Over.w y

private theorem with_first :
    (withCoordinate w p q x U z).left ≫ first p (step q U) = z.left ≫ first p U :=
  (square p (step q U)).lift_fst _ _ _

private theorem with_second : (withCoordinate w p q x U z).left ≫ second p (step q U) =
    (augment w q x U (lower w p x U z)).left := (square p (step q U)).lift_snd _ _ _

private theorem augment_natural {U U' : Tests B} (a : U ⟶ U') (y : (points w x).obj U) :
    (augment w q x U' ((points w x).map a y)).left =
      (augment w q x U y).left ≫ arrow (extend q a) := by
  apply (square q U').hom_ext
  · rw [augment_first, Category.assoc, extend_first, augment_first]
    change (exists_lift q ((y.left ≫ arrow a) ≫ leg U')).choose = _
    rw [Category.assoc, over]
  · rw [augment_second, Category.assoc, extend_second, ← Category.assoc, augment_second]
    rfl

private def productSection : product p ⋙ points w x ⟶ product q ⋙ product p ⋙ points w x where
  app U := ↾(withCoordinate w p q x U)
  naturality U U' a := by
    apply ConcreteCategory.hom_ext
    intro y
    apply (Over.forget X).map_injective
    change (withCoordinate w p q x U' ((points w x).map (extend p a) y)).left =
      (withCoordinate w p q x U y).left ≫ arrow (extend p (extend q a))
    apply (square p (step q U')).hom_ext
    · rw [with_first, Category.assoc, extend_first, with_first]
      change (y.left ≫ arrow (extend p a)) ≫ first p U' = _
      rw [Category.assoc, extend_first]
    · rw [with_second, Category.assoc, extend_second, ← Category.assoc, with_second]
      have e : lower w p x U' ((points w x).map (extend p a) y) =
          (points w x).map a (lower w p x U y) := by
        apply (Over.forget X).map_injective
        change (y.left ≫ arrow (extend p a)) ≫ second p U' = (y.left ≫ second p U) ≫ arrow a
        rw [Category.assoc, extend_second, Category.assoc]
      rw [e]
      exact augment_natural w q x a (lower w p x U y)

private theorem productSection_projection : (productSection w p q x).app U ≫
    (product p ⋙ points w x).map ((projection q).app U) = 𝟙 _ := by
  apply ConcreteCategory.hom_ext
  intro y
  apply (Over.forget X).map_injective
  change (withCoordinate w p q x U y).left ≫ arrow (extend p (drop q U)) = y.left
  apply (square p U).hom_ext
  · rw [Category.assoc, extend_first, with_first]
  · rw [Category.assoc, extend_second, ← Category.assoc, with_second]
    exact augment_second w q x U (lower w p x U y)

end Point

variable {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z} (M : EtaleModules O X)
    (L : Tests B ⥤ Tests B) (U : Tests B)

private abbrev row := (short (projection q) U (L ⋙ moduleDiagram w M) 0).unop

/- The covering splits on the fibres at all geometric points of `X`. -/
def SplitAtPoints : Prop := ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X),
  FiberSplit (L ⋙ toSite w) (projection q) (Scheme.pointSmallEtale x)

variable (hs : SplitAtPoints w q L)

include hs in
omit [Surjective q] in
private theorem cells_cover : Epi (d (projection q) U (L ⋙ diagram O w) 0) ∧
    (short (projection q) U (L ⋙ diagram O w) 0).Exact := by
  let R := etaleStructureRing O X
  have hP := Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X
  constructor
  · refine epi_cells R hP (L ⋙ toSite w) (projection q) U ?_
    rintro ⟨_, ⟨x⟩⟩
    exact hs _
  · refine exact_cells R hP (L ⋙ toSite w) (projection q) U ?_ 0
    rintro ⟨_, ⟨x⟩⟩
    exact hs _

omit [Surjective q] in
private theorem coordinate_one (a : cellAt O w (L.obj (step q U)) ⟶ M) :
    coordinate w M _ (d (projection q) U (L ⋙ diagram O w) 1 ≫ a) =
      (row w q M L U).g.hom (coordinate w M _ a) := by
  let f := L.map (drop q (step q U))
  let g := L.map (extend q (drop q U))
  let F := diagram O w
  change coordinate w M _ ((F.map f - F.map g) ≫ a) =
    (readMap w M f).hom (coordinate w M _ a) - (readMap w M g).hom (coordinate w M _ a)
  rw [Preadditive.sub_comp, coordinate_sub, coordinate_map, coordinate_map]

include hs in
omit [Surjective q] in
private theorem fork : Mono (row w q M L U).f ∧ (row w q M L U).Exact := by
  let A := (diagram O w).obj (L.obj U)
  let A₁ := (diagram O w).obj (L.obj (step q U))
  let a : A₁ ⟶ A := d (projection q) U (L ⋙ diagram O w) 0
  let b := d (projection q) U (L ⋙ diagram O w) 1
  obtain ⟨ha, he⟩ := cells_cover (O := O) w q L U hs
  have : Epi a := ha
  let S := row w q M L U
  constructor
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y e
    let l := coordinate w M (L.obj U)
    suffices l.symm x = l.symm y from l.symm.injective this
    apply (cancel_epi a).mp
    apply (coordinate w M (L.obj (step q U))).injective
    refine (coordinate_map w M (L.map (drop q U)) _).trans (Eq.trans ?_
      (coordinate_map w M (L.map (drop q U)) _).symm)
    change S.f.hom (l (l.symm x)) = S.f.hom (l (l.symm y))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact e
  · apply (ShortComplex.moduleCat_exact_iff S).mpr
    intro x hx
    let v := (coordinate w M (L.obj (step q U))).symm x
    have hv : b ≫ v = 0 := by
      apply (coordinate w M (L.obj (step q (step q U)))).injective
      rw [coordinate_zero]
      refine (coordinate_one w q M L U v).trans ?_
      exact (congrArg (row w q M L U).g.hom ((coordinate w M (L.obj
        (step q U))).apply_symm_apply x)).trans hx
    have hE : Epi (short (projection q) U (L ⋙ diagram O w) 0).g := ha
    let y : A ⟶ M := he.desc v hv
    have hy : a ≫ y = v := he.g_desc v hv
    refine ⟨coordinate w M (L.obj U) y, ?_⟩
    refine (coordinate_map w M (L.map (drop q U)) y).symm.trans ?_
    exact (congrArg (coordinate w M (L.obj (step q U))) hy).trans
      ((coordinate w M (L.obj (step q U))).apply_symm_apply x)

private theorem ordinary_fork : Mono (row w q M (𝟭 _) U).f ∧ (row w q M (𝟭 _) U).Exact :=
  fork w q M (𝟭 _) U (fun x => ⟨pointSection w q x, pointSection_projection w q x⟩)

private theorem product_fork : Mono (row w q M (product p) U).f ∧ (row w q M (product p) U).Exact :=
  fork w q M (product p) U (fun x => ⟨productSection w p q x, productSection_projection w p q x⟩)

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Refining epimorphisms onto free affine étale cells

The canonical generator of the cell lifts on one surjective affine étale test. Its covering
resolution therefore refines the given epimorphism. The formula on the first term uses the
actual projection of the fibre product over the identity test.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryFamilyCharts.Restriction
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SheafCells

universe u

variable {X : Scheme.{u}} {W U : X.Etale} [IsAffine W.left]

/- The identity test of `W`, viewed over `X`, is `W`. -/
def identify (W : X.Etale) [IsAffine W.left] :
    letI : Etale W.hom := W.prop
    (toSite W.hom).obj (top W.left) ≅ W := by
  letI : Etale W.hom := W.prop
  refine ⟨MorphismProperty.Over.homMk (𝟙 W.left) rfl,
    MorphismProperty.Over.homMk (𝟙 W.left) ?_,
    (forgetEtale _).map_injective (Category.id_comp (𝟙 W.left)),
    (forgetEtale _).map_injective (Category.id_comp (𝟙 W.left))⟩
  change 𝟙 W.left ≫ 𝟙 W.left ≫ W.hom = W.hom
  simp

/- The value of the identity functor at an affine scheme is affine. -/
local instance affine_id (Y : Scheme.{u}) [IsAffine Y] : IsAffine ((𝟭 Scheme).obj Y) :=
  inferInstanceAs (IsAffine Y)

variable (f : U ⟶ W) [IsAffine U.left]

/- The first projection of `step f.left (top W.left)`, as a map to `U` over `X`. -/
def toCover : letI : Etale W.hom := W.prop
    (toSite W.hom).obj (step f.left (top W.left)) ⟶ U := by
  letI : Etale W.hom := W.prop
  refine MorphismProperty.Over.homMk (first f.left (top W.left)) ?_
  change first f.left (top W.left) ≫ U.hom = leg (step f.left (top W.left)) ≫ W.hom
  rw [← first_over, Category.assoc, MorphismProperty.Over.w]

private theorem factors : letI : Etale W.hom := W.prop
    (toSite W.hom).map (drop f.left (top W.left)) ≫ (identify W).hom = toCover f ≫ f := by
  let h : Etale W.hom := W.prop
  apply (forgetEtale X).map_injective
  exact (first_over f.left (top W.left)).symm

variable (O : ∀ Z : Scheme.{u}, EtaleStructureSource Z)

private theorem factors_cell [Surjective f.left] {Y : EtaleModules O X} (hy : Cartesian O X Y) :
    letI : Etale W.hom := W.prop
    let F := cells (etaleStructureRing O X)
    (resolution O W.hom f.left hy).d 0 ≫ F.map (identify W).hom = F.map (toCover f) ≫ F.map f := by
  let h : Etale W.hom := W.prop
  let F := cells (etaleStructureRing O X)
  change F.map ((toSite W.hom).map (drop f.left (top W.left))) ≫ _ = _
  rw [← F.map_comp, factors, F.map_comp]

variable {O} in
private theorem lift_generator {M : EtaleModules O X} (q : M ⟶ affineCell O W) [Epi q] :
    ∃ (U : X.Etale) (f : U ⟶ W), IsAffine U.left ∧ Surjective f.left ∧
      ∃ a : affineCell O U ⟶ M, a ≫ q = (cells (etaleStructureRing O X)).map f := by
  let R := etaleStructureRing O X
  obtain ⟨U, f, hu, hf, x, hx⟩ := lift_on_affine q (W := W) (standard R W)
  refine ⟨U, f, hu, hf, (sections R U _).symm x, (sections R U _).injective ?_⟩
  change sections R U _ (_ ≫ q) = sections R U _ (onMap R f)
  rw [sections_post, Equiv.apply_symm_apply, onMap, Equiv.apply_symm_apply]
  exact hx

/- Every cartesian module satisfies `Refines (OnAffine O X)`. -/
theorem resolves_cartesian (X : Scheme.{u}) : Resolves (Cartesian O X) := by
  intro Y hy N hN M q hq
  obtain ⟨W, hw, ⟨e⟩⟩ := hN
  have he : Etale W.hom := W.prop
  obtain ⟨U, f, hu, hf, a, ha⟩ := lift_generator (q ≫ e.hom)
  let R := resolution O W.hom f.left hy
  let F := cells (etaleStructureRing O X)
  refine ⟨R, F.mapIso (identify W) ≪≫ e.symm, F.map (toCover f) ≫ a,
    resolution_epi O W.hom f.left hy, ?_⟩
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc,
    factors_cell, Category.assoc, Category.assoc, ← ha, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/- The structure sheaf of any scheme satisfies `Refines` for affine cells. -/
theorem affine_resolutions (X : Scheme.{u}) : AffineResolutions O X :=
  resolves_cartesian O X _ (line_cartesian O X)

/- On an affine scheme the structure module is compact for sums of objects built from it. -/
theorem affine_compact (X : Scheme.{u}) [IsAffine X] : UnitCompact O X := by
  intro J
  exact compact_criterion (Cartesian O X) (resolves_cartesian O X) (line_cartesian O X)
    (unit_supported (Cartesian O X))

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end

/-!
## Descent of the scalar comparison on affine tests

Flat base extension preserves the covering equalizer. Hence the comparison on one
test is invertible if it is so on an affine étale cover and its double intersection.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex
open scoped AlgebraicGeometry

universe u

section Kernel

variable {A : Type*} [Category* A] [Abelian A] {S T : ShortComplex A}
    (f : S ⟶ T) (hs : Mono S.f ∧ S.Exact) (ht : Mono T.f ∧ T.Exact)

include hs ht in
private theorem first_iso (h₂ : IsIso f.τ₂) (h₃ : IsIso f.τ₃) : IsIso f.τ₁ := by
  have := hs.1
  have := ht.1
  have he : (T.f ≫ inv f.τ₂) ≫ S.g = 0 := by
    rw [← cancel_mono f.τ₃, Category.assoc, ← f.comm₂₃, Category.assoc, IsIso.inv_hom_id_assoc,
      T.zero, zero_comp]
  let b := hs.2.lift _ he
  have hb : b ≫ S.f = T.f ≫ inv f.τ₂ := hs.2.lift_f _ he
  refine ⟨b, ?_, ?_⟩
  · rw [← cancel_mono S.f, Category.assoc, hb, ← Category.assoc, f.comm₁₂,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono T.f, Category.assoc, f.comm₁₂, ← Category.assoc, hb,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem map_fork (F : A ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    (h : Mono S.f ∧ S.Exact) : Mono (S.map F).f ∧ (S.map F).Exact := by
  have := h.1
  exact ⟨F.map_mono _, ShortComplex.exact_of_f_is_kernel _
    (KernelFork.mapIsLimit _ h.2.fIsKernel F)⟩

end Kernel

variable {X B V D : Scheme.{u}} {O : ∀ Z : Scheme.{u}, EtaleStructureSource Z}
    [IsAffine B] [IsAffine V] [IsAffine D] (w : B ⟶ X) [Etale w] (M : EtaleModules O X)
    (p : V ⟶ B) [Etale p] (q : D ⟶ B) [Etale q] (U : Tests B)

private def compare_forks :
    (row w q M (𝟭 _) U).map (baseExtension p.appTop) ⟶ row w q M (product p) U := by
  let F := baseExtension p.appTop
  refine ShortComplex.homMk (scalarMap w M p U) (scalarMap w M p (step q U))
    (scalarMap w M p (step q (step q U))) (scalarMap_test w M p (drop q U)).symm ?_
  let a := drop q (step q U)
  let b := extend q (drop q U)
  change scalarMap w M p (step q U) ≫ (readMap w M (extend p a) - readMap w M (extend p b)) =
    F.map (readMap w M a - readMap w M b) ≫ scalarMap w M p (step q (step q U))
  rw [F.map_sub, Preadditive.comp_sub, Preadditive.sub_comp, scalarMap_test, scalarMap_test]

/- The comparison map is invertible if it is so after one and after two base changes by `q`. -/
theorem descend_scalar [Surjective q] (h₁ : IsIso (scalarMap w M p (step q U)))
    (h₂ : IsIso (scalarMap w M p (step q (step q U)))) : IsIso (scalarMap w M p U) := by
  have hp := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (Scheme.Hom.flat_appTop p)
  have : PreservesFiniteLimits (baseExtension p.appTop) := by unfold baseExtension; infer_instance
  exact first_iso (compare_forks w M p q U) (map_fork _ (ordinary_fork w q M U))
    (product_fork w p q M U) h₁ h₂

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.AffineCovering

end
