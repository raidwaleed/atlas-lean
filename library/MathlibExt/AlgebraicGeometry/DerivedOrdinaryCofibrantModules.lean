/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitExact
public import MathlibExt.Algebra.Homology.HomotopyCategory.HomotopyLifting
public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryModuleConstruction

/-!
# Cofibrant ordinary DG modules and K-projective complexes

Let `V` be an `OrdinaryModuleSource`. We show that the complex of a cofibrant DG module is
K-projective (`OrdinaryModuleSource.isKProjective_of_isCofibrantModule`), and that a DG module is
cofibrant as soon as its complex is K-projective with projective terms
(`OrdinaryModuleSource.isCofibrantModule_of_isKProjective`).
-/

@[expose] public noncomputable section

open CategoryTheory Limits CochainComplex.HomComplex

universe w v u

namespace MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels

open Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}
  {C : OrdinaryCoefficientSource N A}

namespace OrdinaryModuleSource

variable (V : OrdinaryModuleSource C)
  {M M' : RightModule k (coefficientCategory N (ordinaryAlgebras.obj A))}

/-- The complex of a morphism of DG modules is a quasi-isomorphism if and only if the morphism of
underlying complexes is. -/
theorem quasiIso_map_iff (f : M ⟶ M') :
    QuasiIso (V.functor.map f) ↔ QuasiIso (moduleComponent f (op (unitObject N A))) := by
  have h := HomologicalComplex.quasiIso_map_iff_of_preservesHomology (V.functor.map f)
    (ModuleCat.restrictScalars (algebraMap k A))
  rw [← h]
  exact quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (V.underlyingIso.app M)
    (V.underlyingIso.app M') (V.underlyingIso.hom.naturality f).symm)

private theorem surjective_map_iff (f : M ⟶ M') (i : ℤ) :
    Function.Surjective ((V.functor.map f).f i) ↔
      Function.Surjective ((moduleComponent f (op (unitObject N A))).f i) := by
  constructor
  · intro h y
    obtain ⟨y, rfl⟩ := (V.toValue_bijective M' i).surjective y
    obtain ⟨x, rfl⟩ := h y
    exact ⟨V.toValue M i x, (V.toValue_map f i x).symm⟩
  · intro h y
    obtain ⟨x, hx⟩ := h (V.toValue M' i y)
    obtain ⟨x, rfl⟩ := (V.toValue_bijective M i).surjective x
    exact ⟨x, (V.toValue_bijective M' i).injective ((V.toValue_map f i x).trans hx)⟩

/-- A morphism of DG modules is a trivial fibration if and only if the map of complexes is a
surjective quasi-isomorphism. -/
theorem isModuleTrivialFibration_iff (f : M ⟶ M') : IsModuleTrivialFibration f ↔
    QuasiIso (V.functor.map f) ∧ ∀ i, Function.Surjective ((V.functor.map f).f i) := by
  constructor
  · intro h
    exact ⟨(V.quasiIso_map_iff f).2 (h (op (unitObject N A))).1,
      fun i ↦ (V.surjective_map_iff f i).2 ((h (op (unitObject N A))).2 i)⟩
  · rintro ⟨h₁, h₂⟩ ⟨⟨⟩⟩
    exact ⟨(V.quasiIso_map_iff f).1 h₁, fun i ↦ (V.surjective_map_iff f i).1 (h₂ i)⟩

/-- **The complex of a cofibrant DG module is K-projective.** -/
theorem isKProjective_of_isCofibrantModule (hM : IsCofibrantModule M) :
    (V.functor.obj M).IsKProjective where
  nonempty_homotopy_zero {Z} f hZ := by
    let P := CochainComplex.mappingCocone (𝟙 Z)
    let q : P ⟶ Z := CochainComplex.mappingCocone.fst (𝟙 Z)
    let hP₀ : Homotopy (𝟙 P) 0 := CochainComplex.mappingCocone.homotopyToZeroOfId Z
    have hq₁ : QuasiIso q := ⟨fun i ↦ (quasiIsoAt_iff_exactAt q i
      (HomologicalComplex.acyclic_of_homotopy_id_zero hP₀ i)).2 (hZ i)⟩
    have hq₂ (i : ℤ) : Epi (q.f i) :=
      (IsSplitEpi.mk' ⟨_, CochainComplex.mappingCocone.inl_v_fst_f (𝟙 Z) i⟩).epi
    let eP := complexModuleIso V P
    let eZ := complexModuleIso V Z
    obtain ⟨q', hq'⟩ := V.functor.map_surjective (eP.hom ≫ q ≫ eZ.inv)
    have hq'' : IsModuleTrivialFibration q' := by
      rw [isModuleTrivialFibration_iff V, hq']
      refine ⟨inferInstance, fun i ↦ (ModuleCat.epi_iff_surjective _).1 ?_⟩
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
      infer_instance
    obtain ⟨f', hf'⟩ := V.functor.map_surjective (f ≫ eZ.inv)
    obtain ⟨g, hg⟩ := hM _ _ q' hq'' f'
    have hg' : f = (V.functor.map g ≫ eP.hom) ≫ q := by
      rw [← cancel_mono eZ.inv, ← hf', ← hg, CategoryTheory.Functor.map_comp, hq', Category.assoc,
        Category.assoc]
    rw [hg']
    exact ⟨((Homotopy.ofEq (by rw [Category.comp_id])).trans
      ((hP₀.compLeft (V.functor.map g ≫ eP.hom)).compRight q)).trans (Homotopy.ofEq (by simp))⟩

/-- **A DG module whose complex is K-projective with projective terms is cofibrant.** -/
theorem isCofibrantModule_of_isKProjective [(V.functor.obj M).IsKProjective]
    [∀ i, Projective ((V.functor.obj M).X i)] : IsCofibrantModule M := by
  intro N' P' p hp f
  obtain ⟨hp₁, hp₂⟩ := (V.isModuleTrivialFibration_iff p).1 hp
  have (i : ℤ) : Epi ((V.functor.map p).f i) := (ModuleCat.epi_iff_surjective _).2 (hp₂ i)
  obtain ⟨g, hg⟩ := CochainComplex.IsKProjective.exists_lift (V.functor.map f) (V.functor.map p)
  obtain ⟨g, rfl⟩ := V.functor.map_surjective g
  exact ⟨g, V.functor.map_injective ((V.functor.map_comp _ _).trans hg)⟩

end OrdinaryModuleSource

end MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
