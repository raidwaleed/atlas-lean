/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedAction
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGConeShift
public import Mathlib.Algebra.Homology.SingleHomology
public import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass
public import MathlibExt.Algebra.Homology.KInjective.ZeroDifferential

/-!
# Detecting quasi-isomorphisms by injective targets

It suffices that maps to injectives jointly detect zero objects. Applying the cone sequence
and testing against complexes concentrated in a single degree then detects quasi-isomorphisms,
without requiring injective resolutions of unbounded complexes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated
open MathlibExt.DGSource MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift
open MathlibExt.RightDerivedKInjective (quasiIso_iff_acyclic_mappingCone)
open CochainComplex CochainComplex.HomComplex HomologicalComplex

universe v u
attribute [local instance] HasDerivedCategory.standard

variable {A : Type u} [Category.{v} A] [Abelian A]

/- An object with no nonzero map to an injective object is zero. -/
def InjectivesDetect (A : Type u) [Category.{v} A] [Abelian A] : Prop :=
  ∀ X : A, (∀ (I : A) [Injective I] (f : X ⟶ I), f = 0) → IsZero X

private theorem to_single {X : CochainComplex A ℤ} (i : ℤ) (I : A) [Injective I]
    (a : X.homology i ⟶ I) : ∃ f : X ⟶ (single A (.up ℤ) i).obj I,
      homologyMap f i ≫ (singleObjHomologySelfIso _ _ _).hom = a := by
  let b := Injective.factorThru a (X.homologyι i)
  let f := mkHomToSingle (X.pOpcycles i ≫ b) (by intro j _; rw [d_pOpcycles_assoc, zero_comp])
  refine ⟨f, ?_⟩
  have e : opcyclesMap f i ≫ (singleObjOpcyclesSelfIso _ _ _).inv = b := by
    rw [← cancel_epi (X.pOpcycles i), ← Category.assoc, p_opcyclesMap, Category.assoc,
      pOpcycles_singleObjOpcyclesSelfIso_inv]
    unfold f
    rw [mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← homologyι_singleObjOpcyclesSelfIso_inv, ← Category.assoc, homologyι_naturality,
    Category.assoc, e]
  exact Injective.comp_factorThru _ _

variable (k : Type v) [CommRing k] [Linear k A]

include k in
private theorem acyclic_of_tests (h : InjectivesDetect A) (X : CochainComplex A ℤ)
    (hx : ∀ (i : ℤ) (I : A) [Injective I] (a : DGExt k 0 X ((single A (.up ℤ) i).obj I)),
      a = 0) : X.Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  apply h
  intro I hI a
  obtain ⟨f, rfl⟩ := to_single i I a
  have he := hx i I (homClass k f)
  unfold homClass at he
  obtain ⟨w, hw⟩ := (DGExt.mk_eq_zero_iff_exists (m := -1) (by omega)).1 he
  have e : Homotopy f 0 := (Cochain.equivHomotopy _ _).symm ⟨w, by
    rw [Cochain.ofHom_zero, add_zero]; exact hw.symm⟩
  rw [e.homologyMap_eq, homologyMap_zero, zero_comp]

/- A map bijective on classes into all single injectives is a quasi-isomorphism. -/
theorem quasiIso_of_single_tests (h : InjectivesDetect A) {X Y : CochainComplex A ℤ}
    (f : X ⟶ Y) (hf : ∀ (j : ℤ) (I : A) [Injective I] (n : ℤ),
      Function.Bijective (pre k f n ((single A (.up ℤ) j).obj I))) : QuasiIso f := by
  have ha : (mappingCone f).Acyclic := by
    refine acyclic_of_tests k h _ ?_
    intro j I hI a
    let T := cochainCone k f
    have hz : T.iota.comp a (zero_add 0) = 0 := by
      apply (hf j I 0).1
      rw [map_zero]
      change T.cls.comp (T.iota.comp a _) _ = 0
      rw [← DGExt.comp_assoc _ _ _ (add_zero 0) _ (by omega), T.comp_iota, DGExt.zero_comp]
    obtain ⟨b, rfl⟩ := T.exists_pi_comp_eq (n := -1) (by omega) a hz
    obtain ⟨c, rfl⟩ := (hf j I (-1)).2 b
    change T.pi.comp (T.cls.comp c _) _ = 0
    rw [← DGExt.comp_assoc _ _ _ (add_zero 1) _ (by omega), T.pi_comp, DGExt.zero_comp]
  exact (quasiIso_iff_acyclic_mappingCone f).mpr ha

/- A map bijective on classes into all K-injective complexes is a quasi-isomorphism. -/
theorem quasiIso_of_tests (h : InjectivesDetect A) {X Y : CochainComplex A ℤ}
    (f : X ⟶ Y) (hf : ∀ (Z : CochainComplex A ℤ) [Z.IsKInjective] (n : ℤ),
      Function.Bijective (pre k f n Z)) : QuasiIso f := by
  refine quasiIso_of_single_tests k h f ?_
  intro i I hI
  have := CochainComplex.isKInjective_single I i
  exact hf _

open Preadditive in
/- A map bijective on maps into all injective objects is an isomorphism. -/
theorem iso_of_tests (h : InjectivesDetect A) {X Y : A} (f : X ⟶ Y)
    (hf : ∀ (I : A) [Injective I], Function.Bijective (fun g : Y ⟶ I => f ≫ g)) : IsIso f := by
  have he : Epi f := by
    have hz : IsZero (cokernel f) := by
      apply h
      intro I hI g
      rw [← cancel_epi (cokernel.π f)]
      apply (hf I).1
      dsimp only
      rw [cokernel.condition_assoc, cokernel.condition_assoc, zero_comp, zero_comp]
    rw [epi_iff_cancel_zero]
    intro T a ha
    rw [← cokernel.π_desc f a ha, hz.eq_of_src (cokernel.desc f a ha) 0, comp_zero]
  have hm : Mono f := by
    have hz : IsZero (kernel f) := by
      apply h
      intro I hI g
      obtain ⟨t, ht⟩ := (hf I).2 (Injective.factorThru g (kernel.ι f))
      change f ≫ t = _ at ht
      rw [← Injective.comp_factorThru g (kernel.ι f), ← ht, kernel.condition_assoc, zero_comp]
    rw [mono_iff_cancel_zero]
    intro T a ha
    rw [← kernel.lift_ι f a ha, hz.eq_of_tgt (kernel.lift f a ha) 0, zero_comp]
  exact isIso_of_mono_of_epi _

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
