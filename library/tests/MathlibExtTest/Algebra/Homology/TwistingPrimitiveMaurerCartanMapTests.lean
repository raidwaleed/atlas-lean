/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.TwistingConvolutionMonoid
import MathlibExt.Algebra.Homology.TwistingConvolutionTransport
import MathlibExt.Algebra.Homology.TwistingMaurerCartanLaws
import MathlibExt.CategoryTheory.DGSource.MonoidalPreadditive
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Tactic

/-!
# Nonzero primitive Maurer–Cartan transport

The actual primitive coalgebra is `I ⊕ I[-1]`. Its primitive generator maps to
the coefficient coordinates `(1,2,3)` in the native limit of three unit monoids.
Primitive scaling by two and a coefficient transposition give coordinate four.
Two bundled transports with source scalings two and three give coordinates
eighteen and twelve when the two coefficient transpositions change order.

The coalgebra structures and morphisms, nonzero Maurer–Cartan cochain, and
coefficient monoid maps are constructed explicitly. The readouts use
`MaurerCartan.map_tau` and `MaurerCartan.map_comp` on these actual bundles.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex CochainComplex.HomComplex.Cochain

namespace MathlibExtTest.TwistingPrimitiveMaurerCartanMap

private abbrev M := ModuleCat.{0} ℤ
private abbrev H := CochainComplex M ℤ
private abbrev I : H := 𝟙_ H
private abbrev Z : M := ModuleCat.of ℤ ℤ

local instance : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance

private lemma tensor_add_left_canonical {K L P Q : H}
    (f g : K ⟶ L) (h : P ⟶ Q) :
    HomologicalComplex.tensorHom (f + g) h =
      HomologicalComplex.tensorHom f h + HomologicalComplex.tensorHom g h := by
  apply HomComplex.Cochain.ofHom_injective
  simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
  exact HomComplex.Cochain.tensor_add_left (HomComplex.Cochain.ofHom f)
    (HomComplex.Cochain.ofHom g) (HomComplex.Cochain.ofHom h)
private lemma tensor_add_right_canonical {K L P Q : H}
    (f : K ⟶ L) (g h : P ⟶ Q) :
    HomologicalComplex.tensorHom f (g + h) =
      HomologicalComplex.tensorHom f g + HomologicalComplex.tensorHom f h := by
  apply HomComplex.Cochain.ofHom_injective
  simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
  exact HomComplex.Cochain.tensor_add_right (HomComplex.Cochain.ofHom f)
    (HomComplex.Cochain.ofHom g) (HomComplex.Cochain.ofHom h)

private instance : MonoidalPreadditive H where
  whiskerLeft_zero := by
    intro X Y Z
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerLeft_eq_mapBifunctorMap] using
        HomologicalComplex.tensorHom_zero (𝟙 X : X ⟶ X)
  zero_whiskerRight := by
    intro X Y Z
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerRight_eq_mapBifunctorMap] using
        HomologicalComplex.zero_tensorHom (𝟙 X : X ⟶ X)
  whiskerLeft_add := by
    intro X Y Z f g
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerLeft_eq_mapBifunctorMap] using
        tensor_add_right_canonical (𝟙 X) f g
  add_whiskerRight := by
    intro X Y Z f g
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerRight_eq_mapBifunctorMap] using
        tensor_add_left_canonical f g (𝟙 X)

private abbrev U : H := (HomologicalComplex.single M (ComplexShape.up ℤ) (-1)).obj Z
private abbrev C : H := I ⊞ U
private abbrev unitIn : I ⟶ C := biprod.inl (X := I) (Y := U)
private abbrev primitiveIn : U ⟶ C := biprod.inr (X := I) (Y := U)
private abbrev unitOut : C ⟶ I := biprod.fst (X := I) (Y := U)
private abbrev primitiveOut : C ⟶ U := biprod.snd (X := I) (Y := U)
private def counit : C ⟶ I := biprod.desc (𝟙 I) (0 : U ⟶ I)
private def comul : C ⟶ C ⊗ C :=
  biprod.desc
    ((λ_ I).inv ≫ (unitIn ⊗ₘ unitIn))
    ((λ_ U).inv ≫ (unitIn ⊗ₘ primitiveIn) +
      (ρ_ U).inv ≫ (primitiveIn ⊗ₘ unitIn))

private instance : ComonObj C where
  counit := counit
  comul := comul
  counit_comul := by
    apply biprod.hom_ext' (X := I) (Y := U)
    · simp only [← Category.assoc, comul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, counit, biprod.inl_desc,
        MonoidalCategory.id_tensorHom]
      monoidal
    · simp only [← Category.assoc, comul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, counit,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.zero_tensor,
        zero_comp, comp_zero, add_zero, zero_add, MonoidalCategory.id_tensorHom]
      monoidal
  comul_counit := by
    apply biprod.hom_ext' (X := I) (Y := U)
    · simp only [← Category.assoc, comul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, counit, biprod.inl_desc,
        MonoidalCategory.tensorHom_id]
      monoidal
    · simp only [← Category.assoc, comul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, counit,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.tensor_zero,
        zero_comp, comp_zero, add_zero, zero_add, MonoidalCategory.tensorHom_id]
      monoidal
  comul_assoc := by
    apply biprod.hom_ext' (X := I) (Y := U)
    · simp only [← Category.assoc, comul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, biprod.inl_desc]
      monoidal
    · simp only [← Category.assoc, comul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.tensor_add,
        MonoidalPreadditive.add_tensor, add_assoc]
      congr 1
      · monoidal
      · congr 1 <;> monoidal

private def scale (r : ℤ) : C ⟶ C := biprod.map (𝟙 I) (r • 𝟙 U)
private lemma scale_inl (r : ℤ) : unitIn ≫ scale r = unitIn :=
  (biprod.inl_map (𝟙 I) (r • 𝟙 U)).trans (Category.id_comp unitIn)
private lemma scale_inr (r : ℤ) : primitiveIn ≫ scale r = (r • 𝟙 U) ≫ primitiveIn :=
  biprod.inr_map (𝟙 I) (r • 𝟙 U)
private instance (r : ℤ) : IsComonHom (scale r) where
  hom_counit := by
    change scale r ≫ counit = counit
    apply biprod.hom_ext' (X := I) (Y := U) <;> simp [scale, counit]
  hom_comul := by
    change scale r ≫ comul = comul ≫ (scale r ⊗ₘ scale r)
    apply biprod.hom_ext' (X := I) (Y := U)
    · simp only [← Category.assoc, scale, biprod.inl_map, Category.id_comp,
        comul, biprod.inl_desc]
      rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    · let left : U ⟶ C ⊗ C := (λ_ U).inv ≫ (unitIn ⊗ₘ primitiveIn)
      let right : U ⟶ C ⊗ C := (ρ_ U).inv ≫ (primitiveIn ⊗ₘ unitIn)
      let t : C ⊗ C ⟶ C ⊗ C := scale r ⊗ₘ scale r
      have hLeg : primitiveIn ≫ comul = left + right :=
        biprod.inr_desc ((λ_ I).inv ≫ (unitIn ⊗ₘ unitIn)) (left + right)
      have hLeft : left ≫ t = r • left := by
        change ((λ_ U).inv ≫ (unitIn ⊗ₘ primitiveIn)) ≫ (scale r ⊗ₘ scale r) =
          r • ((λ_ U).inv ≫ (unitIn ⊗ₘ primitiveIn))
        rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, scale_inl r, scale_inr r,
          Preadditive.zsmul_comp, Category.id_comp, CategoryTheory.tensorHom_zsmul,
          Preadditive.comp_zsmul]
      have hRight : right ≫ t = r • right := by
        change ((ρ_ U).inv ≫ (primitiveIn ⊗ₘ unitIn)) ≫ (scale r ⊗ₘ scale r) =
          r • ((ρ_ U).inv ≫ (primitiveIn ⊗ₘ unitIn))
        rw [Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, scale_inr r, scale_inl r,
          Preadditive.zsmul_comp, Category.id_comp, CategoryTheory.zsmul_tensorHom,
          Preadditive.comp_zsmul]
      calc
        primitiveIn ≫ (scale r ≫ comul) = (primitiveIn ≫ scale r) ≫ comul :=
          (Category.assoc _ _ _).symm
        _ = r • (primitiveIn ≫ comul) := by
          rw [scale_inr r, Category.assoc, Preadditive.zsmul_comp, Category.id_comp]
        _ = r • (left + right) := congrArg (fun f : U ⟶ C ⊗ C => r • f) hLeg
        _ = (left + right) ≫ t := by
          rw [smul_add, Preadditive.add_comp, hLeft, hRight]
        _ = primitiveIn ≫ (comul ≫ t) :=
          (congrArg (fun f : U ⟶ C ⊗ C => f ≫ t) hLeg).symm.trans (Category.assoc _ _ _)

private lemma scale_comp (r s : ℤ) : scale r ≫ scale s = scale (r * s) := by
  have hU : (r • (𝟙 U : U ⟶ U)) ≫ (s • 𝟙 U) = (r * s) • 𝟙 U := by
    rw [Preadditive.zsmul_comp, Category.id_comp]
    exact smul_smul r s (𝟙 U)
  apply biprod.hom_ext' (X := I) (Y := U)
  · calc
      unitIn ≫ (scale r ≫ scale s) = (unitIn ≫ scale r) ≫ scale s :=
        (Category.assoc _ _ _).symm
      _ = unitIn :=
        (congrArg (fun k : I ⟶ C => k ≫ scale s) (scale_inl r)).trans (scale_inl s)
      _ = unitIn ≫ scale (r * s) := (scale_inl (r * s)).symm
  · calc
      primitiveIn ≫ (scale r ≫ scale s) = (primitiveIn ≫ scale r) ≫ scale s :=
        (Category.assoc _ _ _).symm
      _ = ((r • 𝟙 U) ≫ primitiveIn) ≫ scale s :=
        congrArg (fun k : U ⟶ C => k ≫ scale s) (scale_inr r)
      _ = (r • 𝟙 U) ≫ ((s • 𝟙 U) ≫ primitiveIn) :=
        (Category.assoc _ _ _).trans (congrArg (fun k : U ⟶ C => (r • 𝟙 U) ≫ k) (scale_inr s))
      _ = ((r * s) • 𝟙 U) ≫ primitiveIn :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun k : U ⟶ U => k ≫ primitiveIn) hU)
      _ = primitiveIn ≫ scale (r * s) := (scale_inr (r * s)).symm

private abbrev diagram : Discrete (Fin 3) ⥤ Mon H := Discrete.functor (fun _ => Mon.mk I)
private abbrev underlying : Discrete (Fin 3) ⥤ H := diagram ⋙ Mon.forget H
private abbrev ordinaryCone : Cone underlying := limit.cone underlying
private abbrev ordinaryIsLimit : IsLimit ordinaryCone := limit.isLimit underlying
private abbrev monoidCone : Cone diagram := Mon.limitCone diagram ordinaryCone ordinaryIsLimit
private abbrev monoidIsLimit : IsLimit monoidCone :=
  Mon.limitConeIsLimit diagram ordinaryCone ordinaryIsLimit
private abbrev algebra : Mon H := monoidCone.pt
private abbrev A : H := algebra.X
private instance : MonObj A := algebra.mon
private abbrev projectionMon (i : Fin 3) : algebra ⟶ Mon.mk I := monoidCone.π.app ⟨i⟩
private abbrev projectionHom (i : Fin 3) : A ⟶ I := (projectionMon i).hom
private instance (i : Fin 3) : IsMonHom (projectionHom i) := (projectionMon i).isMonHom_hom

private def weights (i : Fin 3) : ℤ := (i.val : ℤ) + 1
private def valueCone : Cone underlying where
  pt := I
  π := Discrete.natTrans (fun j => weights j.as • 𝟙 I)
private def valueHom : I ⟶ A := limit.lift underlying valueCone
private lemma value_projection (i : Fin 3) : valueHom ≫ projectionHom i = weights i • 𝟙 I :=
  limit.lift_π valueCone ⟨i⟩

private abbrev unitCoordinate : I.X 0 ≅ Z := singleObjXSelf (ComplexShape.up ℤ) 0 Z
private abbrev primitiveCoordinate : U.X (-1) ≅ Z := singleObjXSelf (ComplexShape.up ℤ) (-1) Z
private def tau : HomComplex.Cochain C A 1 :=
  HomComplex.Cochain.single (p := -1) (q := 0)
    (primitiveOut.f (-1) ≫ primitiveCoordinate.hom ≫
      unitCoordinate.inv ≫ valueHom.f 0) 1

private lemma scalar_degree_two_zero (f : HomComplex.Cochain C I 2) : f = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  by_cases hq : q = 0
  · subst q
    have hp0 : p ≠ 0 := by omega
    have hpm : p ≠ -1 := by omega
    have hI := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ M) p hp0
    have hU := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) Z p hpm
    have hC : IsZero (C.X p) := by
      rw [IsZero.iff_id_eq_zero]
      have ht : 𝟙 (C.X p) =
          unitOut.f p ≫ unitIn.f p +
          primitiveOut.f p ≫ primitiveIn.f p := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.add_f_apply,
          HomologicalComplex.id_f] using HomologicalComplex.congr_hom
            (biprod.total : unitOut ≫ unitIn +
              primitiveOut ≫ primitiveIn = 𝟙 C).symm p
      have hf : unitOut.f p = 0 := hI.eq_of_tgt _ _
      have hg : primitiveOut.f p = 0 := hU.eq_of_tgt _ _
      simpa only [hf, hg, zero_comp, zero_add] using ht
    exact hC.eq_of_src _ _
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ M) q hq).eq_of_tgt _ _

private lemma degree_two_zero (f : HomComplex.Cochain C A 2) : f = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  let E := HomologicalComplex.eval M (ComplexShape.up ℤ) q
  have hlim := isLimitOfPreserves E ordinaryIsLimit
  apply hlim.hom_ext
  intro i
  change f.v p q hpq ≫ (projectionHom i.as).f q =
    (0 : C.X p ⟶ A.X q) ≫ (projectionHom i.as).f q
  rw [zero_comp]
  have h := HomComplex.Cochain.congr_v
    (scalar_degree_two_zero (f.comp (HomComplex.Cochain.ofHom (projectionHom i.as)) (add_zero 2)))
    p q hpq
  simpa only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.zero_v] using h

private def mc : MaurerCartan (R := ℤ) (C := C) (A := A) where
  tau := tau
  isMC := by
    let curvature : HomComplex.Cochain C A (1 + 1 : ℤ) :=
      HomComplex.δ 1 (1 + 1) tau + conv tau tau
    exact degree_two_zero
      (@cast (HomComplex.Cochain C A (1 + 1 : ℤ)) (HomComplex.Cochain C A (2 : ℤ)) rfl curvature)

private abbrev primitiveBasis : C.X (-1) :=
  (primitiveIn.f (-1)).hom (primitiveCoordinate.inv.hom (1 : ℤ))

private def probe (i : Fin 3) : HomComplex.Cochain C A 1 →ₗ[ℤ] ℤ :=
  ({ toFun := fun f => unitCoordinate.hom.hom
       (((projectionHom i).f 0).hom ((f.v (-1) 0 rfl).hom primitiveBasis))
     map_zero' := by simp
     map_add' := by
       intro f g
       simp only [HomComplex.Cochain.add_v, ModuleCat.hom_add, LinearMap.add_apply, map_add] } :
    HomComplex.Cochain C A 1 →+ ℤ).toIntLinearMap

private lemma probe_apply (i : Fin 3) (f : HomComplex.Cochain C A 1) :
    probe i f = unitCoordinate.hom.hom
      (((projectionHom i).f 0).hom ((f.v (-1) 0 rfl).hom primitiveBasis)) := rfl

private lemma coordinate_one {N : M} (e : N ≅ Z) :
    e.hom.hom (e.inv.hom (1 : ℤ)) = (1 : ℤ) := by
  have h := congrArg (fun k : Z ⟶ Z => k.hom (1 : ℤ)) e.inv_hom_id
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using h

private lemma hom_zsmul_apply {N Q : M} (r : ℤ) (f : N ⟶ Q) (a : N) :
    (r • f).hom a = r • f.hom a := by
  let eval : (N →ₗ[ℤ] Q) →+ Q := LinearMap.evalAddMonoidHom a
  exact (congrArg (fun g : N →ₗ[ℤ] Q => g a) (ModuleCat.hom_zsmul r f)).trans
    (map_zsmul eval r f.hom)

private lemma scale_basis (r : ℤ) :
    ((scale r).f (-1)).hom primitiveBasis = r • primitiveBasis := by
  have h : primitiveIn.f (-1) ≫ (scale r).f (-1) = r • primitiveIn.f (-1) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zsmul_f_apply,
      HomologicalComplex.id_f, Preadditive.zsmul_comp, Category.id_comp] using
      HomologicalComplex.congr_hom (scale_inr r) (-1)
  have hi := congrArg (fun k : U.X (-1) ⟶ C.X (-1) =>
    k.hom (primitiveCoordinate.inv.hom (1 : ℤ))) h
  simpa only [primitiveBasis, ModuleCat.hom_comp, LinearMap.comp_apply, hom_zsmul_apply] using hi

private lemma probe_tau (i : Fin 3) : probe i mc.tau = weights i := by
  have hp : primitiveIn.f (-1) ≫ primitiveOut.f (-1) = 𝟙 (U.X (-1)) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      HomologicalComplex.congr_hom
        (biprod.inr_snd : primitiveIn ≫ primitiveOut = 𝟙 U) (-1)
  have hpin : (primitiveOut.f (-1)).hom primitiveBasis =
      primitiveCoordinate.inv.hom (1 : ℤ) := by
    have h := congrArg (fun k : U.X (-1) ⟶ U.X (-1) =>
      k.hom (primitiveCoordinate.inv.hom (1 : ℤ))) hp
    simpa only [primitiveBasis, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using h
  have hv : valueHom.f 0 ≫ (projectionHom i).f 0 = weights i • 𝟙 (I.X 0) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zsmul_f_apply,
      HomologicalComplex.id_f] using HomologicalComplex.congr_hom (value_projection i) 0
  have hval : ((projectionHom i).f 0).hom
      ((valueHom.f 0).hom (unitCoordinate.inv.hom (1 : ℤ))) =
      weights i • unitCoordinate.inv.hom (1 : ℤ) := by
    have h := congrArg (fun k : I.X 0 ⟶ I.X 0 => k.hom (unitCoordinate.inv.hom (1 : ℤ))) hv
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, hom_zsmul_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using h
  have hTau : mc.tau.v (-1) 0 rfl =
      primitiveOut.f (-1) ≫ primitiveCoordinate.hom ≫ unitCoordinate.inv ≫ valueHom.f 0 :=
    HomComplex.Cochain.single_v (K := C) (L := A) _ 1 rfl
  have hPrimitive : primitiveCoordinate.hom.hom (primitiveCoordinate.inv.hom (1 : ℤ)) =
      (1 : ℤ) := coordinate_one primitiveCoordinate
  have hUnit : unitCoordinate.hom.hom (unitCoordinate.inv.hom (1 : ℤ)) =
      (1 : ℤ) := coordinate_one unitCoordinate
  calc
    probe i mc.tau = weights i • (1 : ℤ) := by
      rw [probe_apply, hTau]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hpin, hPrimitive, hval,
        map_zsmul, hUnit]
    _ = weights i := (Int.zsmul_eq_mul _ _).trans (mul_one _)

private def permCone (e : Fin 3 ≃ Fin 3) : Cone diagram where
  pt := algebra
  π := Discrete.natTrans (fun j => projectionMon (e j.as))
private def permMon (e : Fin 3 ≃ Fin 3) : algebra ⟶ algebra := monoidIsLimit.lift (permCone e)
private abbrev perm (e : Fin 3 ≃ Fin 3) : A ⟶ A := (permMon e).hom
private instance (e : Fin 3 ≃ Fin 3) : IsMonHom (perm e) := (permMon e).isMonHom_hom
private lemma perm_projection (e : Fin 3 ≃ Fin 3) (i : Fin 3) :
    perm e ≫ projectionHom i = projectionHom (e i) :=
  congrArg (fun f : algebra ⟶ Mon.mk I => f.hom) (monoidIsLimit.fac (permCone e) ⟨i⟩)

private lemma map_cochain (x : MaurerCartan (R := ℤ) (C := C) (A := A))
    (ψ : C ⟶ C) [IsComonHom ψ] (φ : A ⟶ A) [IsMonHom φ] :
    (x.map ψ φ).tau = sourceTargetMap ψ φ x.tau :=
  MaurerCartan.map_tau x ψ φ

private lemma mapped_scale_comp (x : MaurerCartan (R := ℤ) (C := C) (A := A))
    (r s : ℤ) (φ : A ⟶ A) [IsMonHom φ] :
    (x.map (scale r ≫ scale s) φ).tau = (x.map (scale (r * s)) φ).tau := by
  calc
    _ = sourceTargetMap (scale r ≫ scale s) φ x.tau := map_cochain x _ φ
    _ = sourceTargetMap (scale (r * s)) φ x.tau :=
      congrArg (fun ψ : C ⟶ C => sourceTargetMap ψ φ x.tau) (scale_comp r s)
    _ = _ := (map_cochain x _ φ).symm

private lemma mapped_probe (x : MaurerCartan (R := ℤ) (C := C) (A := A))
    (r : ℤ) (φ : A ⟶ A) [IsMonHom φ] (i j : Fin 3)
    (hφ : φ ≫ projectionHom i = projectionHom j) :
    probe i (x.map (scale r) φ).tau = r * probe j x.tau := by
  have hp : φ.f 0 ≫ (projectionHom i).f 0 = (projectionHom j).f 0 := by
    simpa only [HomologicalComplex.comp_f] using HomologicalComplex.congr_hom hφ 0
  have hProj (v : A.X 0) :
      ((projectionHom i).f 0).hom ((φ.f 0).hom v) = ((projectionHom j).f 0).hom v := by
    have h := congrArg (fun k : A.X 0 ⟶ I.X 0 => k.hom v) hp
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using h
  calc
    probe i (x.map (scale r) φ).tau = r • probe j x.tau := by
      rw [map_cochain x (scale r) φ, probe_apply i, probe_apply j, sourceTargetMap_v]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, scale_basis, map_zsmul, hProj]
    _ = r * probe j x.tau := Int.zsmul_eq_mul _ _

private abbrev swap01 : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
private abbrev swap02 : Fin 3 ≃ Fin 3 := Equiv.swap 0 2

example : mc.tau ≠ 0 := by
  intro h
  have hv := probe_tau 0
  rw [h, map_zero] at hv
  norm_num [weights] at hv
example : scale 2 ≠ 𝟙 C := by
  intro h
  have hv := mapped_probe mc 2 (𝟙 A) 0 0 (Category.id_comp (projectionHom 0))
  have hTau : (mc.map (scale 2) (𝟙 A)).tau = mc.tau := by
    calc
      _ = sourceTargetMap (scale 2) (𝟙 A) mc.tau := map_cochain mc _ _
      _ = sourceTargetMap (𝟙 C) (𝟙 A) mc.tau :=
        congrArg (fun ψ : C ⟶ C => sourceTargetMap ψ (𝟙 A) mc.tau) h
      _ = mc.tau := by rw [sourceTargetMap_id, AddMonoidHom.id_apply]
  rw [hTau, probe_tau] at hv
  norm_num [weights] at hv
example : perm swap01 ≠ 𝟙 A := by
  intro h
  have hp : projectionHom 0 = projectionHom 1 := by
    have eq := perm_projection swap01 0
    rw [h, Category.id_comp] at eq
    exact eq
  have hRead : probe 0 mc.tau = probe 1 mc.tau := by
    rw [probe_apply 0, probe_apply 1]
    exact congrArg (fun k : A ⟶ I => unitCoordinate.hom.hom
      ((k.f 0).hom ((mc.tau.v (-1) 0 rfl).hom primitiveBasis))) hp
  rw [probe_tau 0, probe_tau 1] at hRead
  norm_num [weights] at hRead

example : probe 0 (mc.map (scale 2) (perm swap01)).tau = 4 := by
  rw [mapped_probe mc 2 (perm swap01) 0 1 (perm_projection swap01 0), probe_tau]
  norm_num [weights]
example :
    (mc.map (scale 2) (perm swap01)).map (scale 3) (perm swap02) =
      mc.map (scale 3 ≫ scale 2) (perm swap01 ≫ perm swap02) :=
  MaurerCartan.map_comp mc (scale 2) (perm swap01) (scale 3) (perm swap02)
example : probe 0 ((mc.map (scale 2) (perm swap01)).map (scale 3) (perm swap02)).tau = 18 := by
  rw [MaurerCartan.map_comp, mapped_scale_comp mc 3 2 (perm swap01 ≫ perm swap02)]
  have hp : (perm swap01 ≫ perm swap02) ≫ projectionHom 0 = projectionHom 2 := by
    rw [Category.assoc, perm_projection, perm_projection]; rfl
  rw [mapped_probe mc (3 * 2) (perm swap01 ≫ perm swap02) 0 2 hp, probe_tau]
  norm_num [weights]
example : probe 0 ((mc.map (scale 2) (perm swap02)).map (scale 3) (perm swap01)).tau = 12 := by
  rw [MaurerCartan.map_comp, mapped_scale_comp mc 3 2 (perm swap02 ≫ perm swap01)]
  have hp : (perm swap02 ≫ perm swap01) ≫ projectionHom 0 = projectionHom 1 := by
    rw [Category.assoc, perm_projection, perm_projection]; rfl
  rw [mapped_probe mc (3 * 2) (perm swap02 ≫ perm swap01) 0 1 hp, probe_tau]
  norm_num [weights]

end MathlibExtTest.TwistingPrimitiveMaurerCartanMap
