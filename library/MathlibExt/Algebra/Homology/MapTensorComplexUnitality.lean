/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MapTensorComplexCoherence
public import MathlibExt.Algebra.Homology.TensorUnitor

/-!
# Unitality of the actual coefficient tensorator on complexes

The degree-zero unit chart reduces each nonzero tensor-unit summand to
the original coefficient-functor unit law. Every other summand has a zero
source. The native complex-unitor summand equations then give both actual
complex unitality equations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex

universe uC vC uD vD

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]
  [IsIso (Functor.LaxMonoidal.ε F)]

private theorem tensor_isZero_left {X Y : D} (hX : IsZero X) : IsZero (X ⊗ Y) := by
  apply (IsZero.iff_id_eq_zero _).2
  rw [← MonoidalCategory.id_tensorHom_id, (IsZero.iff_id_eq_zero X).1 hX,
    MonoidalPreadditive.zero_tensor]

private theorem tensor_isZero_right {X Y : D} (hY : IsZero Y) : IsZero (X ⊗ Y) := by
  apply (IsZero.iff_id_eq_zero _).2
  rw [← MonoidalCategory.id_tensorHom_id, (IsZero.iff_id_eq_zero Y).1 hY,
    MonoidalPreadditive.tensor_zero]

/-- The native zero-degree unit chart satisfies the left coefficient unit law. -/
theorem mapTensorUnit_cell_left_unit (X : C) :
    ((mapTensorUnitIso F).hom.f 0 ▷ F.obj X) ≫
        Functor.LaxMonoidal.μ F ((tensorUnit C (.up ℤ)).X 0) X ≫
        F.map (((singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ C)).hom ▷ X) ≫ (λ_ X).hom) =
      ((singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ D)).hom ▷ F.obj X) ≫
        (λ_ (F.obj X)).hom := by
  let e := singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ C)
  have hslide :
      (F.map e.inv ▷ F.obj X) ≫
          Functor.LaxMonoidal.μ F ((tensorUnit C (.up ℤ)).X 0) X ≫
          F.map ((e.hom ▷ X) ≫ (λ_ X).hom) =
        Functor.LaxMonoidal.μ F (𝟙_ C) X ≫ F.map (e.inv ▷ X) ≫
          F.map ((e.hom ▷ X) ≫ (λ_ X).hom) := by
    simpa only [F.map_id, MonoidalCategory.tensorHom_id] using
      Functor.LaxMonoidal.μ_natural_assoc F e.inv (𝟙 X)
        (F.map ((e.hom ▷ X) ≫ (λ_ X).hom))
  have hcancel : F.map (e.inv ▷ X) ≫ F.map ((e.hom ▷ X) ≫ (λ_ X).hom) =
      F.map (λ_ X).hom := by
    rw [← F.map_comp, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight,
      Iso.inv_hom_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [mapTensorUnitIso_hom_f_zero]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
  change ((singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ D)).hom ▷ F.obj X) ≫
      (Functor.LaxMonoidal.ε F ▷ F.obj X) ≫
      (F.map e.inv ▷ F.obj X) ≫
      Functor.LaxMonoidal.μ F ((tensorUnit C (.up ℤ)).X 0) X ≫
      F.map ((e.hom ▷ X) ≫ (λ_ X).hom) = _
  rw [hslide, hcancel, Functor.LaxMonoidal.left_unitality]

/-- The native zero-degree unit chart satisfies the right coefficient unit law. -/
theorem mapTensorUnit_cell_right_unit (X : C) :
    (F.obj X ◁ (mapTensorUnitIso F).hom.f 0) ≫
        Functor.LaxMonoidal.μ F X ((tensorUnit C (.up ℤ)).X 0) ≫
        F.map ((X ◁ (singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ C)).hom) ≫ (ρ_ X).hom) =
      (F.obj X ◁ (singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ D)).hom) ≫
        (ρ_ (F.obj X)).hom := by
  let e := singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ C)
  have hslide :
      (F.obj X ◁ F.map e.inv) ≫
          Functor.LaxMonoidal.μ F X ((tensorUnit C (.up ℤ)).X 0) ≫
          F.map ((X ◁ e.hom) ≫ (ρ_ X).hom) =
        Functor.LaxMonoidal.μ F X (𝟙_ C) ≫ F.map (X ◁ e.inv) ≫
          F.map ((X ◁ e.hom) ≫ (ρ_ X).hom) := by
    simpa only [F.map_id, MonoidalCategory.id_tensorHom] using
      Functor.LaxMonoidal.μ_natural_assoc F (𝟙 X) e.inv
        (F.map ((X ◁ e.hom) ≫ (ρ_ X).hom))
  have hcancel : F.map (X ◁ e.inv) ≫ F.map ((X ◁ e.hom) ≫ (ρ_ X).hom) =
      F.map (ρ_ X).hom := by
    rw [← F.map_comp, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [mapTensorUnitIso_hom_f_zero]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  change (F.obj X ◁ (singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ D)).hom) ≫
      (F.obj X ◁ Functor.LaxMonoidal.ε F) ≫
      (F.obj X ◁ F.map e.inv) ≫
      Functor.LaxMonoidal.μ F X ((tensorUnit C (.up ℤ)).X 0) ≫
      F.map ((X ◁ e.hom) ≫ (ρ_ X).hom) = _
  rw [hslide, hcancel, Functor.LaxMonoidal.right_unitality]

section Complexes

variable [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) C]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) D]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) F]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]

/-- The constructed tensorator and unit satisfy the actual left complex unit equation. -/
theorem mapTensorComparison_left_unitality (K : CochainComplex C ℤ) :
    tensorHom (mapTensorUnitIso F).hom (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        mapTensorComparison F (tensorUnit C (.up ℤ)) K ≫
        (F.mapHomologicalComplex (.up ℤ)).map (leftUnitor K).hom =
      (leftUnitor ((F.mapHomologicalComplex (.up ℤ)).obj K)).hom := by
  apply HomologicalComplex.hom_f_injective
  funext n
  apply mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
  intro p q hpq
  by_cases hp : p = 0
  · subst p
    change 0 + q = n at hpq
    have hq : q = n := by simpa only [zero_add] using hpq
    subst q
    simp only [HomologicalComplex.comp_f, tensorHom, ι_mapBifunctorMap_assoc,
      curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
      Functor.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
    let Q := F.mapHomologicalComplex (.up ℤ)
    let w := (mapTensorUnitIso F).hom.f 0 ▷ (Q.obj K).X n
    let tail := ιMapBifunctor (Q.obj (tensorUnit C (.up ℤ))) (Q.obj K)
        (curriedTensor D) (.up ℤ) 0 n n hpq ≫
      (mapTensorComparison F (tensorUnit C (.up ℤ)) K).f n ≫
      (Q.map (leftUnitor K).hom).f n
    change w ≫ 𝟙 _ ≫ tail = _
    refine (congrArg (fun x => w ≫ x) (Category.id_comp tail)).trans ?_
    dsimp only [w, tail, Q]
    simp only [Functor.mapHomologicalComplex_map_f]
    change ((mapTensorUnitIso F).hom.f 0 ▷ F.obj (K.X n)) ≫
        ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj (tensorUnit C (.up ℤ)))
          ((F.mapHomologicalComplex (.up ℤ)).obj K) 0 n n (zero_add n) ≫
        (mapTensorComparison F (tensorUnit C (.up ℤ)) K).f n ≫
        F.map ((leftUnitor K).hom.f n) = _
    rw [ι_mapTensorComparison_assoc, ← F.map_comp,
      ιTensorObj_leftUnitor_hom, ιTensorObj_leftUnitor_hom]
    exact mapTensorUnit_cell_left_unit F (K.X n)
  · exact (tensor_isZero_left
      (isZero_single_obj_X (.up ℤ) (0 : ℤ) (𝟙_ D) p hp)).eq_of_src _ _

/-- The constructed tensorator and unit satisfy the actual right complex unit equation. -/
theorem mapTensorComparison_right_unitality (K : CochainComplex C ℤ) :
    tensorHom (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K)) (mapTensorUnitIso F).hom ≫
        mapTensorComparison F K (tensorUnit C (.up ℤ)) ≫
        (F.mapHomologicalComplex (.up ℤ)).map (rightUnitor K).hom =
      (rightUnitor ((F.mapHomologicalComplex (.up ℤ)).obj K)).hom := by
  apply HomologicalComplex.hom_f_injective
  funext n
  apply mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
  intro p q hpq
  by_cases hq : q = 0
  · subst q
    change p + 0 = n at hpq
    have hp : p = n := by simpa only [add_zero] using hpq
    subst p
    simp only [HomologicalComplex.comp_f, tensorHom, ι_mapBifunctorMap_assoc,
      curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
      Functor.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Category.assoc]
    let Q := F.mapHomologicalComplex (.up ℤ)
    let tail := ((Q.obj K).X n ◁ (mapTensorUnitIso F).hom.f 0) ≫
      ιMapBifunctor (Q.obj K) (Q.obj (tensorUnit C (.up ℤ)))
        (curriedTensor D) (.up ℤ) n 0 n hpq ≫
      (mapTensorComparison F K (tensorUnit C (.up ℤ))).f n ≫
      (Q.map (rightUnitor K).hom).f n
    change 𝟙 _ ≫ tail = _
    refine (Category.id_comp tail).trans ?_
    dsimp only [tail, Q]
    simp only [Functor.mapHomologicalComplex_map_f]
    change (F.obj (K.X n) ◁ (mapTensorUnitIso F).hom.f 0) ≫
        ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj (tensorUnit C (.up ℤ)))
          n 0 n (add_zero n) ≫
        (mapTensorComparison F K (tensorUnit C (.up ℤ))).f n ≫
        F.map ((rightUnitor K).hom.f n) = _
    rw [ι_mapTensorComparison_assoc, ← F.map_comp,
      ιTensorObj_rightUnitor_hom, ιTensorObj_rightUnitor_hom]
    exact mapTensorUnit_cell_right_unit F (K.X n)
  · exact (tensor_isZero_right
      (isZero_single_obj_X (.up ℤ) (0 : ℤ) (𝟙_ D) q hq)).eq_of_src _ _

end Complexes

end HomologicalComplex
