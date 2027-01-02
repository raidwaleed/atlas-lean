/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MapTensorComplexCoherence

/-!
# Associativity of the actual coefficient tensorator on complexes

The two triple summand maps reduce composed complex tensorators to the
original coefficient tensorators. The native complex associator transports
these summands by the original coefficient associator. Thus the actual
complex associativity square is the original associativity law of F.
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
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) C]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) D]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) F]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]

@[reassoc]
private theorem ιTensorTriple_left_eq (K L M : CochainComplex C ℤ)
    (p q r n : ℤ) (h : (p + q) + r = n) :
    mapBifunctor₁₂.ι (curriedTensor C) (curriedTensor C)
        K L M (.up ℤ) (.up ℤ) p q r n h =
      (ιTensorObj K L p q (p + q) rfl ▷ M.X r) ≫
        ιTensorObj (tensorObj K L) M (p + q) r n h := by
  simpa only [curriedTensor_map_app] using
    mapBifunctor₁₂.ι_eq (F₁₂ := curriedTensor C) (G := curriedTensor C)
      (K₁ := K) (K₂ := L) (K₃ := M) (c₁₂ := ComplexShape.up ℤ)
      (c₄ := ComplexShape.up ℤ) p q r (p + q) n rfl h

@[reassoc]
private theorem ιTensorTriple_right_eq (K L M : CochainComplex C ℤ)
    (p q r n : ℤ) (h : (p + q) + r = n) :
    mapBifunctor₂₃.ι (curriedTensor C) (curriedTensor C)
        K L M (.up ℤ) (.up ℤ) (.up ℤ) p q r n h =
      (K.X p ◁ ιTensorObj L M q r (q + r) rfl) ≫
        ιTensorObj K (tensorObj L M) p (q + r) n (by omega) := by
  simpa only [curriedTensor_obj_map] using
    mapBifunctor₂₃.ι_eq (F := curriedTensor C) (G₂₃ := curriedTensor C)
      (K₁ := K) (K₂ := L) (K₃ := M) (c₁₂ := ComplexShape.up ℤ)
      (c₂₃ := ComplexShape.up ℤ) (c₄ := ComplexShape.up ℤ)
      p q r (q + r) n rfl (by
        change p + (q + r) = n
        exact (add_assoc p q r).symm.trans h)

@[reassoc]
private theorem ιTensorTriple_associator (K L M : CochainComplex C ℤ)
    (p q r n : ℤ) (h : (p + q) + r = n) :
    mapBifunctor₁₂.ι (curriedTensor C) (curriedTensor C)
        K L M (.up ℤ) (.up ℤ) p q r n h ≫ (associator K L M).hom.f n =
      (α_ (K.X p) (L.X q) (M.X r)).hom ≫
        mapBifunctor₂₃.ι (curriedTensor C) (curriedTensor C)
          K L M (.up ℤ) (.up ℤ) (.up ℤ) p q r n h := by
  exact ι_mapBifunctorAssociatorX_hom
    (associator := curriedAssociatorNatIso C) (K₁ := K) (K₂ := L) (K₃ := M)
    (c₁₂ := ComplexShape.up ℤ) (c₂₃ := ComplexShape.up ℤ)
    (c₄ := ComplexShape.up ℤ) p q r n h

/-- The composed left tensorator has the original coefficient formula on every triple. -/
@[reassoc]
theorem mapTensorComparison_triple_left (K L M : CochainComplex C ℤ)
    (p q r n : ℤ) (h : (p + q) + r = n) :
    mapBifunctor₁₂.ι (curriedTensor D) (curriedTensor D)
        ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L)
        ((F.mapHomologicalComplex (.up ℤ)).obj M)
        (.up ℤ) (.up ℤ) p q r n h ≫
        (tensorHom (mapTensorComparison F K L)
          (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj M))).f n ≫
        (mapTensorComparison F (tensorObj K L) M).f n =
      (Functor.LaxMonoidal.μ F (K.X p) (L.X q) ▷ F.obj (M.X r)) ≫
        Functor.LaxMonoidal.μ F (K.X p ⊗ L.X q) (M.X r) ≫
        F.map (mapBifunctor₁₂.ι (curriedTensor C) (curriedTensor C)
          K L M (.up ℤ) (.up ℤ) p q r n h) := by
  have hslide :
      (F.map (ιTensorObj K L p q (p + q) rfl) ▷ F.obj (M.X r)) ≫
          Functor.LaxMonoidal.μ F ((tensorObj K L).X (p + q)) (M.X r) ≫
          F.map (ιTensorObj (tensorObj K L) M (p + q) r n h) =
        Functor.LaxMonoidal.μ F (K.X p ⊗ L.X q) (M.X r) ≫
          F.map (ιTensorObj K L p q (p + q) rfl ▷ M.X r) ≫
          F.map (ιTensorObj (tensorObj K L) M (p + q) r n h) := by
    simpa only [F.map_id, MonoidalCategory.tensorHom_id] using
      Functor.LaxMonoidal.μ_natural_assoc F
        (ιTensorObj K L p q (p + q) rfl) (𝟙 (M.X r))
        (F.map (ιTensorObj (tensorObj K L) M (p + q) r n h))
  calc
    _ = ((ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj L) p q (p + q) rfl ≫
          (mapTensorComparison F K L).f (p + q)) ▷ F.obj (M.X r)) ≫
        ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj (tensorObj K L))
          ((F.mapHomologicalComplex (.up ℤ)).obj M) (p + q) r n h ≫
        (mapTensorComparison F (tensorObj K L) M).f n := by
      simp only [ιTensorTriple_left_eq, tensorHom, ι_mapBifunctorMap_assoc,
        curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
        Functor.map_id, MonoidalCategory.whiskerLeft_id,
        MonoidalCategory.comp_whiskerRight, Category.id_comp, Category.assoc]
      let Q := F.mapHomologicalComplex (.up ℤ)
      let a := ιTensorObj (Q.obj K) (Q.obj L) p q (p + q) rfl ▷ (Q.obj M).X r
      let b := (mapTensorComparison F K L).f (p + q) ▷ (Q.obj M).X r
      let tail := ιMapBifunctor (Q.obj (tensorObj K L)) (Q.obj M)
          (curriedTensor D) (.up ℤ) (p + q) r n h ≫
        (mapTensorComparison F (tensorObj K L) M).f n
      change a ≫ b ≫ 𝟙 _ ≫ tail = a ≫ b ≫ tail
      exact congrArg (fun x => a ≫ b ≫ x) (Category.id_comp tail)
    _ = (Functor.LaxMonoidal.μ F (K.X p) (L.X q) ▷ F.obj (M.X r)) ≫
        (F.map (ιTensorObj K L p q (p + q) rfl) ▷ F.obj (M.X r)) ≫
        ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj (tensorObj K L))
          ((F.mapHomologicalComplex (.up ℤ)).obj M) (p + q) r n h ≫
        (mapTensorComparison F (tensorObj K L) M).f n := by
      rw [ι_mapTensorComparison]
      simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = (Functor.LaxMonoidal.μ F (K.X p) (L.X q) ▷ F.obj (M.X r)) ≫
        (F.map (ιTensorObj K L p q (p + q) rfl) ▷ F.obj (M.X r)) ≫
        Functor.LaxMonoidal.μ F ((tensorObj K L).X (p + q)) (M.X r) ≫
        F.map (ιTensorObj (tensorObj K L) M (p + q) r n h) := by
      rw [ι_mapTensorComparison]
    _ = _ := by
      simp only [ιTensorTriple_left_eq, F.map_comp, Category.assoc]
      rw [hslide]

/-- The composed right tensorator has the original coefficient formula on every triple. -/
@[reassoc]
theorem mapTensorComparison_triple_right (K L M : CochainComplex C ℤ)
    (p q r n : ℤ) (h : (p + q) + r = n) :
    mapBifunctor₂₃.ι (curriedTensor D) (curriedTensor D)
        ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L)
        ((F.mapHomologicalComplex (.up ℤ)).obj M)
        (.up ℤ) (.up ℤ) (.up ℤ) p q r n h ≫
        (tensorHom (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K))
          (mapTensorComparison F L M)).f n ≫
        (mapTensorComparison F K (tensorObj L M)).f n =
      (F.obj (K.X p) ◁ Functor.LaxMonoidal.μ F (L.X q) (M.X r)) ≫
        Functor.LaxMonoidal.μ F (K.X p) (L.X q ⊗ M.X r) ≫
        F.map (mapBifunctor₂₃.ι (curriedTensor C) (curriedTensor C)
          K L M (.up ℤ) (.up ℤ) (.up ℤ) p q r n h) := by
  have hslide :
      (F.obj (K.X p) ◁ F.map (ιTensorObj L M q r (q + r) rfl)) ≫
          Functor.LaxMonoidal.μ F (K.X p) ((tensorObj L M).X (q + r)) ≫
          F.map (ιTensorObj K (tensorObj L M) p (q + r) n (by omega)) =
        Functor.LaxMonoidal.μ F (K.X p) (L.X q ⊗ M.X r) ≫
          F.map (K.X p ◁ ιTensorObj L M q r (q + r) rfl) ≫
          F.map (ιTensorObj K (tensorObj L M) p (q + r) n (by omega)) := by
    simpa only [F.map_id, MonoidalCategory.id_tensorHom] using
      Functor.LaxMonoidal.μ_natural_assoc F (𝟙 (K.X p))
        (ιTensorObj L M q r (q + r) rfl)
        (F.map (ιTensorObj K (tensorObj L M) p (q + r) n (by omega)))
  calc
    _ = (F.obj (K.X p) ◁
        (ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj L)
          ((F.mapHomologicalComplex (.up ℤ)).obj M) q r (q + r) rfl ≫
          (mapTensorComparison F L M).f (q + r))) ≫
        ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj (tensorObj L M))
          p (q + r) n (by omega) ≫
        (mapTensorComparison F K (tensorObj L M)).f n := by
      simp only [ιTensorTriple_right_eq, tensorHom, ι_mapBifunctorMap_assoc,
        curriedTensor_map_app, curriedTensor_obj_map, HomologicalComplex.id_f,
        Functor.map_id, MonoidalCategory.id_whiskerRight,
        MonoidalCategory.whiskerLeft_comp, Category.id_comp, Category.assoc]
      let Q := F.mapHomologicalComplex (.up ℤ)
      let a := (Q.obj K).X p ◁ ιTensorObj (Q.obj L) (Q.obj M) q r (q + r) rfl
      have hright : p + (q + r) = n := (add_assoc p q r).symm.trans h
      let tail := ((Q.obj K).X p ◁ (mapTensorComparison F L M).f (q + r)) ≫
        ιMapBifunctor (Q.obj K) (Q.obj (tensorObj L M))
          (curriedTensor D) (.up ℤ) p (q + r) n hright ≫
        (mapTensorComparison F K (tensorObj L M)).f n
      change a ≫ 𝟙 _ ≫ tail = a ≫ tail
      exact congrArg (fun x => a ≫ x) (Category.id_comp tail)
    _ = (F.obj (K.X p) ◁ Functor.LaxMonoidal.μ F (L.X q) (M.X r)) ≫
        (F.obj (K.X p) ◁ F.map (ιTensorObj L M q r (q + r) rfl)) ≫
        ιTensorObj ((F.mapHomologicalComplex (.up ℤ)).obj K)
          ((F.mapHomologicalComplex (.up ℤ)).obj (tensorObj L M))
          p (q + r) n (by omega) ≫
        (mapTensorComparison F K (tensorObj L M)).f n := by
      rw [ι_mapTensorComparison]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = (F.obj (K.X p) ◁ Functor.LaxMonoidal.μ F (L.X q) (M.X r)) ≫
        (F.obj (K.X p) ◁ F.map (ιTensorObj L M q r (q + r) rfl)) ≫
        Functor.LaxMonoidal.μ F (K.X p) ((tensorObj L M).X (q + r)) ≫
        F.map (ιTensorObj K (tensorObj L M) p (q + r) n (by omega)) := by
      rw [ι_mapTensorComparison]
    _ = _ := by
      simp only [ιTensorTriple_right_eq, F.map_comp, Category.assoc]
      rw [hslide]

/-- The actual complex tensorator satisfies the original associativity square. -/
theorem mapTensorComparison_associativity (K L M : CochainComplex C ℤ) :
    tensorHom (mapTensorComparison F K L)
        (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj M)) ≫
        mapTensorComparison F (tensorObj K L) M ≫
        (F.mapHomologicalComplex (.up ℤ)).map (associator K L M).hom =
      (associator ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L)
        ((F.mapHomologicalComplex (.up ℤ)).obj M)).hom ≫
        tensorHom (𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj K))
          (mapTensorComparison F L M) ≫
        mapTensorComparison F K (tensorObj L M) := by
  apply HomologicalComplex.hom_f_injective
  funext n
  simp only [HomologicalComplex.comp_f, Category.assoc]
  apply mapBifunctor₁₂.hom_ext (F₁₂ := curriedTensor D) (G := curriedTensor D)
    (c₁₂ := ComplexShape.up ℤ) (c₄ := ComplexShape.up ℤ)
  intro p q r h
  change (p + q) + r = n at h
  simp only [Functor.mapHomologicalComplex_map_f]
  refine (mapTensorComparison_triple_left_assoc F K L M p q r n h
    (F.map ((associator K L M).hom.f n))).trans ?_
  rw [← F.map_comp, ιTensorTriple_associator K L M p q r n h, F.map_comp,
    ιTensorTriple_associator_assoc ((F.mapHomologicalComplex (.up ℤ)).obj K)
      ((F.mapHomologicalComplex (.up ℤ)).obj L) ((F.mapHomologicalComplex (.up ℤ)).obj M)
      p q r n h,
    mapTensorComparison_triple_right F K L M p q r n h]
  exact Functor.LaxMonoidal.associativity_assoc F (K.X p) (L.X q) (M.X r)
    (F.map (mapBifunctor₂₃.ι (curriedTensor C) (curriedTensor C)
      K L M (.up ℤ) (.up ℤ) (.up ℤ) p q r n h))

end HomologicalComplex
