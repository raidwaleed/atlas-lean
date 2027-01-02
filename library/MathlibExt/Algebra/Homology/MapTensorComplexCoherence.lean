/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MapTensorComplex
public import Mathlib.Algebra.Homology.Single

/-!
# Coherence data for the actual coefficient tensorator on complexes

The tensorator is natural by its signed cochain characteristic. The unit
comparison comes from the native single-complex charts, the original
coefficient unit, and preservation of zero objects by an additive functor.
These constructions do not assume a monoidal structure on the lifted functor.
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

private theorem map_isZero (X : C) (hX : IsZero X) : IsZero (F.obj X) := by
  apply (IsZero.iff_id_eq_zero _).2
  rw [← F.map_id, hX.eq_of_src (𝟙 X) (0 : X ⟶ X), F.map_zero]

section Unit

variable [IsIso (Functor.LaxMonoidal.ε F)]

/-- The actual degreewise unit comparison uses the coefficient unit at zero
and the unique zero-object comparison in every other degree. -/
def mapTensorUnitXIso (n : ℤ) :
    (tensorUnit D (.up ℤ)).X n ≅ F.obj ((tensorUnit C (.up ℤ)).X n) :=
  if hn : n = 0 then
    singleObjXIsoOfEq (.up ℤ) (0 : ℤ) (𝟙_ D) n hn ≪≫
      asIso (Functor.LaxMonoidal.ε F) ≪≫
      (F.mapIso (singleObjXIsoOfEq (.up ℤ) (0 : ℤ) (𝟙_ C) n hn)).symm
  else
    (isZero_single_obj_X (.up ℤ) (0 : ℤ) (𝟙_ D) n hn).iso
      (by exact map_isZero F _ (isZero_single_obj_X (.up ℤ) (0 : ℤ) (𝟙_ C) n hn))

/-- The single-complex comparisons form the actual complex unit isomorphism. -/
def mapTensorUnitIso :
    tensorUnit D (.up ℤ) ≅
      (F.mapHomologicalComplex (.up ℤ)).obj (tensorUnit C (.up ℤ)) :=
  HomologicalComplex.Hom.isoOfComponents (mapTensorUnitXIso F) (by
    intro i j hij
    simp only [Functor.mapHomologicalComplex_obj_d, tensorUnit, single_obj_d,
      F.map_zero, comp_zero, zero_comp])

/-- The original coefficient unit is the degree-zero component in the native charts. -/
@[simp]
theorem mapTensorUnitXIso_hom_zero :
    (mapTensorUnitXIso F 0).hom =
      (singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ D)).hom ≫
        Functor.LaxMonoidal.ε F ≫
        F.map (singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ C)).inv := by
  simp only [mapTensorUnitXIso, dite_true, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, asIso_hom, singleObjXSelf, Category.assoc]

/-- The actual complex unit map retains the native degree-zero coefficient formula. -/
@[simp]
theorem mapTensorUnitIso_hom_f_zero :
    (mapTensorUnitIso F).hom.f 0 =
      (singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ D)).hom ≫
        Functor.LaxMonoidal.ε F ≫
        F.map (singleObjXSelf (.up ℤ) (0 : ℤ) (𝟙_ C)).inv := by
  change (mapTensorUnitXIso F 0).hom = _
  exact mapTensorUnitXIso_hom_zero F

end Unit

section Naturality

variable [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) C]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) D]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) F]
  {K₁ K₂ L₁ L₂ : CochainComplex C ℤ}

/-- Naturality of the actual complex tensorator follows from its original
homogeneous tensor equation, specialized to genuine degree-zero complex maps. -/
@[reassoc]
theorem mapTensorComparison_naturality (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) :
    tensorHom ((F.mapHomologicalComplex (.up ℤ)).map f)
        ((F.mapHomologicalComplex (.up ℤ)).map g) ≫ mapTensorComparison F L₁ L₂ =
      mapTensorComparison F K₁ K₂ ≫
        (F.mapHomologicalComplex (.up ℤ)).map (tensorHom f g) := by
  apply CochainComplex.HomComplex.Cochain.ofHom_injective
  have h := CochainComplex.HomComplex.Cochain.map_tensor_comparison F
    (CochainComplex.HomComplex.Cochain.ofHom f)
    (CochainComplex.HomComplex.Cochain.ofHom g)
  simpa only [CochainComplex.HomComplex.Cochain.tensor_ofHom,
    CochainComplex.HomComplex.Cochain.map_ofHom,
    ← CochainComplex.HomComplex.Cochain.ofHom_comp] using h.symm

end Naturality

end HomologicalComplex
