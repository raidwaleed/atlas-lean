/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MapTensorComplexMonoidal
public import MathlibExt.Algebra.Homology.Convolution.Unit
public import MathlibExt.Algebra.Homology.Convolution.Differential

/-!
# Convolution transport by the constructed monoidal functor on complexes

The actual lifted functor carries the original monoid and comonoid to the
native mapped structures. Its homogeneous cochain map preserves convolution
and the canonical unit; the native Hom differential then transports the
actual curvature. No target monoid, comonoid, or curvature equation is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open scoped CategoryTheory.Obj

universe uC vC uD vD

namespace CochainComplex.Convolution

open HomComplex.Cochain

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasZeroObject C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] [F.LaxMonoidal]
  [IsIso (Functor.LaxMonoidal.ε F)]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) C]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) D]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (HomologicalComplex₂.TotalFiber (.up ℤ) (.up ℤ) (.up ℤ) n)) F]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).obj X)]
  [∀ X : D, PreservesColimit (Functor.empty.{0} D) ((curriedTensor D).flip.obj X)]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ W X Y Z : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ W X Y Z : GradedObject ℤ D, GradedObject.HasTensor₄ObjExt W X Y Z]
  [∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F X Y)]

/-- A genuine algebra morphism maps to a genuine algebra morphism under the
constructed lifted functor and the native transported monoid structures. -/
theorem map_isMonHom {A B : CochainComplex C ℤ} [MonObj A] [MonObj B]
    (φ : A ⟶ B) [IsMonHom φ] :
    letI := HomologicalComplex.mapHomologicalComplexMonoidal F
    letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
      Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
    letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj B) :=
      Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) B
    IsMonHom ((F.mapHomologicalComplex (.up ℤ)).map φ) := by
  letI := HomologicalComplex.mapHomologicalComplexMonoidal F
  letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
    Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
  letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj B) :=
    Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) B
  infer_instance

/-- A genuine coalgebra morphism maps to a genuine coalgebra morphism under
the constructed lifted functor and the native transported comonoid structures. -/
theorem map_isComonHom {K L : CochainComplex C ℤ} [ComonObj K] [ComonObj L]
    (ψ : K ⟶ L) [IsComonHom ψ] :
    letI := HomologicalComplex.mapHomologicalComplexMonoidal F
    letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
      Functor.obj.instComonObj K (F.mapHomologicalComplex (.up ℤ))
    letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj L) :=
      Functor.obj.instComonObj L (F.mapHomologicalComplex (.up ℤ))
    IsComonHom ((F.mapHomologicalComplex (.up ℤ)).map ψ) := by
  letI := HomologicalComplex.mapHomologicalComplexMonoidal F
  letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj K) :=
    Functor.obj.instComonObj K (F.mapHomologicalComplex (.up ℤ))
  letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj L) :=
    Functor.obj.instComonObj L (F.mapHomologicalComplex (.up ℤ))
  infer_instance

variable {C₀ A : CochainComplex C ℤ} [ComonObj C₀] [MonObj A]

/-- The constructed monoidal functor and the native object constructors supply
all target algebra and coalgebra data in the convolution equation. -/
theorem map_conv {m n : ℤ} (f : HomComplex.Cochain C₀ A m)
    (g : HomComplex.Cochain C₀ A n) :
    letI := HomologicalComplex.mapHomologicalComplexMonoidal F
    letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
      Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
    letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj C₀) :=
      Functor.obj.instComonObj C₀ (F.mapHomologicalComplex (.up ℤ))
    (conv f g).map F = conv (f.map F) (g.map F) := by
  letI := HomologicalComplex.mapHomologicalComplexMonoidal F
  letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
    Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
  letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj C₀) :=
    Functor.obj.instComonObj C₀ (F.mapHomologicalComplex (.up ℤ))
  let Q : CochainComplex C ℤ ⥤ CochainComplex D ℤ := F.mapHomologicalComplex (.up ℤ)
  have hTensor :
      HomComplex.Cochain.comp
        (HomComplex.Cochain.ofHom (Functor.OplaxMonoidal.δ Q C₀ C₀))
          ((HomComplex.Cochain.tensor (f.map F) (g.map F)).comp
            (HomComplex.Cochain.ofHom (Functor.LaxMonoidal.μ Q A A)) (add_zero (m + n)))
          (zero_add (m + n)) = (HomComplex.Cochain.tensor f g).map F := by
    have h' :
        (HomComplex.Cochain.ofHom (Functor.LaxMonoidal.μ Q C₀ C₀)).comp
            ((HomComplex.Cochain.tensor f g).map F) (zero_add (m + n)) =
          (HomComplex.Cochain.tensor (f.map F) (g.map F)).comp
            (HomComplex.Cochain.ofHom (Functor.LaxMonoidal.μ Q A A)) (add_zero (m + n)) := by
      have hμC : Functor.LaxMonoidal.μ Q C₀ C₀ = mapTensorComparison F C₀ C₀ :=
        HomologicalComplex.mapHomologicalComplexMonoidal_μ F C₀ C₀
      have hμA : Functor.LaxMonoidal.μ Q A A = mapTensorComparison F A A :=
        HomologicalComplex.mapHomologicalComplexMonoidal_μ F A A
      rw [hμC, hμA]
      exact HomComplex.Cochain.map_tensor_comparison F f g
    rw [← h', ← comp_assoc_of_first_is_zero_cochain, ← ofHom_comp,
      Functor.Monoidal.δ_μ, HomComplex.Cochain.id_comp]
  have hTarget : conv (f.map F) (g.map F) =
      ((HomComplex.Cochain.ofHom (Q.map (ComonObj.comul (X := C₀)))).comp
        ((HomComplex.Cochain.ofHom (Functor.OplaxMonoidal.δ Q C₀ C₀)).comp
          ((HomComplex.Cochain.tensor (f.map F) (g.map F)).comp
            (HomComplex.Cochain.ofHom (Functor.LaxMonoidal.μ Q A A)) (add_zero (m + n)))
          (zero_add (m + n))) (zero_add (m + n))).comp
        (HomComplex.Cochain.ofHom (Q.map (MonObj.mul (X := A)))) (add_zero (m + n)) := by
    simp only [conv, Functor.obj.Δ_def, Functor.obj.μ_def, ofHom_comp,
      comp_assoc_of_first_is_zero_cochain, comp_assoc_of_second_is_zero_cochain]
    rfl
  rw [hTarget, hTensor]
  simp only [conv, HomComplex.Cochain.map_comp, HomComplex.Cochain.map_ofHom]
  rfl

/-- The target canonical unit is derived from the native mapped counit and unit. -/
theorem map_convOne :
    letI := HomologicalComplex.mapHomologicalComplexMonoidal F
    letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
      Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
    letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj C₀) :=
      Functor.obj.instComonObj C₀ (F.mapHomologicalComplex (.up ℤ))
    (convOne (C := C₀) (A := A)).map F =
      convOne (C := (F.mapHomologicalComplex (.up ℤ)).obj C₀)
        (A := (F.mapHomologicalComplex (.up ℤ)).obj A) := by
  letI := HomologicalComplex.mapHomologicalComplexMonoidal F
  letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
    Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
  letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj C₀) :=
    Functor.obj.instComonObj C₀ (F.mapHomologicalComplex (.up ℤ))
  let Q := F.mapHomologicalComplex (.up ℤ)
  have hunit :
      ComonObj.counit (X := Q.obj C₀) ≫ MonObj.one (X := Q.obj A) =
        Q.map (ComonObj.counit (X := C₀) ≫ MonObj.one (X := A)) := by
    simp only [Functor.obj.ε_def, Functor.obj.η_def, Category.assoc,
      Functor.Monoidal.η_ε_assoc, ← Q.map_comp]
  simp only [convOne, HomComplex.Cochain.map_comp, HomComplex.Cochain.map_ofHom,
    ← ofHom_comp]
  rw [hunit]

/-- The native Hom differential and the actual convolution comparison transport curvature. -/
theorem map_twistingCurvature (τ : HomComplex.Cochain C₀ A 1) :
    letI := HomologicalComplex.mapHomologicalComplexMonoidal F
    letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
      Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
    letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj C₀) :=
      Functor.obj.instComonObj C₀ (F.mapHomologicalComplex (.up ℤ))
    twistingCurvature (τ.map F) = (twistingCurvature τ).map F := by
  letI := HomologicalComplex.mapHomologicalComplexMonoidal F
  letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
    Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
  letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj C₀) :=
    Functor.obj.instComonObj C₀ (F.mapHomologicalComplex (.up ℤ))
  simp only [twistingCurvature, HomComplex.Cochain.map_add, HomComplex.δ_map, map_conv]

/-- The target Maurer–Cartan equation is earned from the original source equation. -/
theorem map_twistingCurvature_eq_zero (τ : HomComplex.Cochain C₀ A 1)
    (hτ : twistingCurvature τ = 0) :
    letI := HomologicalComplex.mapHomologicalComplexMonoidal F
    letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
      Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
    letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj C₀) :=
      Functor.obj.instComonObj C₀ (F.mapHomologicalComplex (.up ℤ))
    twistingCurvature (τ.map F) = 0 := by
  letI := HomologicalComplex.mapHomologicalComplexMonoidal F
  letI : MonObj ((F.mapHomologicalComplex (.up ℤ)).obj A) :=
    Functor.monObjObj (F := F.mapHomologicalComplex (.up ℤ)) A
  letI : ComonObj ((F.mapHomologicalComplex (.up ℤ)).obj C₀) :=
    Functor.obj.instComonObj C₀ (F.mapHomologicalComplex (.up ℤ))
  rw [map_twistingCurvature, hτ, HomComplex.Cochain.map_zero]

end CochainComplex.Convolution
