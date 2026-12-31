/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TensorConeExact
public import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso

/-!
# Quasi-isomorphisms in the second variable of a total complex

Flipping the bifunctor transfers the results on the first variable to the second one. For a fixed
map of the second variable, the first arguments at which it induces a quasi-isomorphism are closed
under shifts and mapping cones.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.HomComplex

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]

/- A complex that keeps acyclic complexes acyclic preserves quasi-isomorphisms, second variable. -/
theorem quasiIso_totMap_right {X : CochainComplex C₁ ℤ}
    (hX : ∀ H : CochainComplex C₂ ℤ, H.Acyclic → (tot F X H).Acyclic)
    {Y Y' : CochainComplex C₂ ℤ} (h : Y ⟶ Y') [QuasiIso h] : QuasiIso (totMap F (𝟙 X) h) := by
  have : F.flip.Additive := { }
  have (Z : C₂) : (F.flip.obj Z).Additive := { }
  have hfl (H : CochainComplex C₂ ℤ) (hH : H.Acyclic) : (tot F.flip H X).Acyclic := fun n =>
    (exactAt_iff_of_quasiIsoAt (mapBifunctorFlipIso X H F (ComplexShape.up ℤ)).hom n).2 (hX H hH n)
  have h₁ : QuasiIso (totMap F.flip h (𝟙 X)) := quasiIso_totMap_left hfl h
  have h₂ := mapBifunctorFlipIso_hom_naturality (𝟙 X) h F (ComplexShape.up ℤ)
  have h₃ : QuasiIso ((mapBifunctorFlipIso X Y F (ComplexShape.up ℤ)).hom ≫ totMap F (𝟙 X) h) := by
    rw [← h₂]
    exact quasiIso_comp _ _
  exact quasiIso_of_comp_left (mapBifunctorFlipIso X Y F (ComplexShape.up ℤ)).hom _

variable {Y Y' : CochainComplex C₂ ℤ} (ε : Y ⟶ Y')

/- The shift isomorphism is natural in the second variable. -/
private lemma shiftIso_natural₂ (X : CochainComplex C₁ ℤ) :
    totMap F (𝟙 (X⟦(1 : ℤ)⟧)) ε ≫ (shiftIso F Y' X).hom =
      (shiftIso F Y X).hom ≫ (totMap F (𝟙 X) ε)⟦(1 : ℤ)⟧' := by
  ext n p q h
  have h : p + q = n := h
  simp [ι_mapBifunctorShift₁Iso_hom_f _ _ _ _ _ _ _ _ (p + 1) (n + 1) rfl rfl,
    ι_mapBifunctorShift₁Iso_hom_f_assoc _ _ _ _ _ _ _ _ (p + 1) (n + 1) rfl rfl]

theorem good_shift (X : CochainComplex C₁ ℤ) (h : QuasiIso (totMap F (𝟙 X) ε)) :
    QuasiIso (totMap F (𝟙 (X⟦(1 : ℤ)⟧)) ε) := by
  have h₁ : QuasiIso ((totMap F (𝟙 X) ε)⟦(1 : ℤ)⟧') := inferInstance
  have h₂ : QuasiIso (totMap F (𝟙 (X⟦(1 : ℤ)⟧)) ε ≫ (shiftIso F Y' X).hom) := by
    rw [shiftIso_natural₂]
    exact quasiIso_comp _ _
  exact quasiIso_of_comp_right _ (shiftIso F Y' X).hom

theorem good_cone {A B : CochainComplex C₁ ℤ} (f : A ⟶ B) (hA : QuasiIso (totMap F (𝟙 A) ε))
    (hB : QuasiIso (totMap F (𝟙 B) ε)) : QuasiIso (totMap F (𝟙 (mappingCone f)) ε) := by
  let φ : totSeq F (coneSeq f) Y ⟶ totSeq F (coneSeq f) Y' := {
    τ₁ := totMap F (𝟙 B) ε
    τ₂ := totMap F (𝟙 (mappingCone f)) ε
    τ₃ := totMap F (𝟙 (A⟦(1 : ℤ)⟧)) ε
    comm₁₂ := by
      change totMap F (𝟙 B) ε ≫ totMap F (mappingCone.inr f) (𝟙 Y') =
        totMap F (mappingCone.inr f) (𝟙 Y) ≫ totMap F (𝟙 _) ε
      rw [totMap_comp, totMap_comp]
      simp only [Category.comp_id, Category.id_comp]
    comm₂₃ := by
      change totMap F (𝟙 _) ε ≫ totMap F (bd f) (𝟙 Y') =
        totMap F (bd f) (𝟙 Y) ≫ totMap F (𝟙 _) ε
      rw [totMap_comp, totMap_comp]
      simp only [Category.comp_id, Category.id_comp] }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂ φ
    (totSeq_shortExact F (coneSeq f) (coneSplitting f) Y)
    (totSeq_shortExact F (coneSeq f) (coneSplitting f) Y') hB (good_shift F ε A hA)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
