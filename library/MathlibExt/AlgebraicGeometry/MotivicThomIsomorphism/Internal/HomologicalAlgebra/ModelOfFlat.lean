/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.ModelCup

/-!
# Tensor models from flat resolutions

A functor of two variables on derived categories that is computed by the total complex of
functorial flat resolutions of both variables is a tensor model.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Abelian C₁] [Abelian C₂] [Abelian D] [∀ J : Type, HasColimitsOfShape (Discrete J) D]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory D]
  {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  (DT : DerivedCategory C₁ ⥤ DerivedCategory C₂ ⥤ DerivedCategory D)
  {R₁ : CochainComplex C₁ ℤ ⥤ CochainComplex C₁ ℤ} (ε₁ : R₁ ⟶ 𝟭 _)
  (q₁ : ∀ X, QuasiIso (ε₁.app X))
  (flat₁ : ∀ (X : CochainComplex C₁ ℤ) (H : CochainComplex C₂ ℤ), H.Acyclic →
    (tot F (R₁.obj X) H).Acyclic)
  {R₂ : CochainComplex C₂ ℤ ⥤ CochainComplex C₂ ℤ} (ε₂ : R₂ ⟶ 𝟭 _)
  (q₂ : ∀ Y, QuasiIso (ε₂.app Y))
  (flat₂ : ∀ (Y : CochainComplex C₂ ℤ) (H : CochainComplex C₁ ℤ), H.Acyclic →
    (tot F H (R₂.obj Y)).Acyclic)

include flat₁ q₂ flat₂ in
omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory D] in
/- Resolving a flat first variable and any second variable is a quasi-isomorphism. -/
lemma quasiIso_both₁ {X₀ : CochainComplex C₁ ℤ} (X : CochainComplex C₁ ℤ) (ρ : X₀ ⟶ R₁.obj X)
    [QuasiIso ρ] (Y : CochainComplex C₂ ℤ) : QuasiIso (totMap F ρ (ε₂.app Y)) := by
  have e : totMap F ρ (ε₂.app Y) = totMap F ρ (𝟙 (R₂.obj Y)) ≫ totMap F (𝟙 _) (ε₂.app Y) := by
    rw [totMap_comp]
    exact (congrArg₂ (fun a b => totMap F a b) (Category.comp_id _) (Category.id_comp _)).symm
  have := q₂ Y
  have h₁ := quasiIso_totMap_left (flat₂ Y) ρ
  have h₂ := quasiIso_totMap_right F (flat₁ X) (ε₂.app Y)
  rw [e]
  exact quasiIso_comp _ _

include q₁ flat₁ flat₂ in
omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory D] in
/- Resolving any first variable and a flat second variable is a quasi-isomorphism. -/
lemma quasiIso_both₂ {Y₀ : CochainComplex C₂ ℤ} (X : CochainComplex C₁ ℤ)
    (Y : CochainComplex C₂ ℤ) (ρ : Y₀ ⟶ R₂.obj Y) [QuasiIso ρ] :
    QuasiIso (totMap F (ε₁.app X) ρ) := by
  have e : totMap F (ε₁.app X) ρ = totMap F (𝟙 (R₁.obj X)) ρ ≫ totMap F (ε₁.app X) (𝟙 _) := by
    rw [totMap_comp]
    exact (congrArg₂ (fun a b => totMap F a b) (Category.id_comp _) (Category.comp_id _)).symm
  have := q₁ X
  have h₁ := quasiIso_totMap_right F (flat₁ X) ρ
  have h₂ := quasiIso_totMap_left (flat₂ Y) (ε₁.app X)
  rw [e]
  exact quasiIso_comp _ _

/- The tensor model of a functor computed by flat resolutions. -/
def TensorModel.ofRealization
    (re : ∀ (X : CochainComplex C₁ ℤ) (Y : CochainComplex C₂ ℤ),
      (DT.obj (Q.obj X)).obj (Q.obj Y) ≅ Q.obj (tot F (R₁.obj X) (R₂.obj Y)))
    (nat : ∀ {X X' : CochainComplex C₁ ℤ} {Y Y' : CochainComplex C₂ ℤ} (f : X ⟶ X') (g : Y ⟶ Y'),
      (DT.map (Q.map f)).app (Q.obj Y) ≫ (DT.obj (Q.obj X')).map (Q.map g) ≫ (re X' Y').hom =
        (re X Y).hom ≫ Q.map (totMap F (R₁.map f) (R₂.map g))) : TensorModel F where
  functor := DT
  cmp X Y := (re X Y).hom ≫ Q.map (totMap F (ε₁.app X) (ε₂.app Y))
  natural {X X' Y Y'} f g := by
    have e : totMap F (R₁.map f) (R₂.map g) ≫ totMap F (ε₁.app X') (ε₂.app Y') =
        totMap F (ε₁.app X) (ε₂.app Y) ≫ totMap F f g := by
      rw [totMap_comp, totMap_comp]
      exact congrArg₂ (fun a b => totMap F a b) (ε₁.naturality f) (ε₂.naturality g)
    rw [Category.assoc, reassoc_of% (nat f g), Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, e]
  res₁ X := by
    refine ⟨R₁.obj X, ε₁.app X, q₁ X, fun Y => ?_⟩
    have := q₁ (R₁.obj X)
    have h := quasiIso_both₁ flat₁ ε₂ q₂ flat₂ X (ε₁.app (R₁.obj X)) Y
    have := (isIso_Q_map_iff_quasiIso _ _).2 h
    infer_instance
  res₂ Y := by
    refine ⟨R₂.obj Y, ε₂.app Y, q₂ Y, fun X => ?_⟩
    have := q₂ (R₂.obj Y)
    have h := quasiIso_both₂ ε₁ q₁ flat₁ flat₂ X Y (ε₂.app (R₂.obj Y))
    have := (isIso_Q_map_iff_quasiIso _ _).2 h
    infer_instance

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
