/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.NisLocal
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.TensorFlip
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Products.CupNaturality
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-!
# When the derived tensor product is the ordinary one

The comparison of the derived with the ordinary tensor product of `X` and `Y` is an isomorphism
exactly when tensoring `X` with the K-flat resolution of `Y` gives a quasi-isomorphism (`Good`,
`comparison_isIso`, `good_of_comparison`), for example if `X` is K-flat (`good_of_flat`). Every map
in the derived category is a roof over a K-flat complex (`flat_roof`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels NisnevichTransferModels EffectiveMotivicComplexModels
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open HomologicalComplex CochainComplex DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)

local notation "Ch" => CochainComplex (NisModules (k := k)) ℤ

variable {N}

private lemma flat_right {Y : Ch} (hY : IsKFlat N Y) (H : Ch) (hH : H.Acyclic) :
    (tot N.functor H Y).Acyclic := fun n =>
  (exactAt_iff_isZero_homology _ n).2
    ((hY H (fun m => (exactAt_iff_isZero_homology _ m).1 (hH m)) n).2)

lemma flat_left {X : Ch} (hX : IsKFlat N X) (H : Ch) (hH : H.Acyclic) :
    (tot N.functor X H).Acyclic := fun n =>
  (exactAt_iff_isZero_homology _ n).2
    ((hX H (fun m => (exactAt_iff_isZero_homology _ m).1 (hH m)) n).1)

/- The first arguments at which the comparison with the derived tensor product is invertible. -/
abbrev Good (X Y : Ch) : Prop :=
  QuasiIso (totMap N.functor (𝟙 X) (F₀.augmentation.app Y))

private lemma augmentation_split (X Y : Ch) :
    mapBifunctorMap (F₀.augmentation.app X) (F₀.augmentation.app Y) N.functor
        (ComplexShape.up ℤ) =
      totMap N.functor (F₀.augmentation.app X) (𝟙 (F₀.functor.obj Y)) ≫
        totMap N.functor (𝟙 X) (F₀.augmentation.app Y) := by
  rw [totMap_comp]
  exact (congrArg₂ (fun a b => totMap N.functor a b) (Category.comp_id _) (Category.id_comp _)).symm

private lemma first_quasi (X Y : Ch) :
    QuasiIso (totMap N.functor (F₀.augmentation.app X) (𝟙 (F₀.functor.obj Y))) := by
  have := F₀.quasi X
  exact quasiIso_totMap_left (flat_right (F₀.flat Y)) (F₀.augmentation.app X)

theorem comparison_isIso {X Y : Ch} (h : Good F₀ X Y) : IsIso (tensorComparison N F₀ D X Y) := by
  have := first_quasi F₀ X Y
  have h₁ : QuasiIso (mapBifunctorMap (F₀.augmentation.app X) (F₀.augmentation.app Y) N.functor
      (ComplexShape.up ℤ)) := by
    rw [augmentation_split]
    exact quasiIso_comp _ _
  have h₂ := (isIso_Q_map_iff_quasiIso _ _).2 h₁
  exact IsIso.comp_isIso

theorem good_of_comparison {X Y : Ch} (h : IsIso (tensorComparison N F₀ D X Y)) :
    Good F₀ X Y := by
  have := first_quasi F₀ X Y
  have h₀ : IsIso ((D.realization X Y).hom ≫ Q.map (mapBifunctorMap (F₀.augmentation.app X)
      (F₀.augmentation.app Y) N.functor (ComplexShape.up ℤ))) := h
  have h₁ : IsIso (Q.map (mapBifunctorMap (F₀.augmentation.app X) (F₀.augmentation.app Y)
      N.functor (ComplexShape.up ℤ))) :=
    IsIso.of_isIso_comp_left (D.realization X Y).hom _
  have h₂ := (isIso_Q_map_iff_quasiIso _ _).1 h₁
  rw [augmentation_split] at h₂
  exact quasiIso_of_comp_left (totMap N.functor (F₀.augmentation.app X) (𝟙 (F₀.functor.obj Y))) _

lemma good_of_flat {X Y : Ch} (hX : IsKFlat N X) : Good F₀ X Y := by
  have := F₀.quasi Y
  exact quasiIso_totMap_right N.functor (flat_left hX) (F₀.augmentation.app Y)

include F₀ in
/- Every map in the derived category is a roof over a K-flat complex. -/
lemma flat_roof {X P : Ch} (w : Q.obj X ⟶ Q.obj P) :
    ∃ (X' : Ch) (i : X' ⟶ X) (_ : IsIso (Q.map i)) (g : X' ⟶ P), IsKFlat N X' ∧
      Q.map i ≫ w = Q.map g := by
  obtain ⟨X₁, s, hs, g, rfl⟩ := right_fac w
  have := F₀.quasi X₁
  have : IsIso (Q.map (F₀.augmentation.app X₁)) := (isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  refine ⟨F₀.functor.obj X₁, F₀.augmentation.app X₁ ≫ s, ?_, F₀.augmentation.app X₁ ≫ g,
    F₀.flat X₁, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]

/- The shift of a map in the derived category, between the images of shifted complexes. -/
def sh {X P : Ch} (w : Q.obj X ⟶ Q.obj P) : Q.obj (X⟦(1 : ℤ)⟧) ⟶ Q.obj (P⟦(1 : ℤ)⟧) :=
  (Q.commShiftIso (1 : ℤ)).hom.app X ≫ w⟦(1 : ℤ)⟧' ≫ (Q.commShiftIso (1 : ℤ)).inv.app P

lemma sh_comp {X P R : Ch} (w : Q.obj X ⟶ Q.obj P) (w' : Q.obj P ⟶ Q.obj R) :
    sh (w ≫ w') = sh w ≫ sh w' := by
  simp [sh]

lemma sh_Q {X P : Ch} (g : X ⟶ P) : sh (Q.map g) = Q.map (g⟦(1 : ℤ)⟧') := by
  unfold sh
  rw [← Category.assoc, ← Q.commShiftIso_hom_naturality, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
