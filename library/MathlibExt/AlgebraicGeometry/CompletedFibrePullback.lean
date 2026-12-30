/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
import MathlibExt.AlgebraicGeometry.HermitianLinePullback
import MathlibExt.AlgebraicGeometry.PullbackFibreSkyscraper
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Completed fibres of a pulled-back module sheaf

Let `f : Y ⟶ X` be a morphism of schemes over a normed field, `L` a sheaf of modules on `X` and
`p` a valued point of `Y`. The map of residue fields at `p` extends to an isometric embedding of
their completions, and the completed fibre of `f^* L` at `p` is the completed fibre of `L` at the
image point with scalars extended along this embedding. The identification sends the value of
each local section of `L` to the value of its pullback. No rank or finiteness condition is put
on `L`.

## References

* [X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*
  (arXiv:2105.13587v9, §§2.1–2.2 and A.5)][yuanZhangAdelicV9] (not read; unverified).
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
open TensorProduct.AlgebraTensorModule (cancelBaseChange)
open WantedExt.AlgebraicGeometry.HermitianModels (pb_eq_unit)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

section Algebra

variable {A B C D M N : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
  [IsScalarTower A B D] [IsScalarTower A C D] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module B N]

variable (C D) in
-- Extending scalars from `A` to `D` through `C` or through `B`, where `N` is `M` extended to `B`.
private def squareBaseChange (e : B ⊗[A] M ≃ₗ[B] N) : D ⊗[C] (C ⊗[A] M) ≃ₗ[D] D ⊗[B] N :=
  cancelBaseChange A C D D M ≪≫ₗ (cancelBaseChange A B D D M).symm ≪≫ₗ e.baseChange B D _ _

private theorem squareBaseChange_one_tmul (e : B ⊗[A] M ≃ₗ[B] N) (m : M) :
    squareBaseChange C D e (1 ⊗ₜ (1 ⊗ₜ m)) = 1 ⊗ₜ e (1 ⊗ₜ m) := by
  simp [squareBaseChange]

end Algebra

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

variable {K : Type} [NormedField K] {X Y : Over (Spec (.of K))} (f : Y ⟶ X) (p : Point K Y)

private abbrev residueHom : Residue K X (mapPoint K Y f p) →+* Residue K Y p :=
  (f.left.residueFieldMap p.schemePoint).hom

private theorem isometry_residueHom : Isometry (residueHom f p) :=
  AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl

private abbrev completedHom : CompletedResidue K X (mapPoint K Y f p) →+* CompletedResidue K Y p :=
  UniformSpace.Completion.mapRingHom (residueHom f p) (isometry_residueHom f p).continuous

-- The two ways from the local ring at the image point to the completed residue field at `p`.

private local instance algebraStalk : Algebra (X.left.presheaf.stalk (mapPoint K Y f p).schemePoint)
    (Y.left.presheaf.stalk p.schemePoint) := (f.left.stalkMap p.schemePoint).hom.toAlgebra

private local instance algebraCompleted :
    Algebra (CompletedResidue K X (mapPoint K Y f p)) (CompletedResidue K Y p) :=
  (completedHom f p).toAlgebra

private local instance algebraComposite :
    Algebra (X.left.presheaf.stalk (mapPoint K Y f p).schemePoint) (CompletedResidue K Y p) :=
  ((completedHom f p).comp (localScalarMap K X (mapPoint K Y f p))).toAlgebra

private local instance towerCompleted :
    IsScalarTower (X.left.presheaf.stalk (mapPoint K Y f p).schemePoint)
      (CompletedResidue K X (mapPoint K Y f p)) (CompletedResidue K Y p) :=
  .of_algebraMap_eq fun _ ↦ rfl

private local instance towerStalk :
    IsScalarTower (X.left.presheaf.stalk (mapPoint K Y f p).schemePoint)
      (Y.left.presheaf.stalk p.schemePoint) (CompletedResidue K Y p) :=
  .of_algebraMap_eq fun a ↦
    (UniformSpace.Completion.mapRingHom_coe (isometry_residueHom f p).continuous _).trans <|
      congrArg (completionUnit K Y p) <|
        ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap f.left p.schemePoint) a

variable (K X) (L : X.left.Modules)

/-- Scalar-extended native fibres retain every original residue-field unit. -/
public def linePullbackFibre {Y : Over (Spec (.of K))} (f : Y ⟶ X) :
    PullbackFibre K X L f where
  embedding := completedHom f
  unit_normalized _ _ := UniformSpace.Completion.mapRingHom_coe _ _
  isometry p := (AddMonoidHomClass.isometry_iff_norm _).mp
    (UniformSpace.Completion.isometry_mapRingHom (isometry_residueHom f p))
  comparison p := squareBaseChange (CompletedResidue K X (mapPoint K Y f p))
    (CompletedResidue K Y p) (Scheme.Modules.pullbackStalkEquiv f.left L p.schemePoint)
  section_normalized U s p hp := by
    refine (squareBaseChange_one_tmul _ _).trans (congrArg (fun m ↦
      (1 : CompletedResidue K Y p) ⊗ₜ[Y.left.presheaf.stalk p.schemePoint] m) ?_)
    refine (Scheme.Modules.pullbackStalkEquiv_tmul f.left L p.schemePoint U hp s 1).trans ?_
    rw [one_smul]
    exact congrArg (fun t ↦ ((Scheme.Modules.pullback f.left).obj L).presheaf.germ
      (f.left ⁻¹ᵁ U) p.schemePoint hp t) (pb_eq_unit f.left L U s).symm

end WantedExt.AlgebraicGeometry.MetrizedLineOperations
