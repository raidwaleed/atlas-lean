/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesZero
public import MathlibExt.Algebra.Homology.MixedComplex.JointCyclesCoefficients
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Degree-zero joint-cycle comparison and preservation of the B kernel

The coefficient comparison of joint cycles agrees, through the degree-zero
charts, with the comparison for the kernel of B. Preserving that particular
kernel is sufficient for the joint-cycle comparison to be an isomorphism.
No exactness or preservation of arbitrary products is imposed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace MixedComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- The degree-zero joint-cycle chart identifies the coefficient and kernel comparisons. -/
lemma zeroJointKernelIso_coefficient_square (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) :
    F.map (zeroJointKernelIso M).hom ≫ jointCyclesCoefficientComparison F M 0 =
      kernelComparison (M.B 0) F ≫
        (zeroJointKernelIso (F.mapMixedComplex.obj M)).hom := by
  let N := F.mapMixedComplex.obj M
  let sourceChart := zeroJointKernelIso M
  let targetChart := zeroJointKernelIso N
  let sourceInclusion := kernel.ι (jointCyclesArrow M 0)
  let targetInclusion := kernel.ι (jointCyclesArrow N 0)
  let comparison := jointCyclesCoefficientComparison F M 0
  let mappedB : F.obj (M.underlying.X 0) ⟶ F.obj (M.underlying.X 1) := F.map (M.B 0)
  let mappedInclusion : kernel mappedB ⟶ F.obj (M.underlying.X 0) := kernel.ι mappedB
  let comparisonB := kernelComparison (M.B 0) F
  apply (cancel_mono targetInclusion).1
  have hComparison : comparison ≫ targetInclusion = F.map sourceInclusion :=
    jointCyclesCoefficientComparison_ι F M 0
  have hMap : F.map sourceChart.hom ≫ F.map sourceInclusion = F.map (kernel.ι (M.B 0)) :=
    Eq.trans (F.map_comp sourceChart.hom sourceInclusion).symm
      (congrArg (fun i : kernel (M.B 0) ⟶ M.underlying.X 0 => F.map i)
        (zeroJointKernelIso_hom_ι M))
  have hLeft :
      (F.map sourceChart.hom ≫ comparison) ≫ targetInclusion = F.map (kernel.ι (M.B 0)) :=
    Eq.trans (Category.assoc (F.map sourceChart.hom) comparison targetInclusion)
      (Eq.trans (congrArg (fun i => F.map sourceChart.hom ≫ i) hComparison) hMap)
  have hChart : targetChart.hom ≫ targetInclusion = mappedInclusion :=
    zeroJointKernelIso_hom_ι N
  have hRight :
      (comparisonB ≫ targetChart.hom) ≫ targetInclusion = F.map (kernel.ι (M.B 0)) :=
    Eq.trans (Category.assoc comparisonB targetChart.hom targetInclusion)
      (Eq.trans (congrArg (fun i : kernel mappedB ⟶ F.obj (M.underlying.X 0) => comparisonB ≫ i)
        hChart) (kernelComparison_comp_ι (M.B 0) F))
  exact Eq.trans hLeft hRight.symm

/-- Preservation of the degree-zero B kernel makes joint-cycle comparison invertible. -/
lemma isIso_jointCyclesCoefficientComparison_zero (F : C ⥤ D) [F.Additive]
    (M : MixedComplex C) [PreservesLimit (parallelPair (M.B 0) 0) F] :
    IsIso (jointCyclesCoefficientComparison F M 0) := by
  let N := F.mapMixedComplex.obj M
  let a : F.obj (kernel (M.B 0)) ≅ F.obj (jointCycles M 0) :=
    asIso (F.map (zeroJointKernelIso M).hom)
  let b : F.obj (kernel (M.B 0)) ≅ kernel (F.map (M.B 0)) :=
    asIso (kernelComparison (M.B 0) F)
  let chart : kernel (F.map (M.B 0)) ⟶ jointCycles N 0 := (zeroJointKernelIso N).hom
  let e : F.obj (jointCycles M 0) ≅ jointCycles N 0 :=
    a.symm ≪≫ b ≪≫ zeroJointKernelIso N
  have he : e.hom = jointCyclesCoefficientComparison F M 0 := by
    apply (cancel_epi a.hom).1
    change a.hom ≫ (a.inv ≫ (b.hom ≫ chart)) =
      a.hom ≫ jointCyclesCoefficientComparison F M 0
    have hSquare :
        a.hom ≫ jointCyclesCoefficientComparison F M 0 = b.hom ≫ chart :=
      zeroJointKernelIso_coefficient_square F M
    have hCancel :
        (a.hom ≫ a.inv) ≫ (b.hom ≫ chart) =
          (𝟙 (F.obj (kernel (M.B 0)))) ≫ (b.hom ≫ chart) :=
      congrArg (fun k : F.obj (kernel (M.B 0)) ⟶ F.obj (kernel (M.B 0)) =>
        k ≫ (b.hom ≫ chart)) a.hom_inv_id
    exact Eq.trans (Category.assoc a.hom a.inv (b.hom ≫ chart)).symm
      (Eq.trans hCancel (Eq.trans (Category.id_comp (b.hom ≫ chart)) hSquare.symm))
  exact Eq.mp (congrArg (fun k : F.obj (jointCycles M 0) ⟶ jointCycles N 0 => IsIso k) he)
    (inferInstance : IsIso e.hom)

end MixedComplex
