/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NormalizedBarScalarSquareComparisonMaps

/-!
# The degree-one class under bar comparison

The raw cycle maps to zero. Naturality of the cycles inclusion and the quotient to
homology give the corresponding class calculation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct ChangeOfRings Simplicial

namespace NormalizedBarScalarSquareTests

open scoped NormalizedBarScalarSquareTests

private theorem classPoint_bar_zero :
    classPoint ≫ HomologicalComplex.homologyMap barA 1 = 0 := by
  have hp : rawCyclePoint ≫ barA.f 1 = 0 := by
    let f : A.X 1 ⟶ targetA.X 1 := barA.f 1
    let x : A.X 1 := rawX₁
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    have hs : rawCyclePoint.hom c = c • x := rfl
    have hz : f.hom x = 0 := barA_X_zero
    change (rawCyclePoint ≫ f).hom c =
      (0 : ModuleCat.of k k ⟶ targetA.X 1).hom c
    calc
      _ = f.hom (rawCyclePoint.hom c) := ModuleCat.comp_apply rawCyclePoint f c
      _ = f.hom (c • x) := congrArg f.hom hs
      _ = c • f.hom x := f.hom.map_smul c x
      _ = 0 := (congrArg (fun y : targetA.X 1 => c • y) hz).trans (smul_zero c)
      _ = _ := by simp only [ModuleCat.hom_zero, LinearMap.zero_apply]
  let z : ModuleCat.of k k ⟶ A.cycles 1 :=
    A.liftCycles rawCyclePoint 0 (ChainComplex.next_nat_succ 0) rawCyclePoint_d
  have hi : z ≫ A.iCycles 1 = rawCyclePoint :=
    HomologicalComplex.liftCycles_i (K := A) rawCyclePoint 0
      (ChainComplex.next_nat_succ 0) rawCyclePoint_d
  have hι : HomologicalComplex.cyclesMap barA 1 ≫ targetA.iCycles 1 =
      A.iCycles 1 ≫ barA.f 1 := HomologicalComplex.cyclesMap_i barA 1
  have hc : z ≫ HomologicalComplex.cyclesMap barA 1 = 0 := by
    apply (cancel_mono (targetA.iCycles 1)).1
    rw [Category.assoc, hι, ← Category.assoc, hi, hp, zero_comp]
  change (z ≫ A.homologyπ 1) ≫ HomologicalComplex.homologyMap barA 1 = 0
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, hc, zero_comp]

public theorem bar_classX_zero : (HomologicalComplex.homologyMap barA 1).hom classX = 0 := by
  exact ConcreteCategory.congr_hom classPoint_bar_zero (1 : k)

end NormalizedBarScalarSquareTests

end
