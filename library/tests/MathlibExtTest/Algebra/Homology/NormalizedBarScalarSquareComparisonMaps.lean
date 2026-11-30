/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NormalizedBarScalarSquareNormalization

/-!
# The raw and doubled bar comparison maps

The bar map on the actual augmented resolutions gives the scalar unit readouts and
intertwines the doubled maps before and after lifting the coefficient universe.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct ChangeOfRings Simplicial

namespace NormalizedBarScalarSquareTests

open scoped NormalizedBarScalarSquareTests

public abbrev targetP := Comonad.resolutionAugmented H (F.obj M)
public abbrev targetA : ChainComplex D ℕ := (alternatingFaceMapComplex D).obj targetP.left

private def barComparison : Comonad.BarFunctorSquare.source F G M ⟶ targetP :=
  Comonad.BarFunctorSquare.hom scalarSquare M

public def barA : A ⟶ targetA := (alternatingFaceMapComplex D).map barComparison.left

private theorem barA_zero : barA.f 0 = scalarSquare.app M :=
  Comonad.BarFunctorSquare.hom_left_zero scalarSquare M

private theorem barA_one : barA.f 1 = scalarSquare.app V₀ ≫ H.map (scalarSquare.app M) :=
  Comonad.BarFunctorSquare.hom_left_one scalarSquare M

public theorem barA_X_zero : (barA.f 1).hom rawX₁ = 0 := by
  rw [barA_one]
  change (H.map (scalarSquare.app M)).hom ((scalarSquare.app V₀).hom rawX₁) = 0
  rw [scalarSquare_X_zero, map_zero]

public theorem barA_unit_value : targetUnitDecoder.hom ((barA.f 0).hom rawUnit₀) = 1 := by
  rw [barA_zero]
  exact scalarSquare_unit_value

public def targetTwiceA : targetA ⟶ targetA :=
  (alternatingFaceMapComplex D).map (Comonad.resolutionHom H (F.map twiceM)).left

private theorem bar_twice : twiceA ≫ barA = barA ≫ targetTwiceA := by
  let T : SimplicialObject D ⥤ ChainComplex D ℕ := alternatingFaceMapComplex D
  let f : sourceSimplicial ⟶ sourceSimplicial := twiceBar
  let g : sourceSimplicial ⟶ targetP.left := barComparison.left
  let t : targetP.left ⟶ targetP.left := (Comonad.resolutionHom H (F.map twiceM)).left
  have h := congrArg (fun q : Comonad.BarFunctorSquare.source F G M ⟶ targetP => q.left)
    (Comonad.BarFunctorSquare.hom_naturality scalarSquare twiceM)
  change g ≫ t = f ≫ g at h
  change T.map f ≫ T.map g = T.map g ≫ T.map t
  exact (T.map_comp f g).symm.trans ((congrArg T.map h.symm).trans (T.map_comp g t))

public theorem bar_left_twice_value :
    targetUnitDecoder.hom ((barA.f 0).hom ((twiceA.f 0).hom rawUnit₀)) = 2 := by
  let x : A.X 0 := rawUnit₀
  let f : A.X 0 ⟶ targetA.X 0 := barA.f 0
  let d : targetA.X 0 ⟶ ModuleCat.of k k := targetUnitDecoder
  have h : d.hom (f.hom x) = (1 : k) := barA_unit_value
  rw [twiceA_f]
  change d.hom (f.hom (x + x)) = 2
  calc
    _ = d.hom (f.hom x + f.hom x) := congrArg d.hom (f.hom.map_add x x)
    _ = d.hom (f.hom x) + d.hom (f.hom x) := d.hom.map_add _ _
    _ = (1 : k) + 1 := congrArg₂ (fun y z : k => y + z) h h
    _ = _ := by decide

public theorem bar_right_twice_value :
    targetUnitDecoder.hom ((targetTwiceA.f 0).hom ((barA.f 0).hom rawUnit₀)) = 2 := by
  have h := congrArg (fun f => f.f 0) bar_twice
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
  have hp := ConcreteCategory.congr_hom h rawUnit₀
  change (barA.f 0).hom ((twiceA.f 0).hom rawUnit₀) =
    (targetTwiceA.f 0).hom ((barA.f 0).hom rawUnit₀) at hp
  rw [← hp]
  exact bar_left_twice_value

public theorem lifted_bar_twice_value :
    ((liftField.map targetUnitDecoder).hom
      ((liftField.map (barA.f 0)).hom
        ((liftField.map (twiceA.f 0)).hom (ULift.up rawUnit₀)))).down = 2 := by
  change targetUnitDecoder.hom ((barA.f 0).hom ((twiceA.f 0).hom rawUnit₀)) = 2
  exact bar_left_twice_value

end NormalizedBarScalarSquareTests

end
