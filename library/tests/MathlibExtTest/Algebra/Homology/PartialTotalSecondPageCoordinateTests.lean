/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.PartialTotalSecondPage.Restriction
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic

/-!
# Integer classes in first- and second-page coordinates

Every term of this bicomplex is the integers and both differentials are zero. A class of
value three is placed in first-page bidegrees `(0,1)` and `(1,1)`. Removing the horizontal
sign preserves three in column zero and changes it to minus three in column one. The
iterated-homology coordinate also supplies a nonzero class in second-page bidegree `(1,1)`.
All coordinates come from the actual zero-differential homology data and page comparisons.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open CategoryTheory.Abelian.SpectralObject

namespace MathlibExtTest.PartialTotalSecondPageCoordinate

private abbrev E := ModuleCat.{0} ℤ
private abbrev N : E := ModuleCat.of ℤ ℤ
private abbrev row : ChainComplex E ℕ :=
  ChainComplex.of (fun _ => N) (fun _ => 0) (by intro n; simp)
private abbrev B : HomologicalComplex₂ E (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of (fun _ => row) (fun _ => 0) (by intro n; simp)
private abbrev H := row.homology 1

private def coordinate : H ≅ N :=
  row.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    (ShortComplex.HomologyData.ofZeros (row.sc' 2 1 0)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)
      (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl)).left.homologyIso

private def coefficient : H := coordinate.inv.hom 3

private theorem coefficient_value : coordinate.hom.hom coefficient = 3 :=
  ModuleCat.hom_inv_apply coordinate 3

private abbrev S (p : ℕ) : E :=
  ((B.partialTotalSpectralObject.spectralSequence coreE₁IncreasingHomologicalNat).page 1).X
    (p, 1)

private def signedCoordinate (p : ℕ) : S p ≅ H :=
  (HomologicalComplex.eval E (ComplexShape.down ℕ) p).mapIso
    (B.partialTotalFirstPageSignedVerticalHomologyIso 1)

private def ordinaryCoordinate (p : ℕ) : S p ≅ H :=
  (HomologicalComplex.eval E (ComplexShape.down ℕ) p).mapIso
    (B.partialTotalFirstPageVerticalHomologyRowIso 1)

private def firstPageClass (p : ℕ) : S p := (signedCoordinate p).inv.hom coefficient

private theorem coordinate_inv_value {X Y : E} (e : X ≅ Y) (v : Y) :
    ModuleCat.Hom.hom e.hom (ModuleCat.Hom.hom e.inv v) = v :=
  ModuleCat.hom_inv_apply (M := X) (N := Y) e v

private theorem signed_value (p : ℕ) :
    ModuleCat.Hom.hom (signedCoordinate p).hom
      (ModuleCat.Hom.hom (signedCoordinate p).inv coefficient) = coefficient :=
  coordinate_inv_value (X := S p) (Y := H) (signedCoordinate p) coefficient

private theorem ordinary_coordinate (p : ℕ) :
    (ordinaryCoordinate p).hom =
      (signedCoordinate p).hom ≫ (((ComplexShape.down ℕ).ε 1 ^ p : ℤˣ) • 𝟙 H) := by
  let f : S p ⟶ H := (B.partialTotalFirstPageSignedVerticalHomologyIso 1).hom.f p
  let g : H ⟶ H := (B.signedVerticalHomologyIso 1).hom.f p
  let s : ℤˣ := (ComplexShape.down ℕ).ε 1 ^ p
  have hcomp : (ordinaryCoordinate p).hom = f ≫ g :=
    HomologicalComplex.comp_f (B.partialTotalFirstPageSignedVerticalHomologyIso 1).hom
      (B.signedVerticalHomologyIso 1).hom p
  have hg : g = s • 𝟙 H := B.signedVerticalHomologyIso_hom_f p 1
  change (ordinaryCoordinate p).hom = f ≫ (s • 𝟙 H)
  exact hcomp.trans (congrArg (fun k : H ⟶ H => f ≫ k) hg)

private theorem column_one_value :
    coordinate.hom.hom ((ordinaryCoordinate 1).hom.hom (firstPageClass 1)) = -3 := by
  let f : S 1 ⟶ H := (signedCoordinate 1).hom
  let s : ℤˣ := (ComplexShape.down ℕ).ε 1 ^ 1
  let g : H ⟶ H := s • 𝟙 H
  let x : S 1 := firstPageClass 1
  have h : (ordinaryCoordinate 1).hom.hom x = (f ≫ g).hom x :=
    congrArg (fun a : S 1 ⟶ H => a.hom x) (ordinary_coordinate 1)
  have hs : s = (-1 : ℤˣ) := by
    simp only [s, pow_one, ComplexShape.ε_down_ℕ]
  have hg : g = (-1 : ℤ) • 𝟙 H :=
    (congrArg (fun u : ℤˣ => u • (𝟙 H : H ⟶ H)) hs).trans (Units.smul_def (-1 : ℤˣ) (𝟙 H))
  have hneg (v : H) : g.hom v = -v := by
    rw [hg, ModuleCat.hom_zsmul, neg_one_zsmul, LinearMap.neg_apply, ModuleCat.hom_id,
      LinearMap.id_apply]
  have hc : (ordinaryCoordinate 1).hom.hom x = -coefficient :=
    h.trans ((ModuleCat.comp_apply f g x).trans
      ((hneg (f.hom x)).trans (congrArg (fun v : H => -v) (signed_value 1))))
  change coordinate.hom.hom ((ordinaryCoordinate 1).hom.hom x) = -3
  rw [hc, map_neg, coefficient_value]

example : coordinate.hom.hom ((ordinaryCoordinate 1).hom.hom (firstPageClass 1)) = -3 :=
  column_one_value

example : coordinate.hom.hom ((ordinaryCoordinate 0).hom.hom (firstPageClass 0)) = 3 := by
  have he : (ordinaryCoordinate 0).hom = (signedCoordinate 0).hom := by
    simpa only [pow_zero, one_smul, Category.comp_id] using ordinary_coordinate 0
  have h := congrArg (fun f : S 0 ⟶ H => f.hom (firstPageClass 0)) he
  exact (congrArg coordinate.hom.hom (h.trans (signed_value 0))).trans coefficient_value

example : firstPageClass 1 ≠ 0 := by
  intro hzero
  let f : S 1 →ₗ[ℤ] ℤ := coordinate.hom.hom.comp (ordinaryCoordinate 1).hom.hom
  have hv : f (firstPageClass 1) = -3 := column_one_value
  have hz : f (firstPageClass 1) = 0 := (congrArg f hzero).trans f.map_zero
  have h : (-3 : ℤ) = 0 := hv.symm.trans hz
  norm_num at h

private abbrev V := B.verticalHomologyComplex 1

private theorem vertical_d_zero (i j : ℕ) : V.d i j = 0 := by
  change HomologicalComplex.homologyMap (B.d i j) 1 = 0
  have h : B.d i j = 0 := by simp [B, ChainComplex.of.d]
  rw [h, HomologicalComplex.homologyMap_zero]

private def iteratedCoordinate : V.homology 1 ≅ H :=
  V.homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    (ShortComplex.HomologyData.ofZeros (V.sc' 2 1 0)
      (vertical_d_zero 2 1) (vertical_d_zero 1 0)).left.homologyIso

private abbrev S₂ : E :=
  ((B.partialTotalSpectralObject.spectralSequence coreE₁IncreasingHomologicalNat).page 2).X
    (1, 1)

private def secondCoordinate : S₂ ≅ H :=
  B.partialTotalSecondPageVerticalHomologyIso 1 1 ≪≫ iteratedCoordinate

private def secondPageClass : S₂ := secondCoordinate.inv.hom coefficient

private theorem second_value : coordinate.hom.hom (secondCoordinate.hom.hom secondPageClass) =
    3 :=
  (congrArg coordinate.hom.hom (ModuleCat.hom_inv_apply secondCoordinate coefficient)).trans
    coefficient_value

example : coordinate.hom.hom (secondCoordinate.hom.hom secondPageClass) = 3 := second_value

example : secondPageClass ≠ 0 := by
  intro hzero
  let f : S₂ →ₗ[ℤ] ℤ := coordinate.hom.hom.comp secondCoordinate.hom.hom
  have hv : f secondPageClass = 3 := second_value
  have hz : f secondPageClass = 0 := (congrArg f hzero).trans f.map_zero
  have h : (3 : ℤ) = 0 := hv.symm.trans hz
  norm_num at h

end MathlibExtTest.PartialTotalSecondPageCoordinate
