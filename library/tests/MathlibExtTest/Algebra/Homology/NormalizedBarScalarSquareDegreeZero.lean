/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NormalizedBarScalarSquareNormalization

/-!
# The degree-zero unit in the normalized bar fixture

The unit cycle, its homology decoder and the comparison with the Moore normalization.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct ChangeOfRings Simplicial

namespace NormalizedBarScalarSquareTests

open scoped NormalizedBarScalarSquareTests

private theorem bar_boundary_unitDecoder : A.d 1 0 ≫ rawUnitDecoder = 0 := by
  have hε : a.counit.app V₀ ≫ a.counit.app M =
      G.map (a.counit.app M) ≫ a.counit.app M :=
    (a.counit_naturality (a.counit.app M)).symm
  have h : F.map (a.counit.app V₀) ≫ F.map (a.counit.app M) =
      F.map (G.map (a.counit.app M)) ≫ F.map (a.counit.app M) := by
    let f : V₁ ⟶ V₀ := a.counit.app V₀
    let g : V₁ ⟶ V₀ := G.map (a.counit.app M)
    let ε : V₀ ⟶ M := a.counit.app M
    have hf : f ≫ ε = g ≫ ε := hε
    change F.map f ≫ F.map ε = F.map g ≫ F.map ε
    exact (F.map_comp f ε).symm.trans ((congrArg F.map hf).trans (F.map_comp g ε))
  let f : A.X 1 ⟶ A.X 0 := F.map (a.counit.app V₀)
  let g : A.X 1 ⟶ A.X 0 := F.map (G.map (a.counit.app M))
  let ε : A.X 0 ⟶ F.obj M := F.map (a.counit.app M)
  have hd : A.d 1 0 = f - g := bar_d₁
  have he : f ≫ ε = g ≫ ε := h
  have hz : (f - g) ≫ ε = 0 := by rw [Preadditive.sub_comp, he, sub_self]
  change A.d 1 0 ≫ (ε ≫ targetDecoder) = 0
  calc
    _ = (f - g) ≫ (ε ≫ targetDecoder) :=
      congrArg (fun v : A.X 1 ⟶ A.X 0 => v ≫ (ε ≫ targetDecoder)) hd
    _ = ((f - g) ≫ ε) ≫ targetDecoder := (Category.assoc _ _ _).symm
    _ = 0 := (congrArg (fun v : A.X 1 ⟶ F.obj M => v ≫ targetDecoder) hz).trans (by simp)

private def rawUnitPoint : ModuleCat.of k k ⟶ A.X 0 := by
  letI : Module k (A.X 0) := (A.X 0).isModule
  let x : A.X 0 := rawUnit₀
  let f : k →ₗ[k] A.X 0 :=
    { toFun c := c • x
      map_add' c d := add_smul c d x
      map_smul' c d := mul_smul c d x }
  exact ConcreteCategory.ofHom (C := D) (X := ModuleCat.of k k) (Y := A.X 0) f

private theorem rawUnitPoint_d : rawUnitPoint ≫ A.d 0 0 = 0 := by
  rw [A.shape 0 0 (by decide), comp_zero]

private def unitClassPoint : ModuleCat.of k k ⟶ A.homology 0 :=
  A.liftCycles rawUnitPoint 0 ChainComplex.next_nat_zero rawUnitPoint_d ≫ A.homologyπ 0

public def classUnit : A.homology 0 := unitClassPoint.hom (1 : k)

private theorem unitCycles_decoder :
    (A.sc 0).toCycles ≫ (A.sc 0).iCycles ≫ rawUnitDecoder = 0 := by
  let S := A.sc 0
  let d : S.X₂ ⟶ ModuleCat.of k k := rawUnitDecoder
  change S.toCycles ≫ (S.iCycles ≫ d) = 0
  have hi : S.toCycles ≫ S.iCycles = S.f := ShortComplex.toCycles_i (S := S)
  have h : S.f ≫ d = 0 := by
    have hp : (ComplexShape.down ℕ).prev 0 = (1 : ℕ) :=
      ComplexShape.prev_eq' (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 1 0 from by decide)
    change A.d ((ComplexShape.down ℕ).prev 0) 0 ≫ rawUnitDecoder = 0
    rw [hp]
    exact bar_boundary_unitDecoder
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f : S.X₁ ⟶ S.X₂ => f ≫ d) hi).trans h)

public def unitHomologyDecoder : A.homology 0 ⟶ ModuleCat.of k k :=
  (A.sc 0).descHomology ((A.sc 0).iCycles ≫ rawUnitDecoder) unitCycles_decoder

private theorem unitClassPoint_decoder :
    unitClassPoint ≫ unitHomologyDecoder = rawUnitPoint ≫ rawUnitDecoder := by
  let S := A.sc 0
  let d : S.X₂ ⟶ ModuleCat.of k k := rawUnitDecoder
  let w : S.cycles ⟶ ModuleCat.of k k := S.iCycles ≫ d
  let x : ModuleCat.of k k ⟶ S.cycles := A.liftCycles rawUnitPoint 0 ChainComplex.next_nat_zero rawUnitPoint_d
  have hw : S.toCycles ≫ w = 0 := unitCycles_decoder
  have hπ : S.homologyπ ≫ S.descHomology w hw = w :=
    ShortComplex.π_descHomology (S := S) w hw
  have hi : x ≫ S.iCycles = rawUnitPoint :=
    HomologicalComplex.liftCycles_i (K := A) rawUnitPoint 0 ChainComplex.next_nat_zero rawUnitPoint_d
  change (x ≫ S.homologyπ) ≫ S.descHomology w hw = rawUnitPoint ≫ d
  calc
    _ = x ≫ (S.homologyπ ≫ S.descHomology w hw) := Category.assoc _ _ _
    _ = x ≫ w := congrArg (fun f : S.cycles ⟶ ModuleCat.of k k => x ≫ f) hπ
    _ = (x ≫ S.iCycles) ≫ d := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f : ModuleCat.of k k ⟶ S.X₂ => f ≫ d) hi

public theorem classUnit_value : unitHomologyDecoder.hom classUnit = 1 := by
  have h := ConcreteCategory.congr_hom unitClassPoint_decoder (1 : k)
  change unitHomologyDecoder.hom classUnit = rawUnitDecoder.hom ((1 : k) • rawUnit₀) at h
  exact h.trans (by rw [one_smul, rawUnit_value])

public theorem classUnit_nonzero : classUnit ≠ 0 := by
  intro h
  have hd := classUnit_value
  rw [h, map_zero] at hd
  exact zero_ne_one hd

public def normalizedUnitClass : N.homology 0 :=
  (HomologicalComplex.homologyMap normalization 0).hom classUnit

public def normalizedUnitDecoder : N.homology 0 ⟶ ModuleCat.of k k :=
  HomologicalComplex.homologyMap inclusion 0 ≫ unitHomologyDecoder

public theorem normalizedUnitClass_value :
    normalizedUnitDecoder.hom normalizedUnitClass = 1 := by
  have h : HomologicalComplex.homologyMap normalization 0 ≫ normalizedUnitDecoder =
      unitHomologyDecoder := by
    change HomologicalComplex.homologyMap normalization 0 ≫
        (HomologicalComplex.homologyMap inclusion 0 ≫ unitHomologyDecoder) = unitHomologyDecoder
    rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp]
    let p : A ⟶ A := DoldKan.PInfty
    have he : normalization ≫ inclusion = p :=
      DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap sourceSimplicial
    have hp : HomologicalComplex.homologyMap p 0 = 𝟙 (A.homology 0) :=
      ((DoldKan.homotopyPInftyToId sourceSimplicial).homologyMap_eq 0).trans
        (HomologicalComplex.homologyMap_id A 0)
    have hmap : HomologicalComplex.homologyMap (normalization ≫ inclusion) 0 =
        𝟙 (A.homology 0) :=
      (congrArg (fun f : A ⟶ A => HomologicalComplex.homologyMap f 0) he).trans hp
    exact (congrArg (fun f : A.homology 0 ⟶ A.homology 0 => f ≫ unitHomologyDecoder) hmap).trans
      (Category.id_comp unitHomologyDecoder)
  exact (ConcreteCategory.congr_hom h classUnit).trans classUnit_value

end NormalizedBarScalarSquareTests

end
