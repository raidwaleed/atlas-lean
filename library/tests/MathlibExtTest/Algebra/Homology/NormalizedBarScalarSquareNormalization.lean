/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.NormalizedBarScalarSquareHomology

/-!
# Normalization and lifted coefficients in the bar-square fixture

The scalar square and the maps on normalized and universe-lifted homology use the same
degree-one cycle and decoder.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct ChangeOfRings Simplicial

namespace NormalizedBarScalarSquareTests

open scoped NormalizedBarScalarSquareTests

public abbrev liftField := ModuleCat.uliftFunctor.{1, 0} k

@[expose] public def liftedClassX : liftField.obj (A.homology 1) := ULift.up classX

public theorem lifted_twice_value :
    ((liftField.map homologyDecoder).hom
      ((liftField.map (HomologicalComplex.homologyMap twiceA 1)).hom liftedClassX)).down = 2 := by
  change homologyDecoder.hom ((HomologicalComplex.homologyMap twiceA 1).hom classX) = 2
  exact twice_classX_value

@[expose] public def coefficientTargetValue :
    M ⟶ (ModuleCat.restrictScalars evaluation).obj (ModuleCat.of k k) :=
  ModuleCat.ofHom LinearMap.id

@[expose] public def targetDecoder : F.obj M ⟶ ModuleCat.of k k :=
  (cEval.homEquiv M (ModuleCat.of k k)).symm coefficientTargetValue

private theorem targetDecoder_unit (x : M) :
    targetDecoder.hom ((cEval.unit.app M).hom x) = (show k from x) := by
  have h := adjoint_evaluation_readout coefficientTargetValue x
  change targetDecoder.hom ((cEval.unit.app M).hom x) = (show k from x) at h
  exact h

@[expose] public def rawUnitDecoder : F.obj V₀ ⟶ ModuleCat.of k k :=
  F.map (a.counit.app M) ≫ targetDecoder

public theorem rawUnit_value : rawUnitDecoder.hom rawUnit₀ = 1 := by
  have hn := ConcreteCategory.congr_hom (cEval.unit_naturality (a.counit.app M)) sourceUnit₀
  change (cEval.unit.app M).hom ((a.counit.app M).hom sourceUnit₀) =
    (F.map (a.counit.app M)).hom rawUnit₀ at hn
  change targetDecoder.hom ((F.map (a.counit.app M)).hom rawUnit₀) = 1
  rw [← hn, counit_sourceUnit₀, targetDecoder_unit]

public abbrev N : ChainComplex D ℕ := (normalizedMooreComplex D).obj sourceSimplicial

public abbrev normalization : A ⟶ N :=
  DoldKan.PInftyToNormalizedMooreComplex sourceSimplicial

public abbrev inclusion : N ⟶ A := inclusionOfMooreComplexMap sourceSimplicial

@[expose] public def normalizedClassX : N.homology 1 :=
  (HomologicalComplex.homologyMap normalization 1).hom classX

@[expose] public def normalizedClassTwoX : N.homology 1 :=
  (HomologicalComplex.homologyMap normalization 1).hom classTwoX

@[expose] public def normalizedDecoder : N.homology 1 ⟶ ModuleCat.of k k :=
  HomologicalComplex.homologyMap inclusion 1 ≫ homologyDecoder

private theorem normalization_detector :
    HomologicalComplex.homologyMap normalization 1 ≫ normalizedDecoder = homologyDecoder := by
  change HomologicalComplex.homologyMap normalization 1 ≫
      (HomologicalComplex.homologyMap inclusion 1 ≫ homologyDecoder) = homologyDecoder
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp]
  let p : A ⟶ A := DoldKan.PInfty
  have h : normalization ≫ inclusion = p :=
    DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap sourceSimplicial
  have hp : HomologicalComplex.homologyMap p 1 = 𝟙 (A.homology 1) :=
    ((DoldKan.homotopyPInftyToId sourceSimplicial).homologyMap_eq 1).trans
      (HomologicalComplex.homologyMap_id A 1)
  have hmap : HomologicalComplex.homologyMap (normalization ≫ inclusion) 1 =
      𝟙 (A.homology 1) :=
    (congrArg (fun f : A ⟶ A => HomologicalComplex.homologyMap f 1) h).trans hp
  exact (congrArg (fun f : A.homology 1 ⟶ A.homology 1 => f ≫ homologyDecoder) hmap).trans
    (Category.id_comp homologyDecoder)

public theorem normalizedClassX_value : normalizedDecoder.hom normalizedClassX = 1 := by
  have h := ConcreteCategory.congr_hom normalization_detector classX
  exact h.trans classX_value

public theorem normalizedClassTwoX_value : normalizedDecoder.hom normalizedClassTwoX = 2 := by
  have h := ConcreteCategory.congr_hom normalization_detector classTwoX
  exact h.trans classTwoX_value

public theorem normalizedClassX_nonzero : normalizedClassX ≠ 0 := by
  intro h
  have hd := normalizedClassX_value
  rw [h, map_zero] at hd
  exact zero_ne_one hd

@[expose] public def twiceN : N ⟶ N := (normalizedMooreComplex D).map twiceBar

private theorem normalization_twice : twiceA ≫ normalization = normalization ≫ twiceN :=
  DoldKan.PInftyToNormalizedMooreComplex_naturality twiceBar

public theorem normalized_twice_value :
    normalizedDecoder.hom ((HomologicalComplex.homologyMap twiceN 1).hom normalizedClassX) = 2 := by
  have h := congrArg (fun f : A ⟶ N => HomologicalComplex.homologyMap f 1)
    normalization_twice
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
  have hp := ConcreteCategory.congr_hom h classX
  change (HomologicalComplex.homologyMap normalization 1).hom
      ((HomologicalComplex.homologyMap twiceA 1).hom classX) =
    (HomologicalComplex.homologyMap twiceN 1).hom normalizedClassX at hp
  rw [← hp]
  have hd := ConcreteCategory.congr_hom normalization_detector
    ((HomologicalComplex.homologyMap twiceA 1).hom classX)
  exact hd.trans twice_classX_value

public scoped instance identityRestrictionFull : U'.Full := Functor.Full.of_iso (ModuleCat.restrictScalarsId k).symm

@[expose] public def scalarSquare : Comonad.FunctorSquare G H F :=
  Adjunction.ComonadSquare.functorSquare a b leftSquare

private theorem scalarSquare_component : scalarSquare.app M =
    leftSquare.inv.app (U.obj M) ≫
      L'.map ((Adjunction.ComonadSquare.rightMate a b leftSquare).app M) :=
  Adjunction.ComonadSquare.functorSquare_app a b leftSquare M

@[expose] public def targetUnitDecoder : H.obj (F.obj M) ⟶ ModuleCat.of k k :=
  b.counit.app (F.obj M) ≫ targetDecoder

public theorem scalarSquare_unit_value :
    targetUnitDecoder.hom ((scalarSquare.app M).hom rawUnit₀) = 1 := by
  have h := ConcreteCategory.congr_hom (scalarSquare.counit M) rawUnit₀
  change (b.counit.app (F.obj M)).hom ((scalarSquare.app M).hom rawUnit₀) =
    (F.map (a.counit.app M)).hom rawUnit₀ at h
  change targetDecoder.hom ((b.counit.app (F.obj M)).hom
    ((scalarSquare.app M).hom rawUnit₀)) = 1
  rw [h]
  exact rawUnit_value

public theorem scalarSquare_X_zero : (scalarSquare.app V₀).hom rawX₁ = 0 := by
  have hi : Function.Injective (b.counit.app (F.obj V₀)).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  let ε : H.obj (F.obj V₀) ⟶ F.obj V₀ := b.counit.app (F.obj V₀)
  change Function.Injective ε.hom at hi
  apply hi
  have he : scalarSquare.app V₀ ≫ ε = F.map (a.counit.app V₀) := scalarSquare.counit V₀
  have h := congrArg (fun f : F.obj V₁ ⟶ F.obj V₀ => f.hom rawX₁) he
  change ε.hom ((scalarSquare.app V₀).hom rawX₁) = (F.map (a.counit.app V₀)).hom rawX₁ at h
  exact h.trans (mapped_face₀_X.trans ε.hom.map_zero.symm)

public theorem scalarSquare_not_injective : ¬ Function.Injective (scalarSquare.app V₀).hom := by
  intro h
  exact rawX₁_nonzero (h (scalarSquare_X_zero.trans (map_zero _).symm))

public theorem scalarSquare_two_unit_value :
    targetUnitDecoder.hom ((scalarSquare.app M).hom ((2 : k) • rawUnit₀)) = 2 := by
  rw [map_smul, map_smul, scalarSquare_unit_value, smul_eq_mul, mul_one]

private abbrev originalN : ChainComplex C ℕ := (normalizedMooreComplex C).obj P.left

private def originalNormalizedUnit : originalN.X 0 :=
  ((DoldKan.PInftyToNormalizedMooreComplex P.left).f 0).hom sourceUnit₀

/-- This incoming point is formed in the original Moore complex before scalar extension. -/
private def scalarNormalizedUnit : F.obj (originalN.X 0) :=
  (cEval.unit.app (originalN.X 0)).hom originalNormalizedUnit

private theorem originalNormalizedUnit_inclusion :
    ((inclusionOfMooreComplexMap P.left).f 0).hom originalNormalizedUnit = sourceUnit₀ := by
  let a₀ : V₀ ⟶ originalN.X 0 := (DoldKan.PInftyToNormalizedMooreComplex P.left).f 0
  let i₀ : originalN.X 0 ⟶ V₀ := (inclusionOfMooreComplexMap P.left).f 0
  let p : (alternatingFaceMapComplex C).obj P.left ⟶ (alternatingFaceMapComplex C).obj P.left :=
    DoldKan.PInfty
  have h := congrArg (fun f : (alternatingFaceMapComplex C).obj P.left ⟶
      (alternatingFaceMapComplex C).obj P.left => f.f 0)
    (DoldKan.PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap P.left)
  have hcomp : a₀ ≫ i₀ = p.f 0 := h
  have hid : p.f 0 = 𝟙 V₀ := DoldKan.PInfty_f_0
  change i₀.hom (a₀.hom sourceUnit₀) = sourceUnit₀
  exact congrArg (fun f : V₀ ⟶ V₀ => f.hom sourceUnit₀) (hcomp.trans hid)

private theorem scalarNormalizedUnit_inclusion :
    (F.map ((inclusionOfMooreComplexMap P.left).f 0)).hom scalarNormalizedUnit = rawUnit₀ := by
  have h := ConcreteCategory.congr_hom
    (cEval.unit_naturality ((inclusionOfMooreComplexMap P.left).f 0)) originalNormalizedUnit
  change (cEval.unit.app V₀).hom
      (((inclusionOfMooreComplexMap P.left).f 0).hom originalNormalizedUnit) =
    (F.map ((inclusionOfMooreComplexMap P.left).f 0)).hom scalarNormalizedUnit at h
  rw [originalNormalizedUnit_inclusion] at h
  exact h.symm

public abbrev liftedA : ChainComplex (ModuleCat.{1} k) ℕ :=
  (liftField.mapHomologicalComplex (ComplexShape.down ℕ)).obj A

public abbrev liftedCyclePoint := liftField.map rawCyclePoint

public theorem liftedCyclePoint_d : liftedCyclePoint ≫ liftedA.d 1 0 = 0 := by
  change liftField.map rawCyclePoint ≫ liftField.map (A.d 1 0) = 0
  rw [← liftField.map_comp, rawCyclePoint_d, liftField.map_zero]

@[expose] public def liftedActualClassPoint : liftField.obj (ModuleCat.of k k) ⟶ liftedA.homology 1 :=
  liftedA.liftCycles liftedCyclePoint 0 (by norm_num) liftedCyclePoint_d ≫ liftedA.homologyπ 1

/-- This lifted class is obtained from its raw lifted cycle, before any homology comparison. -/
@[expose] public def liftedActualClassX : liftedA.homology 1 :=
  liftedActualClassPoint.hom (ULift.up (1 : k))

public theorem liftedBoundary_decoder :
    (liftedA.sc 1).toCycles ≫ (liftedA.sc 1).iCycles ≫ liftField.map rawDecoder = 0 := by
  let S := liftedA.sc 1
  let d : S.X₂ ⟶ liftField.obj (ModuleCat.of k k) := liftField.map rawDecoder
  change S.toCycles ≫ (S.iCycles ≫ d) = 0
  have hi : S.toCycles ≫ S.iCycles = S.f := ShortComplex.toCycles_i (S := S)
  have h : S.f ≫ d = 0 := by
    have hp : (ComplexShape.down ℕ).prev 1 = (2 : ℕ) :=
      ComplexShape.prev_eq' (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel 2 1 from by decide)
    change liftedA.d ((ComplexShape.down ℕ).prev 1) 1 ≫ liftField.map rawDecoder = 0
    rw [hp]
    change liftField.map (A.d 2 1) ≫ liftField.map rawDecoder = 0
    exact (liftField.map_comp (A.d 2 1) rawDecoder).symm.trans
      ((congrArg liftField.map bar_boundary_decoder).trans
        (liftField.map_zero (A.X 2) (ModuleCat.of k k)))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f : S.X₁ ⟶ S.X₂ => f ≫ d) hi).trans h)

@[expose] public def liftedActualDecoder : liftedA.homology 1 ⟶ liftField.obj (ModuleCat.of k k) :=
  (liftedA.sc 1).descHomology ((liftedA.sc 1).iCycles ≫ liftField.map rawDecoder)
    liftedBoundary_decoder

private theorem liftedActualClassPoint_decoder :
    liftedActualClassPoint ≫ liftedActualDecoder = liftedCyclePoint ≫ liftField.map rawDecoder := by
  let S := liftedA.sc 1
  let d : S.X₂ ⟶ liftField.obj (ModuleCat.of k k) := liftField.map rawDecoder
  let w : S.cycles ⟶ liftField.obj (ModuleCat.of k k) := S.iCycles ≫ d
  let x : liftField.obj (ModuleCat.of k k) ⟶ S.cycles := liftedA.liftCycles liftedCyclePoint 0 (by norm_num) liftedCyclePoint_d
  have hw : S.toCycles ≫ w = 0 := liftedBoundary_decoder
  have hπ : S.homologyπ ≫ S.descHomology w hw = w :=
    ShortComplex.π_descHomology (S := S) w hw
  have hi : x ≫ S.iCycles = liftedCyclePoint :=
    HomologicalComplex.liftCycles_i (K := liftedA) liftedCyclePoint 0 (by norm_num) liftedCyclePoint_d
  change (x ≫ S.homologyπ) ≫ S.descHomology w hw = liftedCyclePoint ≫ d
  calc
    _ = x ≫ (S.homologyπ ≫ S.descHomology w hw) := Category.assoc _ _ _
    _ = x ≫ w := congrArg (fun f : S.cycles ⟶ liftField.obj (ModuleCat.of k k) => x ≫ f) hπ
    _ = (x ≫ S.iCycles) ≫ d := (Category.assoc _ _ _).symm
    _ = _ := congrArg (fun f : liftField.obj (ModuleCat.of k k) ⟶ S.X₂ => f ≫ d) hi

public theorem liftedActualClassX_value :
    (liftedActualDecoder.hom liftedActualClassX).down = 1 := by
  let K₀ := ModuleCat.of k k
  let K := liftField.obj K₀
  let t : K := ULift.up (1 : k)
  let d : A.X 1 ⟶ K₀ := rawDecoder
  let x : A.X 1 := rawX₁
  have h := congrArg (fun f : K ⟶ K => f.hom t) liftedActualClassPoint_decoder
  have h₀ := ModuleCat.comp_apply liftedActualClassPoint liftedActualDecoder t
  have h₁ := ModuleCat.comp_apply liftedCyclePoint (liftField.map d) t
  have h₂ : (liftField.map d).hom (liftedCyclePoint.hom t) =
      (ULift.up (d.hom (rawCyclePoint.hom (1 : k))) : K) := rfl
  have h₃ : rawCyclePoint.hom (1 : k) = (1 : k) • x := rfl
  have hd : d.hom x = (1 : k) := rawDecoder_X
  have hval := congrArg ULift.down (h₀.symm.trans (h.trans (h₁.trans h₂)))
  exact hval.trans ((congrArg d.hom h₃).trans (by rw [one_smul, hd]))

@[expose] public def liftedTwiceA : liftedA ⟶ liftedA :=
  (liftField.mapHomologicalComplex (ComplexShape.down ℕ)).map twiceA

private theorem liftedActualClassPoint_twice :
    liftedActualClassPoint ≫ HomologicalComplex.homologyMap liftedTwiceA 1 =
      liftedActualClassPoint + liftedActualClassPoint := by
  unfold liftedActualClassPoint
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]
  have hp : liftedCyclePoint ≫ liftedTwiceA.f 1 = liftedCyclePoint + liftedCyclePoint := by
    change liftField.map rawCyclePoint ≫ liftField.map (twiceA.f 1) = _
    rw [twiceA_f, liftField.map_add, liftField.map_id,
      Preadditive.comp_add, Category.comp_id]
  let z : liftField.obj (ModuleCat.of k k) ⟶ liftedA.cycles 1 :=
    liftedA.liftCycles liftedCyclePoint 0 (by norm_num) liftedCyclePoint_d
  have hz : (liftedCyclePoint ≫ liftedTwiceA.f 1) ≫ liftedA.d 1 0 = 0 := by
    rw [hp, Preadditive.add_comp, liftedCyclePoint_d, zero_add]
  let t : liftField.obj (ModuleCat.of k k) ⟶ liftedA.cycles 1 :=
    liftedA.liftCycles (liftedCyclePoint ≫ liftedTwiceA.f 1) 0 (by norm_num) hz
  have h₀ : t ≫ liftedA.iCycles 1 = liftedCyclePoint ≫ liftedTwiceA.f 1 :=
    HomologicalComplex.liftCycles_i (K := liftedA) (liftedCyclePoint ≫ liftedTwiceA.f 1) 0 (by norm_num) hz
  have h₁ : z ≫ liftedA.iCycles 1 = liftedCyclePoint :=
    HomologicalComplex.liftCycles_i (K := liftedA) liftedCyclePoint 0 (by norm_num) liftedCyclePoint_d
  let i : liftedA.cycles 1 ⟶ liftedA.X 1 := liftedA.iCycles 1
  have hadd : (z + z) ≫ i = z ≫ i + z ≫ i := by rw [Preadditive.add_comp]
  have hsum : t = z + z := by
    apply (cancel_mono (liftedA.iCycles 1)).1
    change t ≫ i = (z + z) ≫ i
    exact h₀.trans (hp.trans
      ((congrArg₂ (fun f g : liftField.obj (ModuleCat.of k k) ⟶ liftedA.X 1 => f + g) h₁.symm h₁.symm).trans hadd.symm))
  let π : liftedA.cycles 1 ⟶ liftedA.homology 1 := liftedA.homologyπ 1
  have hπ : (z + z) ≫ π = z ≫ π + z ≫ π := by rw [Preadditive.add_comp]
  change t ≫ π = z ≫ π + z ≫ π
  exact (congrArg (fun f : liftField.obj (ModuleCat.of k k) ⟶ liftedA.cycles 1 => f ≫ π) hsum).trans hπ

public theorem liftedActualTwice_value :
    (liftedActualDecoder.hom
      ((HomologicalComplex.homologyMap liftedTwiceA 1).hom liftedActualClassX)).down = 2 := by
  have h := ConcreteCategory.congr_hom liftedActualClassPoint_twice (ULift.up (1 : k))
  change (HomologicalComplex.homologyMap liftedTwiceA 1).hom liftedActualClassX =
    liftedActualClassX + liftedActualClassX at h
  rw [h, map_add]
  change (liftedActualDecoder.hom liftedActualClassX).down +
    (liftedActualDecoder.hom liftedActualClassX).down = 2
  rw [liftedActualClassX_value]
  rfl

end NormalizedBarScalarSquareTests

end
