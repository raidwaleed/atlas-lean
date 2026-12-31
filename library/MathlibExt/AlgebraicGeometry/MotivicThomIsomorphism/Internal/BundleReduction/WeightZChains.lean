/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.WeightRaw
public import Mathlib.Algebra.Homology.AlternatingConst
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The coefficient complex of weight zero

The chain complex of a simplicial sheaf that is constant in the simplicial direction is homotopy
equivalent to its term in degree zero (`constantChains`). This applies to the reduced free sheaf of
a smooth scheme (`freeDerived`) and to the coefficient complex of weight zero
(`coefficientDerived`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry FiniteTransferCycleModels FiniteTransferProductModels
open MotivicStandardSchemes EffectiveMotivicComplexModels NisnevichTransferModels
open PointedMotivicModels ReducedMotivicCohomologyModels MotivicRealizationComparisons
open MotivicCycleProducts MotivicTensorOperations MotivicTorusClassModels
open AlgebraicTopology HomologicalComplex MathlibExt.SpectraSource
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
local notation "Sh" => NisModules (k := k)

/- An augmented constant simplicial object as detected by its structure maps. -/
def constantIso {C : Type*} [Category* C] (Y : SimplicialObject C)
    (h : ∀ n, IsIso (Y.map (augment n))) :
    (Functor.const _).obj (Y.obj (op ⦋0⦌)) ≅ Y :=
  NatIso.ofComponents (fun n => asIso (Y.map (augment n))) (by
    intro i j f
    have he : augment i ≫ f = augment j := SimplexCategory.isTerminalZero.op.hom_ext _ _
    simp [← Y.map_comp, he])

def extendedEquiv {X Y : ChainComplex Sh ℕ} (e : HomotopyEquiv X Y) :
    HomotopyEquiv (X.extend negativeEmbedding) (Y.extend negativeEmbedding) where
  hom := extendMap e.hom negativeEmbedding
  inv := extendMap e.inv negativeEmbedding
  homotopyHomInvId := by
    simpa only [extendMap_comp, extendMap_id] using e.homotopyHomInvId.extend negativeEmbedding
  homotopyInvHomId := by
    simpa only [extendMap_comp, extendMap_id] using e.homotopyInvHomId.extend negativeEmbedding

/- Homotopy equivalence before applying any coefficient functor. -/
def constantChains (Y : SimplicialObject Sh) (h : ∀ n, IsIso (Y.map (augment n))) :
    HomotopyEquiv ((alternatingChains Y).extend negativeEmbedding)
      ((CochainComplex.singleFunctor Sh 0).obj (Y.obj (op ⦋0⦌))) := by
  let e := (alternatingFaceMapComplex Sh).mapIso (constantIso Y h).symm
  let b := (SimplicialObject.Augmented.ExtraDegeneracy.const (Y.obj (op ⦋0⦌))).homotopyEquiv
  refine (extendedEquiv ((HomotopyEquiv.ofIso e).trans b)).trans (HomotopyEquiv.ofIso ?_)
  exact extendSingleIso negativeEmbedding _ 0 0 (by simp [negativeEmbedding])

def derivedIso {L M : CochainComplex Sh ℤ} (e : HomotopyEquiv L M) :
    DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj M := by
  let _ := e.quasiIso_hom
  exact asIso (DerivedCategory.Q.map e.hom)

variable (F : ReducedFreeNisSystem k) (X : SmoothScheme k)

/- A scheme represented simplicially has no non-constant simplicial direction. -/
theorem free_iso (n : SimplexCategoryᵒᵖ) :
    IsIso (((reducedSimplicialFunctor F).obj (representedPointed X)).map (augment n)) := by
  let Y := representedPointed X
  let a := augment n
  have hi (U : (SmoothScheme k)ᵒᵖ) : IsIso (((F.functor.obj Y).map a).app U) := by
    let i := F.valueIso Y (op ⦋0⦌) U PUnit.unit
    let j := F.valueIso Y n U PUnit.unit
    let f := ((F.functor.obj Y).map a).app U
    have he : i.inv ≫ f ≫ j.hom = 𝟙 _ := by
      ext v
      exact F.simplex_eq Y _ _ a U PUnit.unit PUnit.unit rfl v
    have hf : f = i.hom ≫ j.inv := by
      apply (cancel_epi i.inv).mp
      apply (cancel_mono j.hom).mp
      rw [Category.assoc, he, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    change IsIso f
    rw [hf]
    infer_instance
  have := NatIso.isIso_of_isIso_app ((F.functor.obj Y).map a)
  exact (presheafToSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).map_isIso
    ((F.functor.obj Y).map a)

abbrev freeTerm := ((reducedSimplicialFunctor F).obj (representedPointed X)).obj (op ⦋0⦌)

def freeDerived : DerivedCategory.Q.obj ((reducedComplexFunctor F).obj (representedPointed X)) ≅
    (DerivedCategory.singleFunctor Sh 0).obj (freeTerm F X) := by
  let Y := (reducedSimplicialFunctor F).obj (representedPointed X)
  let e := AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := Y)
  exact derivedIso ((extendedEquiv e).trans (constantChains Y (free_iso F X)))

variable {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G₀} {S : TransferSheafificationModel D₀ G₀}
  {T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E) (C := C) (A := A) (R := R)}
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)

local notation "sing" => singularNis (D := D₀) (G := G₀) (P := P) (E := E) (C := C)
  (A := A) (R := R) (S := S) T 0
local notation "tate" => tateComplex (D := D₀) (G := G₀) (P := P) (E := E) (C := C)
  (A := A) (R := R) (S := S) T 0

def tateZero : HomotopyEquiv tate ((CochainComplex.singleFunctor Sh 0).obj
    ((sing).obj (op ⦋0⦌))) := by
  have h (n : SimplexCategoryᵒᵖ) : IsIso ((sing).map (augment n)) := by
    have := singular_iso T n
    exact (S.functor ⋙ forgetNisnevich D₀ G₀).map_isIso ((T.singular 0).object.map (augment n))
  rw [tateComplex, ite_eq_left (le_refl _)]
  change HomotopyEquiv (((alternatingChains sing).extend negativeEmbedding)⟦-(↑(0 : ℕ) : ℤ)⟧) _
  rw [Nat.cast_zero, neg_zero]
  exact (HomotopyEquiv.ofIso ((shiftFunctorZero _ ℤ).app _)).trans (constantChains sing h)

abbrev coeffTensor (D : ModuleCat.{1} ℤ) := N.functor.flip.obj (constantCoefficient D)

def coeffIso (D : ModuleCat.{1} ℤ) :
    (B.weightFunctor 0).obj D ≅ ((coeffTensor N D).mapHomologicalComplex (.up ℤ)).obj tate := by
  refine HomologicalComplex.Hom.isoOfComponents (B.termIso D 0) ?_
  rintro i j h
  obtain rfl : i + 1 = j := h
  exact (B.differential_eq D 0 i).symm

abbrev term₀ (D : ModuleCat.{1} ℤ) := (coeffTensor N D).obj ((sing).obj (op ⦋0⦌))

def coefficientDerived (D : ModuleCat.{1} ℤ) :
    DerivedCategory.Q.obj ((B.weightFunctor 0).obj D) ≅
      (DerivedCategory.singleFunctor Sh 0).obj (term₀ (S := S) (T := T) N D) := by
  have : (coeffTensor N D).Additive := by
    constructor
    intro L M a b
    exact NatTrans.congr_app (N.functor.map_add (f := a) (g := b)) (constantCoefficient D)
  let e := (coeffTensor N D).mapHomotopyEquiv (tateZero (S := S) (T := T))
  exact DerivedCategory.Q.mapIso (coeffIso N B D) ≪≫ derivedIso e ≪≫
    DerivedCategory.Q.mapIso ((singleMapHomologicalComplex (coeffTensor N D) (.up ℤ) 0).app _)

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.WeightZero
