/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.ActionSquare
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SquareBoundary

/-!
# The Mayer-Vietoris ladder of the Thom action

The Thom action is a product with a fixed class, on the chain level pulled back along the diagonal
of each piece. So it commutes with the boundary maps of the exact squares.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes MotivicBundleModels GeneralMotivicBundleFrameMaps
open PointedMotivicModels PointedMotivicQuotients ReducedMotivicCohomologyModels
open EffectiveMotivicComplexModels MotivicRealizationComparisons
open MotivicAffineQuotientModels MotivicAffineTateComparisons PointedMotivicQuotientMaps
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open MotivicPointedProducts MotivicTateThomModels MotivicTorusClassModels
open MotivicCofiberComparisons GeneralMotivicBundleThom
open FiniteBundleCycleRealization FiniteBundleThomComparisons TensorCone

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G₀} {S : TransferSheafificationModel D₀ G₀}
  {T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R)}
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)
  (I : KInjectiveResolutionSystem k) (Q : PointedSimplicialModuleFunctor k)
  (F : ReducedFreeNisSystem k) (J : ReducedFreeAdjunction F Q)
  (Msec : ModuleSectionSystem Q)
  (V : AffineTateMapSystem (N := N) (B := B) (I := I) (Q := Q))
  (T₀ : AffineThomCycleSections (D₀ := D₀) (G := G₀) (P := P)
    (A := A) (R := R) (N := N) (Q := Q) (M := Msec))
  {J₀ : TorusConcatenation A}
  {M₀ : SingularCycleProduct (S := S) N T J₀} {Z : EilenbergZilberModel N}
  {V₀ : NegativeTensorComparison N}
  (K : CoefficientMultiplicationSystem N T B M₀ Z V₀)
  (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)
  (H : DerivedTensorShifts N F₀ D) (M₁ : ReducedSmashComultiplication N F)
  (hF : IsFreeTensorComparison N F₀ D F)

attribute [local instance] HasDerivedCategory.standard

private lemma cupWith_pre {X Y X' X'' P' L' R' : CochainComplex (NisModules (k := k)) ℤ}
    (μ : cochainTensor N P' L' ⟶ R') (r : ℤ)
    (v : DerivedCategory.Q.obj Y ⟶ (DerivedCategory.Q.obj L')⟦r⟧)
    (hX : IsIso (tensorComparison N F₀ D X Y)) (φ : X' ⟶ cochainTensor N X Y) (a : X'' ⟶ X')
    (p : ℤ) (u : DerivedCategory.Q.obj X ⟶ (DerivedCategory.Q.obj P')⟦p⟧) :
    DerivedCategory.Q.map a ≫ cupWith F₀ D μ r v hX φ p u = cupWith F₀ D μ r v hX (a ≫ φ) p u := by
  unfold cupWith
  rw [Functor.map_comp, Category.assoc]

/- The external product is a product with a fixed class. -/
private theorem externalCup_eq (X Y : PointedSpaces (k := k)) (p q r s : ℤ)
    (A₁ A₂ A₃ : ModuleCat.{1} ℤ)
    (μ : TensorProduct ℤ A₁ A₂ →ₗ[ℤ] A₃) (u : ReducedCohomology B F X p q A₁)
    (v : ReducedCohomology B F Y r s A₂) :
    externalCup N B K F₀ D H F M₁ hF X Y p q r s A₁ A₂ A₃ μ u v =
      cupWith F₀ D (K.map A₁ A₂ A₃ μ q s) r v (hF X Y) (reducedSmashMap N F M₁ Z V₀ X Y) p u := by
  have hn := H.normalization ((B.weightFunctor q).obj A₁) ((B.weightFunctor s).obj A₂) p r
  have hc := Functor.commShiftIso_hom_naturality DerivedCategory.Q (K.map A₁ A₂ A₃ μ q s) (p + r)
  unfold externalCup cupWith tensorHom unshift derivedCoefficientMultiplication
  simp only [tail_eq, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn, dtensor_comp_assoc, hc]

variable {X : SmoothScheme k} {M : X.scheme.left.Modules} {d : ℕ} {G : BundleGeometry X M d}
  (t : ThomClass N B I Q F J V T₀ G) (U₀ : IntegerCoefficientUnits)
  (W : PointedSpaces (k := k)) (p q : ℤ) (A₁ : ModuleCat.{1} ℤ)

/- The chain-level product of a piece with the ambient Thom space. -/
def pieceCup (Z : EilenbergZilberModel N) (V₀ : NegativeTensorComparison N) (y : Piece G) :
    (reducedComplexFunctor F).obj (smash W y.bundle.thom) ⟶
      cochainTensor N ((reducedComplexFunctor F).obj (smash W (representedPointed y.base)))
        ((reducedComplexFunctor F).obj G.thom) :=
  (reducedComplexFunctor F).map (y.diagonal.map W ≫ smashMap (𝟙 _) y.map) ≫
    reducedSmashMap N F M₁ Z V₀ _ _

include J in
private theorem pieceCup_natural {y y' : Piece G} {u : y.base ⟶ y'.base}
    (r : PairOver y.bundle y'.bundle u) (hr : r.map ≫ y'.map = y.map) :
    (reducedComplexFunctor F).map (smashMap (𝟙 W) r.map) ≫ pieceCup N F M₁ W Z V₀ y' =
      pieceCup N F M₁ W Z V₀ y ≫
        tm ((reducedComplexFunctor F).map (smashMap (𝟙 W) (representedMap u))) _ := by
  have e : smashMap (𝟙 W) r.map ≫ y'.diagonal.map W ≫ smashMap (𝟙 _) y'.map =
      (y.diagonal.map W ≫ smashMap (𝟙 _) y.map) ≫
        smashMap (smashMap (𝟙 W) (representedMap u)) (𝟙 G.thom) := by
    rw [← Category.assoc, pair_diagonal_natural r y.diagonal y'.diagonal W, Category.assoc,
      smashMap_comp', hr, Category.comp_id, Category.assoc, smashMap_comp', Category.id_comp,
      Category.comp_id]
  unfold pieceCup
  rw [← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc,
    reducedSmash_natural N F Q J M₁ Z V₀, CategoryTheory.Functor.map_id, Category.assoc]

/- The Thom action on a piece is a product with the class of the ambient bundle. -/
private theorem action_eq_cup (y : Piece G)
    (x : ReducedCohomology B F (smash W (representedPointed y.base)) p q A₁) :
    actOn N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W q A₁ p y x =
      cupWith F₀ D (K.map A₁ integerCoefficients A₁ (U₀.map A₁) q (d : ℤ)) (2 * (d : ℤ)) t.value
        (hF _ _) (pieceCup N F M₁ W Z V₀ y) p x := by
  have hx : ReducedMotivicCohomologyModels.pullback B F (𝟙 (smash W (representedPointed y.base)))
      p q A₁ x = x := by
    simp only [ReducedMotivicCohomologyModels.pullback, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hc := externalCup_natural N F Q J M₁ Z V₀ B K F₀ D H hF
    (𝟙 (smash W (representedPointed y.base))) y.map p q (2 * (d : ℤ)) (d : ℤ) A₁
    integerCoefficients A₁ (U₀.map A₁) x t.value
  rw [hx] at hc
  change ReducedMotivicCohomologyModels.pullback B F (y.diagonal.map W) (p + 2 * (d : ℤ))
    (q + (d : ℤ)) A₁ (externalCup N B K F₀ D H F M₁ hF (smash W (representedPointed y.base))
      y.bundle.thom p q (2 * (d : ℤ)) (d : ℤ) A₁ integerCoefficients A₁ (U₀.map A₁) x
        (ReducedMotivicCohomologyModels.pullback B F y.map (2 * (d : ℤ)) (d : ℤ)
          integerCoefficients t.value)) = _
  rw [← hc, pb_comp, externalCup_eq]
  exact cupWith_pre N F₀ D _ _ _ _ _ _ _ _

variable {y₀ y₁ y₂ y₃ : Piece G} (sq : PieceSquare y₀ y₁ y₂ y₃)

/- **The Thom action commutes with the boundary maps of the two exact squares.** -/
theorem boundary_compatible :
    BoundaryCompatible N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W q A₁ sq := by
  intro m n h h' x
  rw [action_eq_cup, action_eq_cup]
  have base := (IntersectionSquare.const W).smashSquare sq.base.represented
  have thom := (IntersectionSquare.const W).smashSquare
    (sq.total.thom sq.open₁ sq.open₂ sq.open₁' sq.open₂')
  exact ses_boundary F₀ D
    (complexes_shortExact F _ _ _ _ base.comm (level_shortExact F base
      (sq.base.represented_cover.smash_left W)))
    (complexes_shortExact F _ _ _ _ thom.comm (level_shortExact F thom
      (sq.total.thom_cover.smash_left W)))
    (pieceCup N F M₁ W Z V₀ y₀) (middle (pieceCup N F M₁ W Z V₀ y₁) (pieceCup N F M₁ W Z V₀ y₂))
    (pieceCup N F M₁ W Z V₀ y₃)
    (middle_lift (pieceCup_natural N Q F J M₁ W sq.r₁ sq.map₁)
      (pieceCup_natural N Q F J M₁ W sq.r₂ sq.map₂))
    (middle_desc (pieceCup_natural N Q F J M₁ W sq.s₁ sq.map₁')
      (pieceCup_natural N Q F J M₁ W sq.s₂ sq.map₂'))
    (hF _ _) (comparison_biprod F₀ D (hF _ _) (hF _ _)) (hF _ _)
    (K.map A₁ integerCoefficients A₁ (U₀.map A₁) q (d : ℤ)) (2 * (d : ℤ)) t.value h h' x

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
