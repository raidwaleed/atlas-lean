/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.PieceSquares

/-!
# The Thom action on the exact squares of two opens

The Thom action commutes with the restriction maps of the squares, and the Mayer-Vietoris ladder
follows once it commutes with their boundary maps.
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
open FiniteBundleCycleRealization FiniteBundleThomComparisons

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

variable {X : SmoothScheme k} {M : X.scheme.left.Modules} {d : ℕ} {G : BundleGeometry X M d}
  (t : ThomClass N B I Q F J V T₀ G) (U₀ : IntegerCoefficientUnits)
  (W : PointedSpaces (k := k)) (p q : ℤ) (A₁ : ModuleCat.{1} ℤ)

/- The action of the class on one piece, as an additive map. -/
abbrev actOn (r : ℤ) (y : Piece G) :=
  pieceAction N B I Q F J Msec V T₀ K F₀ D H M₁ hF G t U₀ W r q A₁ y

/- The Thom action commutes with restriction along a map of pieces. -/
private theorem action_restrict_piece {y y' : Piece G} {u : y.base ⟶ y'.base}
    (r : PairOver y.bundle y'.bundle u) (hr : r.map ≫ y'.map = y.map)
    (x : ReducedCohomology B F (smash W (representedPointed y'.base)) p q A₁) :
    actOn N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W q A₁ p y
        (ReducedMotivicCohomologyModels.pullback B F (smashMap (𝟙 W) (representedMap u)) p q A₁ x) =
      ReducedMotivicCohomologyModels.pullback B F (smashMap (𝟙 W) r.map) (p + 2 * (d : ℤ))
        (q + (d : ℤ)) A₁ (actOn N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W q A₁ p y' x) := by
  change actionBy N B F K F₀ D H M₁ hF y.bundle y.diagonal U₀ W p q A₁
      (pieceValue N B I Q F J Msec V T₀ G t y) _ =
    ReducedMotivicCohomologyModels.pullback B F (smashMap (𝟙 W) r.map) (p + 2 * (d : ℤ))
      (q + (d : ℤ)) A₁ (actionBy N B F K F₀ D H M₁ hF y'.bundle y'.diagonal U₀ W p q A₁
        (pieceValue N B I Q F J Msec V T₀ G t y') x)
  unfold actionBy pieceValue
  rw [pb_comp, pair_diagonal_natural r y.diagonal y'.diagonal W, ← pb_comp,
    externalCup_natural N F Q J, pb_comp, hr]

variable {y₀ y₁ y₂ y₃ : Piece G} (sq : PieceSquare y₀ y₁ y₂ y₃)

/- The Thom action commutes with the boundary maps of the two exact squares. -/
def BoundaryCompatible : Prop :=
  ∀ (m n : ℤ) (h : m + 1 = n) (h' : m + 2 * (d : ℤ) + 1 = n + 2 * (d : ℤ))
    (x : ReducedCohomology B F (smash W (representedPointed y₀.base)) m q A₁),
    actOn N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W q A₁ n y₃
        ((sq.baseSquare F W).conn (DerivedCategory.Q.obj ((B.weightFunctor q).obj A₁)) m n h x) =
      (sq.thomSquare F W).conn (DerivedCategory.Q.obj ((B.weightFunctor (q + (d : ℤ))).obj A₁))
        _ _ h' (actOn N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W q A₁ m y₀ x)

/- The ladder of the two squares. -/
theorem window_of_boundary
    (h : BoundaryCompatible N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W q A₁ sq) (r : ℤ) :
    Nonempty (MVWindow N B I Q F J Msec V T₀ K F₀ D H M₁ hF G t U₀ W r q A₁ y₁ y₂ y₀ y₃) :=
  ⟨ladder (sq.baseSquare F W) (DerivedCategory.Q.obj ((B.weightFunctor q).obj A₁))
    (sq.thomSquare F W) (DerivedCategory.Q.obj ((B.weightFunctor (q + (d : ℤ))).obj A₁))
    (r - 1) r _ _ (by omega) (by omega) _ _ _ _ _ _ _
    (action_restrict_piece N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W (r - 1) q A₁ sq.r₁ sq.map₁)
    (action_restrict_piece N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W (r - 1) q A₁ sq.r₂ sq.map₂)
    (action_restrict_piece N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W r q A₁ sq.r₁ sq.map₁)
    (action_restrict_piece N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W r q A₁ sq.r₂ sq.map₂)
    (action_restrict_piece N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W r q A₁ sq.s₁ sq.map₁')
    (action_restrict_piece N B I Q F J Msec V T₀ K F₀ D H M₁ hF t U₀ W r q A₁ sq.s₂ sq.map₂')
    (h (r - 1) r (by omega) (by omega))⟩

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.MayerVietorisRows
