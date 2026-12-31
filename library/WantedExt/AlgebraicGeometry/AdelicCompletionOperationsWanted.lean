/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
public import MathlibExt.AlgebraicGeometry.CompletedAdelicPointHeights
public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperationsAdmissible
public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperationsAllPlaceIso
public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperationsHeightLimit

/-!
# Construction requests on the literal adelic Cauchy quotient

The remaining algebraic requests describe tensor and pullback on completed fibres at
every place, with their action on local sections. The metric requests ask for realization,
tensor, power and pullback in the fixed-gauge completion, with prescribed pointwise
limit norms. Height convergence retains the boundary integrability condition.
Modelled on Yuan--Zhang, arXiv:2105.13587v9, Sections 2.5--2.6, 3.4 and 5.3.
The completion is the fixed-gauge completion of `BoundaryMetricCompletionModels`, not
Yuan--Zhang's boundary topology: their adelic line bundles and positivity notions are not
claimed here.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicCompletionOperations

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.BoundaryMetricCompletionModels
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics
open MathlibExt.AlgebraicGeometry.AdelicCompletionOperations

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  (L M : X.left.Modules) (B : EffectiveBoundary A X)

/-- Native tensor fibres retain every original algebraic local-section germ. -/
public def_wanted allPlaceTensor (hL : IsLineBundle L) (hM : IsLineBundle M) :
    AllPlaceTensor (A := A) (X := X) (L := L) (M := M)

/-- Tensor model refinements produce a class in the same boundary completion. -/
public def_wanted tensor (F : AllPlaceTensor (A := A) (X := X) (L := L) (M := M))
    (m : FixedGaugeAdelicMetric (L := L) B) (n : FixedGaugeAdelicMetric (L := M) B) :
    TensorResult B F m n

/-- Power norms and rational model denominators are retained on the same quotient. -/
public def_wanted power (m : FixedGaugeAdelicMetric (L := L) B) (r : ℕ)
    (F : AllPlacePower (A := A) (X := X) (L := L) r) : PowerResult B m r F

/-- Boundary domination preserves Cauchy convergence under the actual scheme pullback. -/
public def_wanted pullback {Y : Over (Spec (.of K))} (f : Y ⟶ X)
    (C : EffectiveBoundary A Y) (H : BoundaryDominated B f C)
    (m : FixedGaugeAdelicMetric (L := L) B) (F : AllPlacePullback (A := A) (L := L) f) :
    PullbackResult B f C m F

end WantedExt.AlgebraicGeometry.AdelicCompletionOperations

namespace WantedExt.AlgebraicGeometry.CompletedAdelicPointHeights

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.BoundaryMetricCompletionModels
open MathlibExt.AlgebraicGeometry.MeasuredLinePointHeights
open MathlibExt.AlgebraicGeometry.CompletedAdelicPointHeights

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {L : X.left.Modules} (B : EffectiveBoundary A X) (m : BoundaryMetricCompletion (L := L) B)
  {x : BasePoint (K := K) ⟶ X} (F : PointFrame A X L x)

end WantedExt.AlgebraicGeometry.CompletedAdelicPointHeights
