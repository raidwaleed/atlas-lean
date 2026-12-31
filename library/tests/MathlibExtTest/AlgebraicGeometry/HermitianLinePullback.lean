/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.HermitianLinePullback

/-! # Tests for the normalized Hermitian pullback -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry
open ArithmeticModelHermitianMetrics HermitianModelRestrictions MetrizedLineOperationModels
open ValuedLineFibres GenericSectionMaps
open WantedExt.AlgebraicGeometry.HermitianModels
open scoped TensorProduct

variable {Y Z : Scheme.{0}} (f : Y ⟶ Z) {L : Z.Modules} (H : HermitianLine L)

-- Follow an arbitrary completed scalar through both fibre comparisons, not just the unit.
example (p : Point ℂ (complexScheme Y)) (a : CompletedResidue ℂ (complexScheme Y) p)
    (v : Fibre ℂ (complexScheme Z) (complexLine L) (mapPoint ℂ _ (complexMap f) p)) :
    let P := hermitianPullback f H
    letI : Algebra (CompletedResidue ℂ (complexScheme Z) (mapPoint ℂ _ (complexMap f) p))
        (CompletedResidue ℂ (complexScheme Y) p) := (P.fibre.embedding p).toAlgebra
    (P.hermitian.metric.fibreNorm p).norm (P.lineFibre.map p (P.fibre.comparison p (a ⊗ₜ v))) =
      ‖a‖ * (H.metric.fibreNorm (mapPoint ℂ _ (complexMap f) p)).norm v := by
  let P := hermitianPullback f H
  exact (P.normalized p _).trans (P.pullback.normalized p a v)

-- A section pulled back along the complexified scheme map has its original norm.
example (U : (complexScheme Z).left.Opens) (s : Γ(complexLine L, U))
    (p : Point ℂ (complexScheme Y)) (hp : (complexMap f).left p.schemePoint ∈ U) :
    let P := hermitianPullback f H
    let g := (complexMap f).left
    let t := localPullbackSection g (complexLine L) U (g ⁻¹ᵁ U) (by rfl) s
    (P.hermitian.metric.fibreNorm p).norm (evaluateSection ℂ _ _
      ((complexPullbackLine f L).hom.app (g ⁻¹ᵁ U) t) p hp) =
      (H.metric.fibreNorm (mapPoint ℂ _ (complexMap f) p)).norm
        (evaluateSection ℂ _ _ s (mapPoint ℂ _ (complexMap f) p) hp) := by
  let P := hermitianPullback f H
  let g := (complexMap f).left
  let t := localPullbackSection g (complexLine L) U (g ⁻¹ᵁ U) (by rfl) s
  refine (congrArg (P.hermitian.metric.fibreNorm p).norm
    (P.lineFibre.section_normalized (g ⁻¹ᵁ U) t p hp).symm).trans ?_
  refine (P.normalized p _).trans ?_
  refine (congrArg (P.pullback.metric.fibreNorm p).norm
    (P.fibre.section_normalized U s p hp).symm).trans ?_
  let v := evaluateSection ℂ _ _ s (mapPoint ℂ _ (complexMap f) p) hp
  refine (P.pullback.normalized p (1 : CompletedResidue ℂ (complexScheme Y) p) v).trans ?_
  exact (congrArg (fun x : ℝ ↦ x * (H.metric.fibreNorm _).norm v)
    (norm_one : ‖(1 : CompletedResidue ℂ (complexScheme Y) p)‖ = 1)).trans (one_mul _)

section Compactification

open MathlibExt.AlgebraicGeometry.AdelicArithmeticModelFrames
open MathlibExt.AlgebraicGeometry.CompactificationMetricExtensions
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open WantedExt.AlgebraicGeometry.RationalAdelicModelOperations

-- Test the restricted norm against the supplied metric, not just the one in the witness.
example {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
    (L : X.left.Modules) (M : ArithmeticModel A X L)
    (P : PlacewiseMetrizedLineModels.MetrizedLine A M.compactification (compactLine M))
    (v : A.places) (p : Point (A.completion v) (placeScheme A X v))
    (a : CompletedResidue (A.completion v) (placeScheme A X v) p)
    (z : PlacewiseMetrizedLineModels.Fibre P v (mapPoint _ _ (placeOpen M v) p)) :
    let R := compactificationRestriction A X L M P
    let E := R.2.val
    letI := ((E.fibre v).embedding p).toAlgebra
    PlacewiseMetrizedLineModels.norm R.1 v p
        ((E.lineFibre v).map p ((E.fibre v).comparison p (a ⊗ₜ z))) =
      ‖a‖ * PlacewiseMetrizedLineModels.norm P v (mapPoint _ _ (placeOpen M v) p) z := by
  let R := compactificationRestriction A X L M P
  let E := R.2.val
  refine (E.norm_normalized v p _).trans (((E.pullback v).normalized p a z).trans ?_)
  exact congrArg (fun Q : PlacewiseMetrizedLineModels.MetrizedLine A M.compactification
    (compactLine M) ↦ ‖a‖ * PlacewiseMetrizedLineModels.norm Q v (mapPoint _ _ (placeOpen M v) p) z)
    R.2.property

end Compactification
