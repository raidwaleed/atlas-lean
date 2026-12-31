/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AllPlacePower
import MathlibExt.AlgebraicGeometry.AllPlaceTensor
import MathlibExt.AlgebraicGeometry.LineBundleTensor

/-! # Tests for tensor products of completed fibres at all places -/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (power)
open MathlibExt.AlgebraicGeometry.ValuedLineFibres (CompletedResidue Point evaluateSection)
open WantedExt.AlgebraicGeometry.AdelicCompletionOperations (allPlaceTensor)
open WantedExt.AlgebraicGeometry.RationalAdelicModelOperations (allPlacePower)

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  {L M : X.left.Modules} (hL : IsLineBundle L) (hM : IsLineBundle M) (v : A.places)
  (p : Point (A.completion v) (placeScheme A X v)) (U : X.left.Opens) (s : Γ(L, U))
  (hp : placeProjection A X v p.schemePoint ∈ U)

-- Scalars of the two factors multiply.
example (t : Γ(M, U)) (a b : CompletedResidue (A.completion v) (placeScheme A X v) p) :
    (allPlaceTensor A X L M hL hM).map v p
      ((a • evaluateSection _ _ _ (placeSection U s v) p hp) ⊗ₜ
        (b • evaluateSection _ _ _ (placeSection U t v) p hp)) =
      (a * b) • evaluateSection _ _ _ (placeSection U (tensorSectionAt L M U s t) v) p hp := by
  rw [TensorProduct.smul_tmul_smul, map_smul, (allPlaceTensor A X L M hL hM).normalized]

-- The tensor product of the power with exponent `n` and the value of a section is the power with
-- exponent `n + 1`.
example (n : ℕ) :
    (allPlaceTensor A X (power L n) L (hL.power n) hL).map v p
      ((allPlacePower A X L hL n).map v p (evaluateSection _ _ _ (placeSection U s v) p hp) ⊗ₜ
        evaluateSection _ _ _ (placeSection U s v) p hp) =
      (allPlacePower A X L hL (n + 1)).map v p
        (evaluateSection _ _ _ (placeSection U s v) p hp) := by
  rw [(allPlacePower A X L hL n).section_normalized,
    (allPlacePower A X L hL (n + 1)).section_normalized]
  exact (allPlaceTensor A X (power L n) L (hL.power n) hL).normalized U _ s v p hp
