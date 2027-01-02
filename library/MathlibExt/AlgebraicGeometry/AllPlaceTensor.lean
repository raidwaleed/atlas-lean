/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.FibrePowers
import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism
import MathlibExt.AlgebraicGeometry.DivisorPullbackTensors
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.LineTensorFibre

/-!
# Tensor products of completed fibres of line bundles at all places

Let `X` be a scheme over a field `K` with a family of places and let `L` and `M` be line bundles on
`X`. At every point over every place, `allPlaceTensor` is the isomorphism from the tensor product of
the completed fibres of `L` and `M` to the completed fibre of `L ⊗ M` which sends the tensor product
of the values of local sections `s` and `t` to the value of `s ⊗ t`.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicCompletionOperations

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
open MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics (placeSection)
open MathlibExt.AlgebraicGeometry.ValuedLineFibres (evaluateSection)
open MetrizedLineOperations (lineFibreIso lineTensorFibre)

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K))) (L M : X.left.Modules)

/-- Native tensor fibres retain every original algebraic local-section germ. -/
public def allPlaceTensor (hL : IsLineBundle L) (hM : IsLineBundle M) :
    AllPlaceTensor (A := A) (X := X) (L := L) (M := M) := by
  let c (v : A.places) := (nativePullbackTensor (placeProjection A X v)).comparison L M
  let F (v : A.places) := lineFibreIso (A.completion v) (placeScheme A X v) _ _ (c v)
  let T (v : A.places) := lineTensorFibre (A.completion v) (placeScheme A X v)
    (placeLine A X L v) (placeLine A X M v) (hL.pullback _) (hM.pullback _)
  refine ⟨fun v p ↦ ((T v).map p).trans ((F v).map p).symm, fun U s t v p hp ↦ ?_⟩
  refine (LinearEquiv.symm_apply_eq _).2 (((T v).section_normalized _ _ _ p hp).trans (Eq.trans
    (congrArg (fun z ↦ evaluateSection _ _ _ z p hp) ?_) ((F v).section_normalized _ _ p hp).symm))
  unfold placeSection
  rw [localPullbackSection_eq, localPullbackSection_eq, localPullbackSection_eq]
  exact ((nativePullbackTensor (placeProjection A X v)).local_normalization L M U _ le_rfl s t).symm

end WantedExt.AlgebraicGeometry.AdelicCompletionOperations
