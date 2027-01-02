/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.CompletionPowers

/-!
# Tensor powers of fixed-gauge adelic metrics

Let `L` be a line bundle on a scheme `X` over a field with an adelic structure, and let `m` be a
metric on `L` in the fixed-gauge completion of rational model metrics. Then `power` gives a metric
on `L ^ ⊗ r` in the same completion for which, at every point over every place, the norm of the
`r`-th tensor power of a vector `z` is the `r`-th power of the norm of `z`.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicCompletionOperations

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicCompletionOperations
open MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
open MathlibExt.AlgebraicGeometry.BoundaryMetricCompletionModels
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K))) (L : X.left.Modules)
  (B : EffectiveBoundary A X)

/-- Power norms and rational model denominators are retained on the same quotient. -/
public def power (m : FixedGaugeAdelicMetric (L := L) B) (r : ℕ)
    (F : AllPlacePower (A := A) (X := X) (L := L) r) : PowerResult B m r F where
  metric := ⟨(sequencePower m.2.choose r).class, sequencePower m.2.choose r, rfl⟩
  normalized v p z := by rw [fibreNorm_sequencePower_map, m.2.choose_spec]

end WantedExt.AlgebraicGeometry.AdelicCompletionOperations
