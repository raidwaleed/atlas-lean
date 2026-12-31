/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels
import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.FibrePowers

/-!
# Tensor powers on the completed fibres of a line bundle

Let `L` be a line bundle on a scheme over a normed field and let `n` be a natural number. At every
valued point, `linePowerFibre` is the map from the completed fibre of `L` to that of `L ^ ⊗ n`
which sends the value of a local section `s` to the value of `s ^ ⊗ n`. It is homogeneous of degree
`n` over the completed residue field, and nonzero vectors have nonzero images.

## References

* [X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*
  (arXiv:2105.13587v9, §§2.1–2.2, 4.1–4.3 and A.5)][yuanZhangAdelicV9] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

variable (K : Type) [NormedField K] (X : Over (Spec (.of K))) (L : X.left.Modules)

/-- Every line power retains actual local sections and completed-field scalar powers. -/
public def linePowerFibre (hL : IsLineBundle L) (n : ℕ) :
    MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels.PowerFibre K X L n where
  map p := (HomogeneousMap.tensorPow L n).fibre p hL
  homogeneous p a z := fibre_smul p _ hL a z
  section_normalized _ s p hp := fibre_evaluateSection p _ hL s hp
  nonzero _ p _ hz := fibre_ne_zero p _ hL hz

end WantedExt.AlgebraicGeometry.MetrizedLineOperations
