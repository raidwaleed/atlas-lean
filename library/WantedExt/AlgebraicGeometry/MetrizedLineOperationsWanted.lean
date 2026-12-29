/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism
public import MathlibExt.AlgebraicGeometry.CompactificationMetricExtensions
public import MathlibExt.AlgebraicGeometry.MeasuredLinePointHeights

/-!
# Fibre and metric construction requests

Over a normed field, the tensor fibre comparison requires two line bundles, and the power
comparison requires one line bundle and a natural exponent. The pullback comparison takes a
morphism of schemes over the field. The dual and pullback metric requests each take
the corresponding fibre comparison and metrics on the input lines; the dual request also fixes
the representing dual.

Over an adelic field, the power request takes a line bundle on a scheme over the field and
a natural exponent. The restriction request takes a line on such a scheme, an arithmetic
model, and a metric on its compactification line. It asks for a metric on the original line
and an extension whose metric equals the supplied compactification metric.

## References

* [X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*
  (arXiv:2105.13587v9, §§2.1–2.2, 4.1–4.3 and A.5)][yuanZhangAdelicV9] (not read; unverified).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.MetrizedLineOperations

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels

variable (K : Type) [NormedField K] (X : Over (Spec (.of K)))
  (L M : X.left.Modules)

/-- Scalar-extended native fibres retain every original residue-field unit. -/
public def_wanted linePullbackFibre {Y : Over (Spec (.of K))} (f : Y ⟶ X) :
    PullbackFibre K X L f

/-- Every line power retains actual local sections and completed-field scalar powers. -/
public def_wanted linePowerFibre (hL : IsLineBundle L) (n : ℕ) :
    MathlibExt.AlgebraicGeometry.MetrizedFibrePowerModels.PowerFibre K X L n

end WantedExt.AlgebraicGeometry.MetrizedLineOperations

namespace WantedExt.AlgebraicGeometry.MeasuredLinePointHeights

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.MeasuredLinePointHeights
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

end WantedExt.AlgebraicGeometry.MeasuredLinePointHeights

namespace WantedExt.AlgebraicGeometry.RationalAdelicModelOperations

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.AdelicArithmeticModelFrames
open MathlibExt.AlgebraicGeometry.CompactificationMetricExtensions

/-- A supplied full compactification metric restricts by the actual native open and fibre maps. -/
public def_wanted compactificationRestriction {K : Type} [Field K] (A : AdelicField K)
    (X : Over (Spec (.of K))) (L : X.left.Modules) (M : ArithmeticModel A X L)
    (P : MetrizedLine A M.compactification (compactLine M)) :
    Σ N : MetrizedLine A X L,
      {E : Extension M N // E.metric = P}

end WantedExt.AlgebraicGeometry.RationalAdelicModelOperations
