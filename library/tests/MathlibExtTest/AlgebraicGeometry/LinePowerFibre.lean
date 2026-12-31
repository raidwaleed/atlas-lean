/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.LinePowerFibre
import MathlibExt.AlgebraicGeometry.LineTensorFibre

/-! # Tests for tensor powers on the completed fibres of a line bundle -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (power)
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open WantedExt.AlgebraicGeometry.MetrizedLineOperations

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [NormedField K] {X : Over (Spec (.of K))} {L : X.left.Modules}
  (hL : IsLineBundle L) (p : Point K X)

-- With exponent zero the map is constant.
example (z : Fibre K X L p) :
    (linePowerFibre K X L hL 0).map p z = (linePowerFibre K X L hL 0).map p 0 := by
  simpa only [zero_smul, pow_zero, one_smul] using
    ((linePowerFibre K X L hL 0).homogeneous p 0 z).symm

-- With a positive exponent exactly the zero vector has image zero.
example {n : ℕ} (hn : 0 < n) (z : Fibre K X L p) :
    (linePowerFibre K X L hL n).map p z = 0 ↔ z = 0 := by
  refine ⟨not_imp_not.1 ((linePowerFibre K X L hL n).nonzero hn p z), ?_⟩
  rintro rfl
  simpa only [zero_smul, zero_pow hn.ne'] using (linePowerFibre K X L hL n).homogeneous p 0 0

-- The power with exponent `n + 1` is the tensor product of the power with exponent `n` and the
-- vector, for the comparison of the completed fibres of a tensor product.
example (n : ℕ) (U : X.left.Opens) (s : Γ(L, U)) (hp : p.schemePoint ∈ U) :
    (lineTensorFibre K X (power L n) L (hL.power n) hL).map p
      ((linePowerFibre K X L hL n).map p (evaluateSection K X L s p hp) ⊗ₜ
        evaluateSection K X L s p hp) =
      (linePowerFibre K X L hL (n + 1)).map p (evaluateSection K X L s p hp) := by
  rw [(linePowerFibre K X L hL n).section_normalized,
    (linePowerFibre K X L hL (n + 1)).section_normalized]
  exact (lineTensorFibre K X (power L n) L (hL.power n) hL).section_normalized U _ s p hp
