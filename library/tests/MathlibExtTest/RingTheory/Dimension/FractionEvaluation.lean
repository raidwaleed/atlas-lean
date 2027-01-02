/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.Dimension.FractionEvaluation

import Mathlib.Tactic.NormNum

/-!
# Tests for the kernel of evaluation at a fraction
-/

public section

open Algebra Polynomial FractionEvaluation

-- Evaluation at a nonintegral rational kills `2X - 1` in the adjoined subalgebra.
example :
    let y := (1 / 2 : ℚ)
    let J := RingHom.ker (RingHomClass.toRingHom (aeval (R := ℤ) (y : ℤ[y])))
    2 * X - 1 ∈ J ∧ J.IsPrime ∧ J.height = 1 := by
  intro y J
  refine ⟨?_, kernel_prime_height ℤ y⟩
  change aeval (y : ℤ[y]) (2 * X - 1 : ℤ[X]) = 0
  rw [← Algebra.adjoin_aeval_self]
  apply Subtype.ext
  change aeval y (2 * X - 1 : ℤ[X]) = (0 : ℚ)
  norm_num [y, map_ofNat]

-- A field is its own fraction field, and zero is allowed.
example :
    (RingHom.ker (RingHomClass.toRingHom (aeval (R := ℚ) ((0 : ℚ) : ℚ[(0 : ℚ)])))).height = 1 :=
  (kernel_prime_height ℚ (0 : ℚ)).2
