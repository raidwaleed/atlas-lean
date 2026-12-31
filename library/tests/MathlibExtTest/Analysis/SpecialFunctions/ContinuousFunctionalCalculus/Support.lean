/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Support
import MathlibExt.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.OrderSupport
import MathlibExt.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ProductSquare

/-! # Tests for C-star sandwich approximations -/

open scoped CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

example (n : ℕ) : CFC.leftSquareInverseSequence (0 : A) n = 0 := by
  simp [CFC.leftSquareInverseSequence]

example (b : A) (n : ℕ) : CFC.orderSandwichSequence 0 b n = 0 := by
  simp [CFC.orderSandwichSequence]

example (a : A) : star (CFC.scalarRootSandwichWitness (A := A) 0) * a *
    CFC.scalarRootSandwichWitness 0 = 0 := by
  simpa using CFC.scalarRootSandwichWitness_eq a 0 le_rfl

example (a : A) (ha : 0 ≤ a) (n : ℕ) :
    ‖star (CFC.inverseSqrtSequence a n) * a ^ 2 * CFC.inverseSqrtSequence a n - a‖ ≤
      1 / ((n : ℝ) + 1) :=
  CFC.norm_inverseSqrtSequence_sandwich_sq_sub_le a ha n
