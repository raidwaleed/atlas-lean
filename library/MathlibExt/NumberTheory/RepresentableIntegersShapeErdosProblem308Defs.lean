/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat

/-!
# Integers representable by sums of distinct unit fractions
-/

@[expose] public section

namespace MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308Wanted

open Filter

/-- The positive integers that are sums of distinct unit fractions with denominators in
`{1, …, N}`. -/
def representableIntegers (N : ℕ) : Set ℕ :=
  {m | 0 < m ∧ ∃ S ⊆ Finset.Icc 1 N, ∑ n ∈ S, (1 : ℚ) / n = m}

/-- Erdős Problem 308, second question: for all large `N` the representable positive integers
form an initial segment `{1, …, m}`. -/
def representableIntegersInitialSegment : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, representableIntegers N = Set.Icc 1 m

end MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308Wanted
