/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.NodeSubsets

open MathlibExt Polynomial

variable {K : Type*} [Field K]

-- With a single node, the only order is zero.
example (x : K) (y : K → K) : interpolationNumeratorSum {x} y 0 = C (y x) := by
  simpa using (numerator_subset_divisors_nonzero 0 0 {x} y (by simp) le_rfl).2 rfl

-- At the highest order the empty denominator subset contributes one.
example (l : ℕ) (s : Finset K) (y : K → K) (hs : s.card = l + 1) (x : K) (hx : x ∈ s) :
    (interpolationNumeratorSum s y l).eval x = y x := by
  simpa [Finset.powersetCard_zero] using
    node_subset_interpolation_identity l l s y hs le_rfl x hx

-- A zero datum forces the numerator to vanish even at an intermediate order.
example (s : Finset K) (y : K → K) (hs : s.card = 3) (x : K) (hx : x ∈ s) (hy : y x = 0) :
    (interpolationNumeratorSum s y 1).eval x = 0 := by
  simpa only [hy, zero_mul] using
    node_subset_interpolation_identity 2 1 s y hs (by decide) x hx
