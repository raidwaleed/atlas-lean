/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductOverlapStrictness
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {X : Type*} [Fintype X] (p q : Bool → X → ℝ)
    (hp : ∀ i x, 0 < p i x) (hq : ∀ i x, 0 < q i x)
    (sp : ∀ i, (∑ x, p i x) = 1) (sq : ∀ i, (∑ x, q i x) = 1)
    (d₁ : p true ≠ q true) (d₂ : p false ≠ q false) :
    (∏ i, ∑ x, min (p i x) (q i x)) <
      ∑ x : Bool → X, min (∏ i, p i (x i)) (∏ i, q i (x i)) := by
  have h := product_overlap_strictness p q hp hq sp sq
  exact h.1.lt_of_ne (fun eq => Bool.noConfusion (h.2.mp eq true false d₁ d₂))

open MeasureTheory

-- Infinitely many coordinates over one finite alphabet, with the overlap written as in the finite
-- theorem.
example {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : ℕ → Measure X) [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsProbabilityMeasure (q n)] :
    ∏' n, ∑ x, min (p n {x}) (q n {x}) ≤
      (Measure.infinitePi p ⊓ Measure.infinitePi q) Set.univ := by
  simpa only [common_mass_eq_sum_min] using countable_product_overlap p q
