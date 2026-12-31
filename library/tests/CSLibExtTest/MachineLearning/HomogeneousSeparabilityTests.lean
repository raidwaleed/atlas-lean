/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.HomogeneousSeparability

/-!
# Tests for homogeneous linear separability

* Cover's count: $C(3, 2) = 6$, $C(4, 2) = 8$ and $C(4, 3) = 14$.
* A point repeated with both labels makes the labelling not separable.
* A single nonzero point has two separable labellings, from the recursion of the counts with the
  empty family, whose only labelling is separable.

The examples assume a real inner product space and, for the last one, a nonzero point; every other
hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.HomogeneousSeparabilityTests

open Cslib.MachineLearning.LinearThreshold
open scoped InnerProductSpace

/-- For Cover's count $C(N, d) = 2 \sum_{k < d} \binom{N - 1}{k}$: $C(3, 2) = 6$, $C(4, 2) = 8$ and
$C(4, 3) = 14$. -/
example : coverCount 3 2 = 6 ∧ coverCount 4 2 = 8 ∧ coverCount 4 3 = 14 := by decide

/-- In a real inner product space, a point taken twice, once with each label, is not homogeneously
linearly separable. -/
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : V) :
    ¬ IsSeparable ![v, v] ![true, false] := by
  rintro ⟨w, hw⟩
  have h0 := hw 0
  have h1 := hw 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

-- The empty family has one labelling, which is separable.
private theorem separableCount_empty {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x : Fin 0 → V) : separableCount x = 1 := by
  have : DecidablePred (IsSeparable x) := fun s ↦ isTrue ⟨0, fun j ↦ j.elim0⟩
  rw [separableCount_eq_sum]
  simp only [show ∀ s, IsSeparable x s from fun s ↦ ⟨0, fun j ↦ j.elim0⟩, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    pow_zero, smul_eq_mul, mul_one]

/-- In a real inner product space, a single nonzero point has two homogeneously linearly separable
labellings. -/
example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {v : V} (hv : v ≠ 0) :
    separableCount (Fin.snoc (fun j : Fin 0 ↦ j.elim0) v : Fin 1 → V) = 2 := by
  rw [separableCount_snoc hv, separableCount_empty, separableCount_empty]

end CSLibExtTest.MachineLearning.HomogeneousSeparabilityTests
