/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.MaxWeightStarHull
import Mathlib.Tactic.NormNum

/-!
# Tests for the maximum-weighted class in the localized star hull

* For the singleton class consisting of the constant function $1$ on a point, with $T(f)=f^2$ at
  that point and radius $1/4$, the weight is $1/4$ and the rescaled class lies in the part of the
  star hull where $T\le1/4$.
* With the same class and radius but $T(f)=-f^2$ at the point, the inclusion still holds. This
  second example asserts only the inclusion.

Every hypothesis is proved.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.MaxWeightStarHullTests

open Set CSLibExt.MachineLearning.GeneralizationBounds

/-- For the class of the constant function $1$ on a point and $T(f) = f^2$, every rescaled
function at radius $1/4$ lies in the star hull with $T$ at most $1/4$, and the rescaled function is
$(1/4) \cdot 1$. -/
example :
    (fun f ↦ ((1 / 4 : ℝ) / max (1 / 4) (f () ^ 2)) • f) '' {fun _ : Unit ↦ (1 : ℝ)} ⊆
      {g ∈ starHull {fun _ : Unit ↦ (1 : ℝ)} (singleton_nonempty _) | g () ^ 2 ≤ 1 / 4} ∧
    ((1 / 4 : ℝ) / max (1 / 4) ((fun _ : Unit ↦ (1 : ℝ)) () ^ 2)) = 1 / 4 := by
  refine ⟨image_maxWeight_subset_starHull (singleton_nonempty _) (T := fun f ↦ f () ^ 2)
    (fun f hf α _ ↦ by simp [mul_pow]) (by norm_num), by norm_num⟩

/-- For $T(f) = -f^2$, which takes negative values, every rescaled function at radius $1/4$ lies
in the star hull with $T$ at most $1/4$. -/
example :
    (fun f ↦ ((1 / 4 : ℝ) / max (1 / 4) (-f () ^ 2)) • f) '' {fun _ : Unit ↦ (1 : ℝ)} ⊆
      {g ∈ starHull {fun _ : Unit ↦ (1 : ℝ)} (singleton_nonempty _) | -g () ^ 2 ≤ 1 / 4} :=
  image_maxWeight_subset_starHull (singleton_nonempty _) (T := fun f ↦ -f () ^ 2)
    (fun f hf α _ ↦ by simp [mul_pow]) (by norm_num)

end CSLibExtTest.MachineLearning.GeneralizationBounds.MaxWeightStarHullTests
