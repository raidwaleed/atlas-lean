/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.RandomnessExtraction.DistanceToUniform

/-!
# Test for the bound of the distance to uniform by the collision probability

* For the point mass at `true` in `Bool` the collision probability is `1`, and item 2 says that the
  distance to the uniform law is at most `1 / 2`.
-/

open Cslib.Crypto.RandomnessExtraction
open MathlibExt.Probability.TotalVariationDistance

private theorem collision_pure : collisionProbability (PMF.pure true) = 1 := by
  simp [collisionProbability_eq_sum_sq]

example : totalVariationDist (PMF.pure true).toMeasure (PMF.uniformFintype Bool).toMeasure ≤
    1 / 2 := by
  have h := (collisionProbability_distance_to_uniform.{0, 0} (PMF.pure true)).2.1
  rw [collision_pure, Fintype.card_bool] at h
  norm_num at h ⊢
  exact h
