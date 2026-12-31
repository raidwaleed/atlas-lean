/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.ClassicalMechanics.RigidBody.RotorCluster
import Mathlib.Tactic.NormNum

/-!
# Tests for a fixed rotor frame

The three identical frames point along the coordinate axes in right-handed order.
-/

open RotorCluster
open scoped Matrix

/-- All three gimbal axes point along the first coordinate. -/
private noncomputable def g : Fin 3 → Fin 3 → ℝ := fun _ => ![1, 0, 0]

/-- All three spin axes point along the second coordinate. -/
private noncomputable def h : Fin 3 → Fin 3 → ℝ := fun _ => ![0, 1, 0]

private lemma axes : ∀ i, g i ⬝ᵥ g i = 1 ∧ h i ⬝ᵥ h i = 1 ∧ g i ⬝ᵥ h i = 0 := by
  intro i
  norm_num [g, h, dotProduct, Fin.sum_univ_three]

-- The sign of the torque axis is not visible in a squared norm.
example : jac 2 g h 2 0 = 2 := by
  norm_num [jac, g, h, cross_apply]

-- Three unit torque projections at scale two give 12, not the squared sup norm 4.
example : ‖WithLp.toLp 2 ((jac 2 g h)ᵀ *ᵥ ![0, 0, 1])‖ ^ 2 = 12 := by
  have hu : (![0, 0, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
    norm_num [dotProduct, Fin.sum_univ_three]
  rw [← (deficit_eq_norm_sq_of_cluster 2 g h _ le_rfl (by norm_num) hu axes).2]
  norm_num [projection, g, h, dotProduct, Fin.sum_univ_three]

-- On the gimbal axis the radicand vanishes.
example : ‖WithLp.toLp 2 ((jac 2 g h)ᵀ *ᵥ g 0)‖ ^ 2 = 0 := by
  rw [← (deficit_eq_norm_sq 2 g h _ (axes 0).1 axes).2]
  norm_num [projection, g, h, dotProduct, Fin.sum_univ_three]
