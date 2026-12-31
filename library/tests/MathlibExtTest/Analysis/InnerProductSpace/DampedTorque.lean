/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.DampedTorque

/-! # Zero modes and a cluster of parallel torque axes -/

open scoped RealInnerProductSpace

namespace DampedTorque

example (l : ℝ) (hl : 0 < l) (x : V) (j : Fin 3) :
    let U := EuclideanSpace.basisFun (Fin 3) ℝ
    ⟪U j, err (0 : V →ₗ[ℝ] E 2) l x⟫ = ⟪U j, x⟫ := by
  let T : V →ₗ[ℝ] E 2 := 0
  let U := EuclideanSpace.basisFun (Fin 3) ℝ
  have hU (i : Fin 3) : LinearMap.adjoint T (T (U i)) = T.singularValues i.val ^ 2 • U i := by
    simp [T, LinearMap.singularValues_zero]
  exact (((shift_unit_and_modal_gains_general T l hl).2 U hU x).2.2 j
    (by simp [T, LinearMap.singularValues_zero])).1

example (t : Fin 3 → V) (ht : ∀ i, ‖t i‖ = 1) :
    IsUnit (shift (Matrix.toEuclideanLin (Matrix.of fun i j => 1 * t i j)) 1) :=
  (shift_unit_and_modal_gains t 1 1 le_rfl zero_lt_one ht zero_lt_one).1

example {m : ℕ} (T : V →ₗ[ℝ] E m) (U : OrthonormalBasis (Fin 3) ℝ V)
    (hU : ∀ i, LinearMap.adjoint T (T (U i)) = T.singularValues i.val ^ 2 • U i)
    (j : Fin 3) (hj : T.singularValues j.val = 1) : ‖rate T 1 (U j)‖ ^ 2 = 1 / 4 := by
  rw [((shift_unit_and_modal_gains_general T 1 zero_lt_one).2 U hU (U j)).2.1,
    Finset.sum_eq_single j]
  · norm_num [hj]
  · intro i _ hij
    simp [U.inner_eq_zero hij]
  · simp

-- Three identical orthogonal pairs have zero projection deficit along the gimbal axis.
example {a b : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) (l : ℝ) (hl : 0 < l) :
    let T := torque (fun _ : Fin 3 => a) (fun _ => b) 1
    ¬ ∀ x, ‖rate T l x‖ ≤ 2 * ‖x‖ ∧ ‖err T l x‖ ≤ (1 / 2) * ‖x‖ := by
  let g := fun _ : Fin 3 => a
  let h := fun _ : Fin 3 => b
  have H := deficit_and_simultaneous_bounds g h 1 l le_rfl zero_lt_one
    (fun _ => ⟨ha, hb, hab⟩) hl
  have hzero : deficit g h 1 a = 0 := by
    simp [deficit, g, h, ha, hab]
  have hd : (torque g h 1).singularValues 2 ^ 2 = 0 :=
    le_antisymm (H.1.2 ⟨a, ha, hzero⟩) (sq_nonneg _)
  exact (H.2.2.2.2 hd).2 2 (1 / 2) (by norm_num) (by norm_num) (by norm_num)

end DampedTorque
