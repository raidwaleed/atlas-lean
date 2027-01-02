/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostFrame

open AlmostFrame
open scoped InnerProductSpace

-- When both errors vanish, the combination is exactly the prescribed vector.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (E : Submodule ℝ H) (k : ℕ) (hd : Module.finrank ℝ E = k) (hk : 1 ≤ k)
    (v : Fin k → H) (hv : ∀ i, v i ∈ E) (ho : Orthonormal ℝ v)
    (u : H) (hu : u ∈ E) (h1 : ‖u‖ = 1) :
    ∃ a : Fin k → ℝ, ∑ i, a i ^ 2 = 1 ∧ u = ∑ i, a i • v i := by
  obtain ⟨a, ha, h⟩ := unit_coefficient_approximation E k hd hk v 0 0 le_rfl le_rfl
    (fun i => by simp [(E.starProjection_eq_self_iff).mpr (hv i)])
    (fun i j => by simp [orthonormal_iff_ite.mp ho i j]) u hu h1
  exact ⟨a, ha, by simpa [sub_eq_zero] using h⟩

-- The zero column is allowed at Gram error one, although the projected map is singular.
example : ∃ a : Fin 1 → ℝ, ∑ i, a i ^ 2 = 1 ∧
    ‖(1 : ℝ) - ∑ i, a i • (0 : ℝ)‖ ≤ 9 := by
  have h := unit_coefficient_approximation (⊤ : Submodule ℝ ℝ) 1 (by simp) le_rfl
    (fun _ => 0) 0 1 le_rfl zero_le_one (by simp) (by simp) 1 (by simp) norm_one
  simpa using h

-- No combination of a single vector can get within distance less than one of every unit
-- vector in a real plane.
example (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    ∃ u, ‖u‖ = 1 ∧ ⟪u, v 0⟫_ℝ = 0 ∧ ∀ a : Fin 1 → ℝ, 1 ≤ ‖u - ∑ i, a i • v i‖ := by
  obtain ⟨u, _, hu, ho, h⟩ := exists_unit_orthogonal_of_lt_finrank ⊤ 1 (by simp) v
  exact ⟨u, hu, ho 0, h⟩
