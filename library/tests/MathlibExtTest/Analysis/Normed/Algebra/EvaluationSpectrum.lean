/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Algebra.EvaluationSpectrum

/-!
# Tests for kernels of Berkovich points
-/

open EvaluationSpectrum

/-- On a complete non-Archimedean field, the norm itself has zero kernel. -/
example (k : Type*) [NormedField k] [CompleteSpace k] [IsUltrametricDist k] :
    ∃ P : Ideal k, P.IsPrime ∧ P = ⊥ := by
  let v : points k k := ⟨norm, norm_zero, norm_one, fun x ↦ ⟨norm_nonneg x, le_rfl⟩,
    fun x y ↦ ⟨IsUltrametricDist.norm_add_le_max x y, norm_mul x y⟩, fun _ ↦ rfl⟩
  obtain ⟨P, hp, h⟩ := exists_prime_kernel_of_banach v
  exact ⟨P, hp, Ideal.ext fun x ↦ (h x).trans (norm_eq_zero.trans Ideal.mem_bot.symm)⟩

/-- The norm of the first coordinate on `k × k` gives a point that kills `(0, 1)` but
not `(1, 0)`, for any ultrametric normed field `k`. -/
example (k : Type*) [NormedField k] [IsUltrametricDist k] :
    ∃ P : Ideal (k × k), P.IsPrime ∧ (0, 1) ∈ P ∧ (1, 0) ∉ P := by
  let v : points k (k × k) :=
    ⟨fun x ↦ ‖x.1‖, norm_zero, norm_one, fun x ↦ ⟨norm_nonneg _, norm_fst_le x⟩,
      fun x y ↦ ⟨IsUltrametricDist.norm_add_le_max x.1 y.1, norm_mul _ _⟩, fun _ ↦ rfl⟩
  obtain ⟨P, hp, h⟩ := exists_prime_kernel v
  exact ⟨P, hp, (h _).mpr norm_zero, fun hx ↦ one_ne_zero (norm_one.symm.trans ((h _).mp hx))⟩
