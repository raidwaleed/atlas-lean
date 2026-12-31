/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.LocalSquareVanishing

open MeasureTheory LocalSquareVanishing
open MathlibExt.MeasureTheory.Function.LocalLpMembership

variable {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1)))

-- Changing the zero function to one at the center preserves vanishing to every order.
example : VanishesToInfiniteOrder (({x} : Set _).indicator (fun _ => (1 : ℂ))) x := by
  have heq : (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume]
      ({x} : Set _).indicator (fun _ => (1 : ℂ)) := by
    filter_upwards [volume.ae_ne x] with y hy
    simp [hy]
  have hf : MemLpLoc (0 : EuclideanSpace ℝ (Fin (n + 1)) → ℂ) 2 Set.univ volume :=
    fun _ _ _ => MemLp.zero
  apply (vanishesToInfiniteOrder_congr heq).mp
  apply (vanishesToInfiniteOrder_iff hf).mpr
  refine ⟨fun _ => ?_, fun k _ => ⟨1, zero_lt_one, fun r hr => ?_⟩⟩
  · simp
  · simpa using pow_nonneg hr.1.le k
