/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.SimultaneousLloyd
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

open SimultaneousLloyd Cslib.MachineLearning.KMeans

-- Both new centers are three. Both labels switch, using the same old assignment.
example : step (fun _ : Fin 2 => 3) id ![11, -4] = (![1, 0], fun _ => 3) := by
  let x : Fin 2 → ℝ := fun _ => 3
  let c : Fin 2 → ℝ := ![11, -4]
  have hc : (step x id c).2 = fun _ => 3 := by
    funext j
    have hs : (Finset.univ.filter fun i : Fin 2 => i = j) = {j} := by ext; simp
    simp [step, hs, centroid, x]
  refine Prod.ext ?_ hc
  have h (i : Fin 2) : (step x id c).1 i = 1 - i :=
    (step_nearest_and_ties x id c).2.1 i (by rw [hc])
  exact funext (Fin.forall_fin_two.mpr ⟨h 0, h 1⟩)

-- The empty cluster keeps its nonzero center, then gains the point at two.
example : step ![0, 2] (fun _ => 0) ![10, 2] = (![0, 1], ![1, 2]) := by
  apply Prod.ext <;> apply funext <;> rw [Fin.forall_fin_two]
  all_goals norm_num [step, centroid, Fin.sum_univ_two]

-- With no samples even the two arbitrary incoming centers are preserved.
example (x : Empty → ℝ) (a : Empty → Fin 2) (c : Fin 2 → ℝ) : step x a c = (a, c) :=
  (step_nearest_and_ties x a c).2.2.2.2 inferInstance
