/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RibosomeFlowRingOptimalDensity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for the optimal total density of the ribosome flow model on a ring

Throughout: the ring has two sites.

* For the rates `1` and `1`, every solution in the unit square with the total occupancy `1`
  converges to `(1 / 2, 1 / 2)`.
* If both rates are `0`, then `(1, 0)` and `(0, 1)` are two equilibria with the total occupancy `1`.
  So the hypothesis that the rates are positive cannot be dropped.
-/

open Biology.RibosomeFlowRing Filter Set Topology

example {x : ℝ → Fin 2 → ℝ} (hx : IsIntegralCurveOn x (fun _ => vectorField fun _ => 1) (Ici 0))
    (hc : ∀ t ≥ 0, x t ∈ Icc 0 1) (h0 : x 0 0 + x 0 1 = 1) :
    Tendsto x atTop (𝓝 fun _ => 1 / 2) := by
  obtain ⟨e, R, h, -⟩ := optimal_total_density 2 le_rfl (fun _ => 1) fun _ => one_pos
  obtain ⟨-, -, -, huniq, -, hlim⟩ := h 1 (by norm_num)
  have h1 : (fun _ => 1 / 2 : Fin 2 → ℝ) = e 1 := by
    refine huniq _ ⟨fun _ => ?_, fun _ => ?_⟩ ?_ ?_
    · norm_num
    · norm_num
    · norm_num
    · funext i
      simp [vectorField, flux]
  rw [h1]
  exact (hlim x hx hc (by rw [Fin.sum_univ_two]; exact h0)).2

example : ¬ ∃ e : Fin 2 → ℝ, ∀ y ∈ Icc (0 : Fin 2 → ℝ) 1, (∑ i, y i) = 1 →
    vectorField (fun _ => 0) y = 0 → y = e := by
  rintro ⟨e, he⟩
  have h0 : ∀ y : Fin 2 → ℝ, vectorField (fun _ => 0) y = 0 := fun y => by
    funext i
    simp [vectorField, flux]
  have h1 := he ![1, 0] ⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp⟩
    (by simp) (h0 _)
  have h2 := he ![0, 1] ⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp⟩
    (by simp) (h0 _)
  have h3 := congrFun (h1.trans h2.symm) 0
  simp at h3
