/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FractalUncertainty
import Mathlib.Tactic.Linarith

/-!
# Tests for fractal uncertainty

Apply the power bound to nonempty balls in one dimension with a fixed frequency radius
and a physical radius proportional to the resolution.
-/

open MeasureTheory FourierTransform Metric Set
open MathlibExt.Analysis.FractalUncertaintyWanted.FractalUncertainty

namespace MathlibExtTest.Analysis.FractalUncertainty

local notation "E" => EuclideanSpace ℝ (Fin 1)

private lemma inside_cube {r R : ℝ} (hr : r ≤ R) : closedBall (0 : E) r ⊆ cube (-R) R := by
  intro x hx
  exact mem_univ_pi.mpr fun i ↦ abs_le.mp (by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le x i).trans ((mem_closedBall_zero_iff.mp hx).trans hr))

private lemma physical {h : ℝ} (hh : 0 < h) :
    PorousOnBalls (1 / 8) h 1 (closedBall (0 : E) (h / 8)) := by
  intro y r hr
  have h0 := hh.trans hr.1
  let v := (r / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hv : dist (v + y) y = r / 2 := by
    simp [v, dist_add_self_left, norm_smul, abs_of_pos h0]
  obtain ⟨x, hx, hd⟩ : ∃ x ∈ closedBall y (r / 2), r / 4 ≤ dist x 0 := by
    by_cases hy : r / 4 ≤ dist y 0
    · exact ⟨y, mem_closedBall_self (by positivity), hy⟩
    exact ⟨v + y, mem_closedBall.mpr hv.le, by
      linarith [dist_triangle (v + y) 0 y, dist_comm y 0]⟩
  exact ⟨x, hx, (closedBall_disjoint_closedBall (by linarith [hr.1] :
    1 / 8 * r + h / 8 < dist x 0)).inter_eq⟩

private lemma spectral (h : ℝ) : PorousOnLines (1 / 8) 1 h⁻¹ (closedBall (0 : E) (1 / 8)) := by
  intro r hr a b hab
  obtain ⟨x, hx, hd⟩ : ∃ x ∈ segment ℝ a b, r / 2 ≤ dist x 0 := by
    by_cases ha : r / 2 ≤ dist a 0
    · exact ⟨a, left_mem_segment .., ha⟩
    exact ⟨b, right_mem_segment .., by linarith [dist_triangle a 0 b, dist_comm b 0]⟩
  exact ⟨x, hx, (closedBall_disjoint_closedBall (by linarith [hr.1] :
    1 / 8 * r + 1 / 8 < dist x 0)).inter_eq⟩

/-- The same positive constants work at every admissible resolution for these two balls. -/
example : ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ h ∈ Ioo (0 : ℝ) (1 / 100), ∀ f : Lp ℂ 2 (volume : Measure E),
    (𝓕 f : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume.restrict (closedBall (0 : E) (1 / 8))ᶜ] 0 →
    (eLpNorm ((closedBall (0 : E) (h / 8)).indicator f) 2).toReal ≤ C * h ^ β * ‖f‖ := by
  obtain ⟨β, C, hβ, hC, H⟩ := theorem_1_1 (d := 1) (1 / 8) (by norm_num)
  refine ⟨β, C, hβ, hC, ?_⟩
  intro h hh
  exact H h _ _ measurableSet_closedBall measurableSet_closedBall hh
    (inside_cube (by linarith [hh.2])) (physical hh.1)
    (inside_cube (by rw [le_inv_comm₀ (by norm_num) hh.1]; norm_num; linarith [hh.2])) (spectral h)

end MathlibExtTest.Analysis.FractalUncertainty
