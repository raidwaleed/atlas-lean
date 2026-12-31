/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Euclidean.Butterfly
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the butterfly theorem

The circle has center `(0, 0)` and radius `5`; the chord `PQ` joins `(-4, 3)` and `(4, 3)`, so
its midpoint is `(0, 3)`. The chords through it join `(-3, 4)` to `(24/5, 7/5)` and `(-5, 0)` to
`(40/17, 75/17)`. The lines `AD` and `BC` meet the line `PQ` at `(-16, 3)` and `(16, 3)`, both
outside the segment `PQ`.
-/

noncomputable section

open EuclideanGeometry EuclideanGeometry.Sphere

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

private theorem dist_sq_coords (x y u v : ℝ) :
    dist (pt x y) (pt u v) ^ 2 = (x - u) ^ 2 + (y - v) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private def circle : Sphere Plane := ⟨pt 0 0, 5⟩

private theorem mem_circle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 25) : pt x y ∈ circle := by
  apply mem_sphere.mpr
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 5)).mp
  change dist (pt x y) (pt 0 0) ^ 2 = 5 ^ 2
  rw [dist_sq_coords]
  linear_combination h

private theorem mem_line {x₁ y₁ x₂ y₂ x y : ℝ} (r : ℝ) (hx : x₁ + r * (x₂ - x₁) = x)
    (hy : y₁ + r * (y₂ - y₁) = y) : pt x y ∈ line[ℝ, pt x₁ y₁, pt x₂ y₂] := by
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨r, ?_⟩
  ext i
  fin_cases i
  · simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, pt]
    linear_combination hx
  · simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, pt]
    linear_combination hy

private theorem not_mem_line {x₁ y₁ x₂ y₂ x y : ℝ}
    (h : ∀ r : ℝ, x₁ + r * (x₂ - x₁) = x → y₁ + r * (y₂ - y₁) = y → False) :
    pt x y ∉ line[ℝ, pt x₁ y₁, pt x₂ y₂] := by
  intro hm
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have h₀ := congrArg (fun p : Plane ↦ p 0) hr
  have h₁ := congrArg (fun p : Plane ↦ p 1) hr
  simp [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, pt] at h₀ h₁
  exact h r (by linear_combination h₀) (by linear_combination h₁)

private theorem pt_ne {x₁ y₁ x₂ y₂ : ℝ} (h : x₁ ≠ x₂) : pt x₁ y₁ ≠ pt x₂ y₂ := by
  intro he
  have h₀ := congrArg (fun p : Plane ↦ p 0) he
  simp [pt] at h₀
  exact h h₀

private theorem midpoint_pq : midpoint ℝ (pt (-4) 3) (pt 4 3) = pt 0 3 := by
  rw [midpoint_eq_iff, AffineEquiv.pointReflection_apply]
  ext i
  fin_cases i <;> norm_num [vadd_eq_add, vsub_eq_sub, pt]

-- The concrete configuration satisfies every hypothesis, with `X` and `Y` outside the segment
-- `PQ`.
example : midpoint ℝ (pt (-16) 3) (pt 16 3) = midpoint ℝ (pt (-4) 3) (pt 4 3) := by
  have : Fact (Module.finrank ℝ Plane = 2) := ⟨finrank_euclideanSpace_fin⟩
  have hMAB : midpoint ℝ (pt (-4) 3) (pt 4 3) ∈ line[ℝ, pt (-3) 4, pt (24 / 5) (7 / 5)] := by
    rw [midpoint_pq]; exact mem_line (5 / 13) (by norm_num) (by norm_num)
  have hMCD : midpoint ℝ (pt (-4) 3) (pt 4 3) ∈ line[ℝ, pt (-5) 0, pt (40 / 17) (75 / 17)] := by
    rw [midpoint_pq]; exact mem_line (17 / 25) (by norm_num) (by norm_num)
  have hABCD : line[ℝ, pt (-3) 4, pt (24 / 5) (7 / 5)] ≠
      line[ℝ, pt (-5) 0, pt (40 / 17) (75 / 17)] := by
    intro h
    have hC := left_mem_affineSpan_pair ℝ (pt (-5) 0) (pt (40 / 17) (75 / 17))
    rw [← h] at hC
    exact not_mem_line (fun r h₁ h₂ ↦ by linarith) hC
  have hABPQ : line[ℝ, pt (-3) 4, pt (24 / 5) (7 / 5)] ≠ line[ℝ, pt (-4) 3, pt 4 3] := by
    intro h
    have hA := left_mem_affineSpan_pair ℝ (pt (-3) 4) (pt (24 / 5) (7 / 5))
    rw [h] at hA
    exact not_mem_line (fun r h₁ h₂ ↦ by linarith) hA
  have hCDPQ : line[ℝ, pt (-5) 0, pt (40 / 17) (75 / 17)] ≠ line[ℝ, pt (-4) 3, pt 4 3] := by
    intro h
    have hC := left_mem_affineSpan_pair ℝ (pt (-5) 0) (pt (40 / 17) (75 / 17))
    rw [h] at hC
    exact not_mem_line (fun r h₁ h₂ ↦ by linarith) hC
  exact butterfly_theorem circle (mem_circle (by norm_num)) (mem_circle (by norm_num))
    (pt_ne (by norm_num)) (mem_circle (by norm_num)) (mem_circle (by norm_num))
    (mem_circle (by norm_num)) (mem_circle (by norm_num)) (pt_ne (by norm_num))
    (pt_ne (by norm_num)) hMAB hMCD hABCD hABPQ hCDPQ
    (mem_line (-17 / 7) (by norm_num) (by norm_num)) (mem_line (-3 / 2) (by norm_num) (by norm_num))
    (mem_line (-8 / 7) (by norm_num) (by norm_num)) (mem_line (5 / 2) (by norm_num) (by norm_num))

-- Dropping the three line inequalities allows `A = C = P`, `B = D = Q` and `X = Y = P`. All
-- remaining hypotheses hold, and the midpoint of `XY` is `P`, which differs from `M`.
example :
    let P := pt (-4) 3
    let Q := pt 4 3
    P ∈ circle ∧ Q ∈ circle ∧ P ≠ Q ∧ midpoint ℝ P Q ∈ line[ℝ, P, Q] ∧
      P ∈ line[ℝ, P, Q] ∧ P ∈ line[ℝ, Q, P] ∧ midpoint ℝ P P ≠ midpoint ℝ P Q := by
  intro P Q
  refine ⟨mem_circle (by norm_num), mem_circle (by norm_num), pt_ne (by norm_num), ?_,
    left_mem_affineSpan_pair ℝ P Q, right_mem_affineSpan_pair ℝ Q P, ?_⟩
  · rw [midpoint_pq]; exact mem_line (1 / 2) (by norm_num) (by norm_num)
  · rw [midpoint_self, midpoint_pq]; exact pt_ne (by norm_num)
