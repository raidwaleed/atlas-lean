/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.ParallaxDistance

/-!
# Tests for `ParallaxDistance`

Provides:
1. A positive nonzero instantiation of `parallax_distance` with $b = 1$, $d = 1$,
   $A = (1, 0, 0)$, $B = (-1, 0, 0)$, $S = (0, 1, 0)$, verifying $p = \pi / 4$ and
   $d = b / \tan p = 1$.
2. A genuine negative boundary test dropping only the perpendicular-bisector symmetry hypothesis
   `dist S A = dist S B` (with $b = 1$, $d = 2$, $A = (1, 0, 0)$, $B = (-1, 0, 0)$,
   $S = (2, 0, 0)$ collinear on the baseline axis), where $\angle A S B = 0$, $p = 0$, and both
   $p = \arctan(1/2)$ and $d = b / \tan p$ fail.
-/

namespace DomainsTest.Physics.ParallaxDistance

open Real EuclideanGeometry WantedExt.Physics

private noncomputable def pt (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

private lemma pt_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    pt x₁ y₁ z₁ - pt x₂ y₂ z₂ = pt (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp [pt]

private lemma pt_norm (x y z : ℝ) : ‖pt x y z‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [pt, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

private lemma pt_dist (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (pt x₁ y₁ z₁) (pt x₂ y₂ z₂) =
      √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2) := by
  rw [dist_eq_norm, pt_sub, pt_norm]

private lemma pt_midpoint_symm : midpoint ℝ (pt 1 0 0) (pt (-1) 0 0) = pt 0 0 0 := by
  rw [midpoint_eq_smul_add]
  ext i
  fin_cases i <;> simp [pt]

/-- Positive nonzero test for `parallax_distance`: for $b = 1$, $d = 1$, $A = (1, 0, 0)$,
$B = (-1, 0, 0)$, and $S = (0, 1, 0)$, we get $p = \pi / 4 \in (0, \pi / 2)$ and
$1 = 1 / \tan p$. -/
example :
    let A := pt 1 0 0
    let B := pt (-1) 0 0
    let S := pt 0 1 0
    let p : ℝ := ∠ A S B / 2
    0 < p ∧ p < π / 2 ∧ p = π / 4 ∧ (1 : ℝ) = 1 / tan p := by
  have h := parallax_distance (b := 1) (d := 1) zero_lt_one zero_lt_one
    (pt 1 0 0) (pt (-1) 0 0) (pt 0 1 0)
    (by rw [pt_dist]; norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    (by rw [pt_dist, pt_dist]; norm_num)
    (by rw [pt_midpoint_symm, pt_dist]; norm_num)
  rcases h with ⟨hpos, hlt, heq, hdist⟩
  refine ⟨hpos, hlt, ?_, hdist⟩
  simpa [arctan_one] using heq

/-- Genuine negative boundary test for `parallax_distance`: keeping $b = 1 > 0$, $d = 2 > 0$,
$\operatorname{dist}(A, B) = 2b$, and $\operatorname{dist}(S, \operatorname{midpoint}(A, B)) = d$
with $A = (1, 0, 0)$, $B = (-1, 0, 0)$, $S = (2, 0, 0)$, but dropping only
`dist S A = dist S B`, we obtain $\angle A S B = 0$, so $p = 0 \ne \arctan(1/2)$ and
$2 \ne 1 / \tan p$. -/
example :
    let A := pt 1 0 0
    let B := pt (-1) 0 0
    let S := pt 2 0 0
    let p : ℝ := ∠ A S B / 2
    dist A B = 2 * 1 ∧
    dist S (midpoint ℝ A B) = 2 ∧
    p = 0 ∧
    p ≠ arctan (1 / 2) ∧
    (2 : ℝ) ≠ 1 / tan p := by
  intro A B S p
  have hAB : dist A B = 2 * 1 := by
    dsimp only [A, B]
    rw [pt_dist]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hSM : dist S (midpoint ℝ A B) = 2 := by
    dsimp only [A, B, S]
    rw [pt_midpoint_symm, pt_dist]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hBS : B -ᵥ S = (3 : ℝ) • (A -ᵥ S) := by
    dsimp only [A, B, S]
    rw [vsub_eq_sub, vsub_eq_sub, pt_sub, pt_sub]
    ext i
    fin_cases i <;> simp [pt]; norm_num
  have hAS_ne : A -ᵥ S ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
    dsimp only [A, S] at h1
    rw [vsub_eq_sub, pt_sub] at h1
    simp [pt] at h1
    norm_num at h1
  have hang : ∠ A S B = 0 := by
    rw [angle, hBS, InnerProductGeometry.angle_smul_right_of_pos _ _ (by norm_num : (0 : ℝ) < 3),
      InnerProductGeometry.angle_self hAS_ne]
  have hp0 : p = 0 := by
    dsimp only [p]
    rw [hang]
    norm_num
  refine ⟨hAB, hSM, hp0, ?_, ?_⟩
  · rw [hp0]
    exact (arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne
  · rw [hp0, tan_zero, div_zero]
    norm_num

end DomainsTest.Physics.ParallaxDistance
