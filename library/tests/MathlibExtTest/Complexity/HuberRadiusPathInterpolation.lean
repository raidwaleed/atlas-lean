/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HuberRadiusPathInterpolation
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- A block contributes zero to the clipped score evaluated at location zero when h ≤ r or
-- h ≥ r + 2. This is cancellation in the signed raw histogram, not an independent choice of
-- a new perturbation each time the clipping radius changes.
--
-- For the law of `huber_radius_path_interpolation` more is true. Keep the mass 2 * q of every pair
-- {r, -r} and change only the signed split d i of one block, with 2 * |d i| < q. Then the center,
-- the unique root of the clipped score, stays the same at every width h > 0 outside the band
-- 4 * i + 1 < h < 4 * i + 3, not only at the widths 4 * j + 3 / 2. If h lies in no band, every
-- block contributes zero at location zero, so the center is zero. If h lies in the band of another
-- block, only that block contributes there, by less than q. The half of the mass at zero makes the
-- score fall at rate at least 1 / 2 near zero, so the center is less than 2 * q < 1 away from zero.
-- The bands are 2 apart, so up to there block i is fully clipped or fully linear, and its signed
-- part cancels. Removing the whole block is different: if 4 * i + 3 ≤ h, the block also adds to the
-- slope of the score, so without it a nonzero center moves. The example proves only the
-- cancellation at location zero.
example (r h : ℝ) (pr : 0<r) (ph : 0<h) (w d : ℝ) :
    let C := fun x => max (-h) (min h x)
    let B := fun x v => (w+v)*C x+(w-v)*C (-x)
    (h≤r ∨ r+2≤h) → B r d+B (r+1) (-2*d)+B (r+2) d=0 := by
  intro C B room; have odd x : C (-x)= -C x := by
    dsimp only [C]; simp only [max_def,min_def]; split_ifs <;> linarith
  have sum x v : B x v=2*v*C x := by dsimp only [B]; rw [odd]; ring
  rcases room with small|big
  · have e x (p : h≤x) : C x=h := by dsimp only [C]; rw [min_eq_left p,max_eq_right (by linarith)]
    rw [sum,sum,sum,e _ small,e _ (by linarith),e _ (by linarith)]; ring
  · have e x (p : x≤h) (l : 0≤x) : C x=x := by
      dsimp only [C]; rw [min_eq_right p,max_eq_right (by linarith)]
    rw [sum,sum,sum,e _ (by linarith) pr.le,e _ (by linarith) (by linarith),
      e _ big (by linarith)]; ring
