/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.Module.WeakDualUnitBallCoordinates

/-! # Tests for weak dual unit-ball reconstruction -/

open Set WeakDual

-- Values outside the primal unit ball are recovered by rescaling its coordinates.
example (g : Set.range (closedUnitBallEval (𝕜 := ℝ) (E := ℝ))) :
    (closedUnitBallEvalHomeomorph.symm g).1 (2 : ℝ) =
      2 * g.1.1 ⟨1, by simp [Metric.mem_closedBall]⟩ := by
  simpa only [Subtype.coe_mk, smul_eq_mul, mul_one] using
    closedUnitBallEvalHomeomorph_symm_apply_smul g 2 ⟨1, by simp [Metric.mem_closedBall]⟩

example (f : ClosedUnitBall ℝ ℝ) :
    closedUnitBallEvalHomeomorph.symm (closedUnitBallEvalHomeomorph f) = f :=
  closedUnitBallEvalHomeomorph.symm_apply_apply f

-- A limit of coordinate vectors is still represented by a unique functional.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → ClosedUnitBall ℝ E) (g : UnitBallEvaluationCube ℝ E)
    (h : Filter.Tendsto (fun n ↦ closedUnitBallEval (f n)) Filter.atTop (nhds g)) :
    ∃! u : ClosedUnitBall ℝ E, ∀ x : Metric.closedBall (0 : E) 1, u.1 x.1 = g.1 x := by
  apply existsUnique_closedUnitBallEval_of_mem_closure
  exact mem_closure_of_tendsto h (Filter.Eventually.of_forall fun n ↦ ⟨f n, rfl⟩)
