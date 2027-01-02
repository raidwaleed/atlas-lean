/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.FinitePhaseReturns
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

open MathlibExt Filter Finset

-- At N = 1 the only possible return is time zero. The coarsest grid has one box.
example (z : ℂ) (hz : ‖z‖ = 1) :
    1 ≤ ((range 1).filter (fun n => ‖z ^ n - 1‖ < 5)).card := by
  have h := (finite_phase_returns_density 1 1 (fun _ => z) 5 le_rfl (fun _ => hz)
    (by norm_num) le_rfl (by norm_num)).1 1 le_rfl
  norm_num [Fin.forall_fin_one] at h ⊢
  exact h

-- For two identical coordinates of order two, odd times have distance exactly 2.
example : 1 / (81 : ℝ) ≤ liminf
    (fun N : ℕ => (((range N).filter Even).card : ℝ) / N) atTop := by
  have h := (finite_phase_returns_density 2 3 (fun _ => (-1 : ℂ)) 2 (by decide)
    (by simp) (by norm_num) (by decide) (by norm_num)).2
  have step (n : ℕ) : ‖(-1 : ℂ) ^ n - 1‖ < 2 ↔ Even n := by
    rw [neg_one_pow_eq_ite]
    split <;> norm_num [*]
  norm_num [step] at h
  exact h
