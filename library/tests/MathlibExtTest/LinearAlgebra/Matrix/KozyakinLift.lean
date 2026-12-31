/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.KozyakinLift
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt TauCeti Set

-- The vanishing scale does not leave a free matrix entry at either endpoint.
example (t : ℝ) (ht : t = -1 ∨ t = 1) (x : Fin 8 → ℝ) :
    (∃ h, kozyakinLift t h x) ↔ x = 0 := by
  have hd : 2 - 3 * Real.pi * t ^ 3 ≠ 0 := by
    rcases ht with rfl | rfl <;> linarith [Real.pi_gt_three]
  have hm : t ∈ Icc (-1) 1 := by rcases ht with rfl | rfl <;> norm_num
  simp_rw [(kozyakin_lift_fibres.2 t).1 ⟨hm, hd⟩]
  have hu : 1 - t ^ 4 = 0 := by rcases ht with rfl | rfl <;> norm_num
  have hz : (![0, 0, 0, 0, 0, 0, 0, 0] : Fin 8 → ℝ) = 0 := by
    funext i
    fin_cases i <;> rfl
  simp [hu, hz]

example (h : ℝ) (x : Fin 8 → ℝ) :
    kozyakinLift 0 h x ↔ h = 1 ∧ x = ![1, 0, 0, 0, 1, 0, 0, 1] := by
  simpa using (kozyakin_lift_fibres.2 0).1 (by norm_num) h x

-- A zero denominator is excluded independently of the matrix equations.
example (t : ℝ) (ht : 3 * Real.pi * t ^ 3 = 2) : ¬ ∃ h x, kozyakinLift t h x :=
  (kozyakin_lift_fibres.2 t).2 (fun h => h.2 (sub_eq_zero.mpr ht.symm))

example : ¬ ∃ h x, kozyakinLift 2 h x :=
  (kozyakin_lift_fibres.2 2).2 (by norm_num)

-- The two off-diagonal entries have opposite signs in the projected test.
example (x : Fin 8 → ℝ) (hx : ∃ h, kozyakinLift (1 / 2) h x) :
    0 ≤ x 4 ∧ x 5 = -15 / 32 ∧ x 6 = 15 / 32 := by
  obtain ⟨_, _, h4, _, _, h6, h5, _⟩ := (kozyakin_parameter_preimage.1 _ _).mp hx
  exact ⟨h4, h5.trans (by norm_num), h6.trans (by norm_num)⟩

-- Test a set that singles out the lower-left entry of B, not of A.
example : IsSemialgebraic {z : Fin 1 → ℝ | ∃ x : Fin 8 → ℝ, 0 < x 6 ∧
    ∃ h, kozyakinLift (z 0) h x} := by
  apply kozyakin_parameter_preimage.2 {x | 0 < x 6}
  simpa using isSemialgebraic_eval_pos (MvPolynomial.X (6 : Fin 8) : MvPolynomial (Fin 8) ℝ)
