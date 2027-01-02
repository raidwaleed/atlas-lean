/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.TransverseCurves
import Mathlib.Analysis.Calculus.Deriv.Mul

open MathlibExt Set

/-- The coordinate axes separate at the origin, even with both parameters restricted. -/
example :
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let w : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1,
      |r| + |t| < δ → c * (|r| + |t|) ≤ ‖t • w - r • v‖ := by
  intro v w
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by simp
  have h := transverse_iff_local_separation _ _ (fun r ↦ r • v) (fun t ↦ t • w) 0 0 v w
    isOpen_Ioo ordConnected_Ioo isOpen_Ioo ordConnected_Ioo h0 h0 (by simp)
    (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v)
    (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w)
  simpa only [sub_zero] using h.mp (by simp [v, w])

/-- A stationary first curve precludes a positive lower bound for every linear second curve. -/
example (w : EuclideanSpace ℝ (Fin 2)) :
    ¬ ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r t : ℝ, |r| + |t| < δ → c * (|r| + |t|) ≤ ‖t • w‖ := by
  have h := transverse_iff_local_separation univ univ (fun _ ↦ 0) (fun t ↦ t • w) 0 0 0 w
    isOpen_univ ordConnected_univ isOpen_univ ordConnected_univ (mem_univ _) (mem_univ _)
    (by simp) (hasDerivAt_const _ _) (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const w)
  simpa using h
