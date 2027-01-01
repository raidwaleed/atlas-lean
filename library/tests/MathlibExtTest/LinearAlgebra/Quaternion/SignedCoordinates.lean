/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Quaternion.SignedCoordinates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD

/-! # Tests for quaternion left multiplication -/

open MathlibExt
open scoped Matrix

-- In the basis 1, i, j, k, left multiplication by i sends j to k, not to −k.
-- The transpose acts by −i, so it sends the same column to −k.
example :
    let M : Matrix (Fin 4) (Fin 4) ℚ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
    let j : Fin 4 → ℚ := ![0, 0, 1, 0]
    M *ᵥ j = ![0, 0, 0, 1] ∧ Mᵀ *ᵥ j = ![0, 0, 0, -1] := by
  intro M j
  constructor
  · simpa [M, j] using quaternion_left_lcd.1 ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩
  · funext i
    fin_cases i <;> norm_num [M, j, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

-- Each reduced coordinate denominator is strictly less than their lcm, 105.
example :
    let D := fun v : Fin 4 → ℚ => Finset.univ.lcm (fun i => (v i).den)
    D ![12 / 35, 14 / 15, 1 / 21, -(2 / 21)] = 105 ∧
      D ![-(12 / 35), -(14 / 15), 1 / 21, 2 / 21] = 105 := by
  intro D
  let q : Quaternion ℚ := ⟨1 / 21, 2 / 21, 12 / 35, 14 / 15⟩
  have hq : Quaternion.normSq q = 1 := by norm_num [Quaternion.normSq_def', q]
  have hd : D ![q.re, q.imI, q.imJ, q.imK] = 105 := by
    norm_num [D, q, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide, lcm_eq_nat_lcm]
  obtain ⟨hr, hc⟩ := (quaternion_left_lcd.2.2.2.2 q hq).2.2 2
  refine ⟨hr.trans hd, Eq.trans ?_ (hc.trans hd)⟩
  apply congrArg D
  funext i
  fin_cases i <;> rfl
