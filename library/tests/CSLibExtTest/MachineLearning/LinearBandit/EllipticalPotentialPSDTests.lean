/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LinearBandit.EllipticalPotentialPSD
import Mathlib.Tactic

/-!
# The elliptical potential for positive semidefinite increments: tests

* With one coordinate, $\lambda = 1$ and the increment $X_0 = 1$, the entry of $M_1$ is $2$ and the
  sum $\operatorname{tr}(X_0 M_0^{-1})$ is $1$.
* With one coordinate, $\lambda = 1$ and $X_0 = 1$, the middle term
  $(1 + 1/\lambda) \log(\det M_1 / \det M_0)$ is $2 \log 2$, and the chain with $T = 1$ gives
  $1 \le 2 \log 2 \le 2 \log 2$.

Every hypothesis of these examples is proved.
-/

open Matrix Finset CSLibExt.MachineLearning.LinearBandit.EllipticalPotentialPSD

-- The increments equal to the identity of size one.
private noncomputable def ones : ℕ → Matrix Unit Unit ℝ := fun _ => 1

example : regularizedGram 1 ones 1 () () = 2 := by
  simp [regularizedGram, ones, one_add_one_eq_two]

example : ∑ t ∈ range 1, (ones t * (regularizedGram 1 ones t)⁻¹).trace = 1 := by
  simp [regularizedGram, ones]

example :
    (1 + 1 / 1) * Real.log ((regularizedGram 1 ones 1).det / (regularizedGram 1 ones 0).det) =
      2 * Real.log 2 := by
  have h : (2 : Matrix Unit Unit ℝ) default default = 2 := by
    rw [show (2 : Matrix Unit Unit ℝ) = (2 : ℝ) • 1 by ext; simp [ofNat_apply]]
    simp
  simp [regularizedGram, ones, one_add_one_eq_two, h]

example :
    ∑ t ∈ range 1, (ones t * (regularizedGram 1 ones t)⁻¹).trace ≤
        (1 + 1 / 1) * Real.log ((regularizedGram 1 ones 1).det / (regularizedGram 1 ones 0).det) ∧
      (1 + 1 / 1) * Real.log ((regularizedGram 1 ones 1).det / (regularizedGram 1 ones 0).det) ≤
        (1 + 1 / 1) * (Fintype.card Unit * Real.log (1 + (1 : ℕ) / (Fintype.card Unit * 1))) :=
  sum_trace_mul_inv_le one_pos (fun _ _ => PosSemidef.one) (fun _ _ => by simp [ones])
