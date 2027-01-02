/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternaryQuadraticFormsQMulRamanujanFOneThreeFiveFifteen
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Even part of the level-15 eta product
-/

open MetaMathlibExt

private noncomputable def product (q : ℂ) : ℂ :=
  q * QPochhammer.qPochhammerInfRaw q q *
    QPochhammer.qPochhammerInfRaw (q ^ 3) (q ^ 3) *
    QPochhammer.qPochhammerInfRaw (q ^ 5) (q ^ 5) *
    QPochhammer.qPochhammerInfRaw (q ^ 15) (q ^ 15)

example (q : ℂ) (hq : ‖q‖ < 1) :
    (product q + product (-q)) / 2 = -product (q ^ 2) - 2 * product (q ^ 4) := by
  have h := q_mul_ramanujanF_one_three_five_fifteen q hq
  unfold product
  simp only [show (-q) ^ 3 = -(q ^ 3) by ring, show (-q) ^ 5 = -(q ^ 5) by ring,
    show (-q) ^ 15 = -(q ^ 15) by ring, ← pow_mul, Nat.reduceMul]
  linear_combination -h / 2
