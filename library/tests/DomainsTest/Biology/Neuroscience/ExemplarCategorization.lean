/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.ExemplarCategorization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for exemplar categorization with attention-weighted similarity
-/

namespace Domains.Biology.Neuroscience.ExemplarCategorization

open Parameters

/-- The parameters of the worked example with equal attention: `r = 1`, `c = 2`,
`w = (1/2, 1/2)`, `p = 1`. -/
private noncomputable def equalAttention : Parameters 2 where
  r := 1
  c := 2
  w := ![1 / 2, 1 / 2]
  p := 1
  one_le_r := le_rfl
  c_pos := by norm_num
  w_pos := by intro k; fin_cases k <;> norm_num
  w_lt_one := by intro k; fin_cases k <;> norm_num
  sum_w := by norm_num [Fin.sum_univ_two]
  p_mem := Or.inl rfl

-- With equal attention, the probe `(1, 1)` is at distance `2` from the exemplar `(0, 0)`, at
-- distance `1` from `(1, 0)` and at distance `3` from `(3, 0)`.
example : equalAttention.distance ![1, 1] ![0, 0] = 2 := by
  norm_num [equalAttention, distance, Fin.sum_univ_two]

example : equalAttention.distance ![1, 1] ![1, 0] = 1 := by
  norm_num [equalAttention, distance, Fin.sum_univ_two]

example : equalAttention.distance ![1, 1] ![3, 0] = 3 := by
  norm_num [equalAttention, distance, Fin.sum_univ_two]

end Domains.Biology.Neuroscience.ExemplarCategorization
