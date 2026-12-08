/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.BohrDeadSpaceFractionComplete
import Mathlib.Tactic.NormNum

/-! # Tests for Bohr dead-space fraction -/

namespace DomainsTest.Biology.BohrDeadSpaceFractionComplete

open Domains.Biology.Physiology.MinuteAlveolarVentilation
open WantedExt.Biology.BohrDeadSpaceFractionWanted

/-- Resting adult breath (`VT = 500`, `VD = 150`, `f = 12`, `PACO2 = 40`, `PECO2 = 28`):
Bohr's equation gives `VD / VT = 3 / 10` and `0 < PECO2 ≤ PACO2`. -/
example :
    (150 : ℝ) / 500 = ((40 : ℝ) - 28) / 40 ∧
    (150 : ℝ) / 500 = 1 - 28 / 40 ∧
    (0 : ℝ) < 28 ∧ (28 : ℝ) ≤ 40 ∧
    ((150 : ℝ) / 500 = 0 ↔ (28 : ℝ) = 40) := by
  refine bohr_dead_space_fraction 500 150 12 40 28
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  unfold minuteVentilation alveolarVentilation
  norm_num

/-- Zero dead space (`VD = 0`) forces `PECO2 = PACO2` via the equivalence conjunct. -/
example :
    (0 : ℝ) / 500 = ((40 : ℝ) - 40) / 40 ∧
    (0 : ℝ) / 500 = 1 - 40 / 40 ∧
    (0 : ℝ) < 40 ∧ (40 : ℝ) ≤ 40 ∧
    ((0 : ℝ) / 500 = 0 ↔ (40 : ℝ) = 40) := by
  refine bohr_dead_space_fraction 500 0 12 40 40
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  unfold minuteVentilation alveolarVentilation
  norm_num

/-- Negative boundary test: dropping `0 ≤ VD` allows `VD = -100`, where the mass balance and all
other hypotheses hold yet `PECO2 = 48 > 40 = PACO2`, violating `PECO2 ≤ PACO2`. -/
example :
    ∃ VT VD f PACO2 PECO2 : ℝ,
      0 < f ∧ 0 < VT ∧ VD < VT ∧ 0 < PACO2 ∧
      minuteVentilation VT f * PECO2 = alveolarVentilation VT VD f * PACO2 ∧
      ¬ (PECO2 ≤ PACO2) := by
  refine ⟨500, -100, 12, 40, 48, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    by norm_num⟩
  unfold minuteVentilation alveolarVentilation
  norm_num

end DomainsTest.Biology.BohrDeadSpaceFractionComplete
