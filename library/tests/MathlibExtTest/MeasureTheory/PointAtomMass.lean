/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import MathlibExt.MeasureTheory.PointAtomMass

/-!
# Point masses for the zero measure and a single Dirac measure
-/

open MeasureTheory PointAtomMass

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

-- The squared mass bound also applies when the indexing set is empty.
example : (∑' x : {x : X | 0 < (0 : Measure X) {x}}, ((0 : Measure X) {x.val}) ^ 2) = 0 := by
  exact le_antisymm ((countable_and_tsum_sq_le (0 : Measure X)).2.2.2.trans (by simp)) bot_le

-- A Dirac measure puts its entire mass on the positive-mass points.
example (a : X) :
    (∑' x : {x : X | 0 < Measure.dirac a {x}}, Measure.dirac a {x.val}) = 1 := by
  rw [(countable_and_tsum_sq_le (Measure.dirac a)).2.1]
  apply Measure.dirac_apply_of_mem
  change 0 < Measure.dirac a {a}
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton a)]
  exact zero_lt_one
