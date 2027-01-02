/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CommonCappedSourceLossFrontier
import Mathlib.Tactic

/-! # Simultaneous smoothing with a common atom cap

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169; §6.1.2, Definition 6.9, p. 173. Vadhan defines statistical difference and limits each atom of a weak source. The common repair for two inputs with possibly unequal caps is proved here. -/

namespace CommonCappedSourceLossFrontierTest
open MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion (tv)
open MathlibExt.Probability.CommonCappedSourceLossFrontier (loss loss_eq_tv_add)

example : tv (fun b : Bool ↦ if b then 1 else 0) (fun _ ↦ 1/2) = 1/2 := by
  norm_num [tv]

example : loss (fun b : Bool ↦ if b then 1 else 0) (fun _ ↦ 1/2) = 1/2 := by norm_num [loss]

-- Outside probability laws: signed entries, the empty alphabet, and two zero vectors.
example : loss (fun b : Bool ↦ if b then 2 else -1/2) (fun _ ↦ 0) = 3/2 ∧
    tv (fun b : Bool ↦ if b then 2 else -1/2) (fun _ ↦ 0) = 2 := by norm_num [loss, tv]

example (p r : Empty → ℝ) : loss p r = 1 ∧ tv p r = 0 := by simp [loss, tv]

example : loss (fun _ : Bool ↦ 0) (fun _ ↦ 0) = 1 := by simp [loss]

-- For a law of mass one the overlap loss is the total variation distance.
example {I : Type*} [Fintype I] (p r : I → ℝ) (unit : ∑ i, p i = 1) : loss p r = tv p r := by
  rw [loss_eq_tv_add, unit, add_sub_cancel_right]

end CommonCappedSourceLossFrontierTest
