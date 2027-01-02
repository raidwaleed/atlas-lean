/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrivateTiltCollisionPoleCalibration
import Mathlib.Tactic

/-! # Private calibration of single-label collision tilts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2, collision probability, p. 180. Vadhan measures coincidences of independent draws. Here the sample law is tilted at one label and both the tilt strength and reported collision units are unknown for each label. -/

namespace PrivateTiltCollisionPoleCalibrationTest
open MathlibExt.InformationTheory.PrivateTiltCollisionPoleCalibration

example : meter (1/2) (1/2) 2 3 1 1=23/8 := by norm_num [meter]

-- Five equally spaced doses at each label identify every parameter, whatever the start `a i` and
-- the dose unit `r i`.
example {I : Type*} [Fintype I] (o : I) (p P h H g G f F : I → ℝ)
    (box : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1 ∧ P i ∈ Set.Ioo (0 : ℝ) 1)
    (gain : ∀ i, 0 < h i ∧ 0 < H i ∧ 0 < g i ∧ 0 < G i)
    (unit : (∑ i, p i) = 1 ∧ (∑ i, P i) = 1) (a r : I → ℝ) (start : ∀ i, 0 ≤ a i)
    (pos : ∀ i, 0 < r i)
    (obs : ∀ i, ∀ j : Fin 5, meter (∑ i, (p i) ^ 2) (p i) (h i) (g i) (f i) (a i + j * r i) =
      meter (∑ i, (P i) ^ 2) (P i) (H i) (G i) (F i) (a i + j * r i)) :
    p = P ∧ h = H ∧ g = G ∧ f = F :=
  (recover_of_distinct_doses o p P h H g G f F box gain unit (fun i j ↦ a i + j * r i)
    (fun i j k e ↦ Fin.ext (by exact_mod_cast mul_right_cancel₀ (pos i).ne' (add_left_cancel e)))
    (fun i j ↦ add_nonneg (start i) (mul_nonneg (Nat.cast_nonneg _) (pos i).le))).mp obs

end PrivateTiltCollisionPoleCalibrationTest
