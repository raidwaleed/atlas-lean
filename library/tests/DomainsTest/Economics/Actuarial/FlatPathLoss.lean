/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.FlatPathLoss

/-! # Tests for path payments and the state reserve at a flat rate -/

open Domains.Economics.Actuarial

/-- Start at date one. The payment before that date and the transition into that date
are excluded. Both moves pay at their ending dates, the second alongside the final benefit. -/
example :
    let a : Fin 4 → Bool → ℝ := fun k _ => ![100, -1, 0, 8] k
    let b : Fin 3 → Bool → Bool → ℝ := fun k j l => if j = l then 0 else ![100, 6, -4] k
    discountedPathLoss a b (fun _ _ => 1 / 2) 1 ![false, true, false] = 3 := by
  intro a b
  rw [discountedPathLoss_eq_flat a b _ (1 / 2) (fun _ _ => rfl)]
  unfold flatPathLoss
  erw [Fin.sum_univ_two]
  change (1 / 2 : ℝ) ^ 0 * (-1 + 1 / 2 * 6) + (1 / 2) ^ 1 * (0 + 1 / 2 * -4) +
    (1 / 2) ^ 2 * 8 = 3
  norm_num

/-- Both payments at date one use the departure state's factor, not the arrival state's. -/
example :
    let a : Fin 2 → Bool → ℝ := fun k _ => ![-1, 6] k
    let b : Fin 1 → Bool → Bool → ℝ := fun _ j l => if j = l then 0 else 4
    let d : Fin 1 → Bool → ℝ := fun _ j => if j then 1 / 4 else 1 / 2
    discountedPathLoss a b d 0 ![false, true] = 4 := by
  intro a b d
  unfold discountedPathLoss
  dsimp only
  let : Unique (Fin (1 - ((0 : Fin 2) : ℕ))) := inferInstanceAs (Unique (Fin 1))
  erw [Fin.sum_univ_two, Fintype.sum_unique]
  erw [Fin.partialProd_zero, Fin.partialProd_succ _ (0 : Fin 1), Fin.partialProd_zero]
  change (1 : ℝ) * -1 + (1 * (1 / 2)) * 6 + (1 * (1 / 2)) * 4 = 4
  norm_num

/-- At a zero horizon the sole path carries only the starting state's net payment. -/
example {M : ℕ} (c : MarkovChainContract M 0) (s : Fin (M + 1)) :
    c.stateReserve 0 s = c.benefit 0 s - c.premium 0 s := by
  have hv : 0 < (1 + c.interest)⁻¹ := inv_pos.mpr (by linarith [c.neg_one_lt_interest])
  rw [(c.constant_discount_reserves (fun _ _ => (1 + c.interest)⁻¹) _ hv
    (fun _ _ => rfl) 0).2 rfl s]
  simp [MarkovChainContract.discountedReserve, discountedPathLoss]
