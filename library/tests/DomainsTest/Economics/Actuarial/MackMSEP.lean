/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.MackMSEP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for Mack's prediction error estimates -/

open Domains.Economics.Actuarial.ChainLadder

namespace DomainsTest.Economics.Actuarial.MackMSEP

-- The observed rows are (1,2,1,1), (1,2,3), (4,2) and (1). Some claims decrease.
private def sample : Triangle 3 := fun i k _ =>
  if k = 0 then (if i = 2 then 4 else 1) else if k = 1 then 2 else if i = 1 then 3 else 1

private theorem factors (k : Fin 3) : factor sample k = 1 := by
  fin_cases k <;> unfold factor pairedBase
  · erw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num [sample]
  · erw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [sample]
  · norm_num [sample]

private theorem first : residualVariance sample 0 = 3 / 2 := by
  unfold residualVariance
  erw [Fin.sum_univ_three]
  norm_num [factors, sample]

private theorem second : residualVariance sample 1 = 1 := by
  unfold residualVariance
  erw [Fin.sum_univ_two]
  norm_num [factors, sample]

-- The square-over-previous estimate is strictly below both residual estimates.
private theorem last : mackVariance sample (Fin.last 2) = 2 / 3 := by
  rw [mackVariance, Fin.lastCases_last]
  change min (residualVariance sample 1 ^ 2 / residualVariance sample 0)
    (min (residualVariance sample 0) (residualVariance sample 1)) = _
  norm_num [first, second]

example (i k : Fin 4) : 0 < complete sample i k := by
  have hp : ∀ i j h, 0 < sample i j h := by
    intro i j h
    unfold sample
    split_ifs <;> norm_num
  have hv : 0 < residualVariance sample (Fin.last 0).castSucc := by
    change 0 < residualVariance sample 0
    norm_num [first]
  exact (mack_estimate_bounds sample hp hv).2.2 i k

-- No future development steps remain for year zero.
example {m : ℕ} (C : Triangle (m + 3)) : mackMSEP C 0 = 0 := by
  have h (k : Fin (m + 3)) : ¬ m + 3 ≤ k.val := Nat.not_le.mpr k.isLt
  simp [mackMSEP, h]

-- The fitted factors are all one, so all forecasts are flat from the latest observation.
private theorem flat (i j : Fin 4) (h : 3 - i.val ≤ j.val) :
    complete sample i j = latest sample i := by
  rw [complete_eq_prod sample i j h]
  simp [factorProduct, factors]

example : totalReserve sample = 0 := by
  simp [totalReserve, reserve, flat]

-- Shared factors add 8, 4 and 11/3 to the sum of the individual estimates.
example : mackTotalMSEP sample = 35 := by
  have hv (k : Fin 3) : mackVariance sample k =
      if k.val = 0 then 3 / 2 else if k.val = 1 then 1 else 2 / 3 := by
    cases k using Fin.lastCases with
    | last => simpa using last
    | cast k =>
      rw [mackVariance, Fin.lastCases_castSucc]
      fin_cases k
      · exact first
      · exact second
  have hb (k : Fin 3) : pairedBase sample k =
      if k.val = 0 then 6 else if k.val = 1 then 4 else 1 := by
    fin_cases k <;> unfold pairedBase
    · erw [Fin.sum_univ_three]; norm_num [sample]
    · erw [Fin.sum_univ_two]; norm_num [sample]
    · norm_num [sample]
  have hs (i : Fin 4) : mackMSEP sample i =
      if i.val = 0 then 0 else if i.val = 1 then 8 else if i.val = 2 then 7 else 13 / 3 := by
    rw [mackMSEP, Finset.sum_filter]
    erw [Fin.sum_univ_three]
    fin_cases i <;> norm_num [hv, hb, factors, flat, latest, sample]
  rw [mackTotalMSEP_eq_sum_pairs]
  simp only [Finset.sum_filter]
  repeat erw [Fin.sum_univ_four]
  repeat erw [Fin.sum_univ_three]
  norm_num [hs, hv, hb, factors, flat, latest, sample]

end DomainsTest.Economics.Actuarial.MackMSEP
