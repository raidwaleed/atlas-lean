/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Actuarial.ChainLadder
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Mack's prediction error estimates for chain-ladder reserves

The ATLAS page *Mack's estimator of the mean squared error of prediction of the chain-ladder
reserve* uses independent accident years. Given a row's history through age `k`, the next
claim has conditional mean `fₖ Cᵢₖ` and conditional variance `σₖ² Cᵢₖ`, with common positive
factors `fₖ`. The estimates below use only the observed triangle. They approximate the
parameter error and do not assert equality with a conditional mean squared error.

The last development age is `n = m + 3`. The estimates assume positive observations and a
positive residual variance estimate at age `m`, the divisor in the final extrapolation.
-/

@[expose] public noncomputable section

namespace Domains.Economics.Actuarial.ChainLadder

open Finset

/-- The total fitted reserve is the sum of completed ultimates less their latest observations. -/
def totalReserve {n : ℕ} (C : Triangle n) : ℝ := ∑ i, reserve C i

variable {m : ℕ} (C : Triangle (m + 3))

/-- For age `k` with at least two observed pairs, the estimated variance parameter is the sum
of squared deviations of the individual development ratios from the fitted factor, weighted
by the positive claims at age `k`, divided by the number of pairs minus one. -/
def residualVariance (k : Fin (m + 2)) : ℝ :=
  (∑ i : Fin (m + 3 - k.val),
    let x := C i k (by have := i.isLt; omega)
    let y := C i (k.val + 1) (by have := i.isLt; omega)
    x * (y / x - factor C k.castSucc) ^ 2) / (m + 2 - k.val : ℕ)

/-- Mack's variance estimates use `residualVariance` until the last step, which has only one
observed pair. If `a` and `b` are the preceding estimates in chronological order, the final
estimate is the minimum of `a`, `b` and `b² / a`. The extrapolation assumes `a > 0`. -/
def mackVariance : Fin (m + 3) → ℝ :=
  let a := residualVariance C (Fin.last m).castSucc
  let b := residualVariance C (Fin.last (m + 1))
  Fin.lastCases (motive := fun _ => ℝ) (min (b ^ 2 / a) (min a b)) (residualVariance C)

/-- Mack's estimated conditional mean squared prediction error for the ultimate claim of
accident year `i`. Each outstanding step contributes both process and parameter error. The
estimator assumes positive observations and a positive residual variance at age `m`. -/
def mackMSEP (i : Fin (m + 4)) : ℝ :=
  complete C i (Fin.last (m + 3)) ^ 2 *
    ∑ k : Fin (m + 3) with m + 3 - i.val ≤ k.val,
      mackVariance C k / factor C k ^ 2 * ((complete C i k.castSucc)⁻¹ + (pairedBase C k)⁻¹)

/-- Mack's estimated conditional mean squared prediction error for `totalReserve C` adds the
single-year estimates and the contribution of shared fitted factors for all later years. As
for `mackMSEP`, the observations and the residual variance at age `m` must be positive. -/
def mackTotalMSEP : ℝ :=
  (∑ i, mackMSEP C i) +
    ∑ i : Fin (m + 4), complete C i (Fin.last (m + 3)) *
      (∑ j with i < j, complete C j (Fin.last (m + 3))) *
      ∑ k : Fin (m + 3) with m + 3 - i.val ≤ k.val,
        2 * mackVariance C k / factor C k ^ 2 / pairedBase C k

/-- In the aggregate estimator each pair of distinct accident years contributes twice its
estimated covariance, using just the development factors still needed by both rows. This is
an identity of the estimates, with no assertion about the true covariance. -/
theorem mackTotalMSEP_eq_sum_pairs :
    mackTotalMSEP C = (∑ i, mackMSEP C i) +
      ∑ i : Fin (m + 4), ∑ j with i < j,
        2 * (complete C i (Fin.last (m + 3)) * complete C j (Fin.last (m + 3)) *
          ∑ k : Fin (m + 3) with m + 3 - i.val ≤ k.val ∧ m + 3 - j.val ≤ k.val,
            mackVariance C k / factor C k ^ 2 / pairedBase C k) := by
  unfold mackTotalMSEP
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_sum (a := complete C i (Fin.last (m + 3))), sum_mul]
  apply sum_congr rfl
  intro j hj
  have hij : i < j := (mem_filter.mp hj).2
  have hages : (univ.filter fun k : Fin (m + 3) =>
      m + 3 - i.val ≤ k.val ∧ m + 3 - j.val ≤ k.val) =
      univ.filter (fun k : Fin (m + 3) => m + 3 - i.val ≤ k.val) := by
    ext k
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [hages, mul_left_comm (2 : ℝ), mul_sum (a := (2 : ℝ))]
  simp only [mul_div_assoc]

/-- With positive observations and a positive estimate at age `m`, the residual degrees of
freedom, paired bases, fitted factors and completed claims are positive. All fitted variances,
including the extrapolation, are nonnegative. No monotonicity of the rows is required. -/
theorem mack_estimate_bounds (hpos : ∀ i k h, 0 < C i k h)
    (hvar : 0 < residualVariance C (Fin.last m).castSucc) :
    (∀ k : Fin (m + 2), 0 < m + 2 - k.val) ∧
    (∀ k, 0 < pairedBase C k ∧ 0 < factor C k ∧ 0 ≤ mackVariance C k) ∧
    ∀ i k, 0 < complete C i k := by
  have hpair (k : Fin (m + 3)) : 0 < pairedBase C k ∧ 0 < factor C k := by
    have hrows : (univ : Finset (Fin (m + 3 - k.val))).Nonempty :=
      ⟨⟨0, by omega⟩, mem_univ _⟩
    have hb : 0 < pairedBase C k := sum_pos (fun _ _ => hpos ..) hrows
    exact ⟨hb, div_pos (sum_pos (fun _ _ => hpos ..) hrows) hb⟩
  have hd (k : Fin (m + 2)) : 0 < m + 2 - k.val := by omega
  have hv (k : Fin (m + 2)) : 0 ≤ residualVariance C k := by
    apply div_nonneg _ (Nat.cast_pos.mpr (hd k)).le
    exact sum_nonneg fun i _ => mul_nonneg (hpos ..).le (sq_nonneg _)
  refine ⟨hd, fun k => ⟨(hpair k).1, (hpair k).2, ?_⟩, ?_⟩
  · cases k using Fin.lastCases with
    | last =>
      rw [mackVariance, Fin.lastCases_last]
      exact le_min (div_nonneg (sq_nonneg _) hvar.le) (le_min hvar.le (hv _))
    | cast k =>
      rw [mackVariance, Fin.lastCases_castSucc]
      exact hv k
  · intro i k
    by_cases h : i.val + k.val ≤ m + 3
    · rw [complete_observed C i k h]
      exact hpos ..
    · rw [complete_eq_prod C i k (by omega)]
      exact mul_pos (hpos ..) (prod_pos fun j _ => (hpair j).2)

end Domains.Economics.Actuarial.ChainLadder
