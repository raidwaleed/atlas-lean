/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.PrimePowerBudget
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reciprocal-square tail over prime powers

The contribution of composite prime powers to the counting function is bounded by
`(ψ − θ) / log 2`. Together with Chebyshev's prime counting bound this gives density
zero, enough for a dyadic estimate on the reciprocal-square tail.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Filter Topology Real Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_apply vonMangoldt_nonneg)

private theorem count_bound (x : ℝ) :
    ((primePowersLE x).card : ℝ) ≤ (⌊x⌋₊.primeCounting : ℝ) + (psi x - theta x) / log 2 := by
  let S := primePowersLE x
  let B := S.filter (fun n ↦ ¬ n.Prime)
  have hpr : S.filter Nat.Prime ⊆ Nat.primesLE ⌊x⌋₊ := by
    intro n hn
    obtain ⟨hS, hp⟩ := mem_filter.mp hn
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hS).1).2, hp⟩
  have hB : B ⊆ (Ioc 0 ⌊x⌋₊).filter fun n ↦ ¬n.Prime := by
    intro n hn
    obtain ⟨hS, hnp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_filter.mp hS).1, hnp⟩
  have hl : (B.card : ℝ) * log 2 ≤ psi x - theta x := by
    rw [psi_sub_theta_eq_sum_not_prime, ← nsmul_eq_mul, ← sum_const]
    calc
      _ ≤ ∑ n ∈ B, vonMangoldt n := by
        apply sum_le_sum
        intro n hn
        have hp := (mem_filter.mp (mem_filter.mp hn).1).2
        rw [vonMangoldt_apply, ite_eq_left hp]
        exact log_le_log (by norm_num) (by exact_mod_cast (Nat.minFac_prime hp.ne_one).two_le)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ ↦ vonMangoldt_nonneg)
  have hcnt := card_filter_add_card_filter_not (s := S) (p := Nat.Prime)
  have h : (S.card : ℝ) ≤ ⌊x⌋₊.primeCounting + (B.card : ℝ) := by
    exact_mod_cast (show S.card ≤ ⌊x⌋₊.primeCounting + B.card by
      rw [← Nat.primesLE_card_eq_primeCounting]; have hsmall := card_le_card hpr; dsimp [B]; omega)
  exact h.trans (add_le_add_right ((le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr hl) _)

/-- For any positive `ε`, the number of prime powers up to `x` is at most `ε x` for all
sufficiently large `x`. -/
public theorem eventually_primePowerCount_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ((primePowersLE x).card : ℝ) ≤ ε * x := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hg := isLittleO_psi_sub_theta_id.bound (mul_pos (half_pos hε) hlog)
  filter_upwards [eventually_primeCounting_le (ε := 1) zero_lt_one, hg,
    tendsto_log_atTop.eventually_ge_atTop ((log 4 + 1) / (ε / 2)), eventually_gt_atTop (1 : ℝ)]
      with x hpc hgap hlogx hx
  have hx₀ := zero_lt_one.trans hx
  change ‖psi x - theta x‖ ≤ _ * ‖x‖ at hgap
  rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x)), abs_of_pos hx₀]
    at hgap
  have hhalf : (psi x - theta x) / log 2 ≤ ε / 2 * x :=
    (div_le_iff₀ hlog).mpr (by linarith only [hgap])
  have hpc' : (⌊x⌋₊.primeCounting : ℝ) ≤ ε / 2 * x := by
    refine hpc.trans ((div_le_iff₀ (log_pos hx)).mpr ?_)
    have he := (div_le_iff₀ (half_pos hε)).mp hlogx
    nlinarith only [mul_le_mul_of_nonneg_right he hx₀.le]
  linarith only [count_bound x, hpc', hhalf]

private noncomputable def tailCost (q : ℕ) : ℝ := if IsPrimePow q then 10 / (q : ℝ) ^ 2 else 0

private theorem band_cost {n : ℕ} (hn : 0 < n)
    (hc : ((primePowersLE ((n * 2 : ℕ) : ℝ)).card : ℝ) ≤ (1 / 80 : ℝ) * (n * 2 : ℕ)) :
    ∑ q ∈ Ioc n (n * 2), tailCost q ≤ 1 / (4 * (n : ℝ)) := by
  let B := (Ioc n (n * 2)).filter IsPrimePow
  have hsub : B ⊆ primePowersLE ((n * 2 : ℕ) : ℝ) := by
    intro q hq
    obtain ⟨hm, hp⟩ := mem_filter.mp hq
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by simpa only [Nat.floor_natCast] using hu⟩, hp⟩
  have hB := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub) |>.trans hc
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  calc
    _ = ∑ q ∈ B, (10 : ℝ) / q ^ 2 := (sum_filter ..).symm
    _ ≤ ∑ _ ∈ B, (10 : ℝ) / n ^ 2 := by
      apply sum_le_sum
      intro q hq
      have hl : (n : ℝ) ≤ q := Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hq).1).1.le
      exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hn₀)
        (pow_le_pow_left₀ hn₀.le hl 2)
    _ = (B.card : ℝ) * (10 / n ^ 2) := by simp
    _ ≤ (1 / 80 : ℝ) * (n * 2 : ℕ) * (10 / n ^ 2) :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    _ = _ := by push_cast; field_simp; ring

private theorem sum_dyadic_bound {t : ℕ} (ht : 0 < t)
    (hcount : ∀ n : ℕ, t ≤ n → ((primePowersLE n).card : ℝ) ≤ 1 / 80 * n) (i : ℕ) :
    ∑ q ∈ Ioc t (t * 2 ^ i), tailCost q ≤ 1 / (2 * (t : ℝ)) - 1 / (2 * (t * 2 ^ i : ℕ)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let n := t * 2 ^ i
    have htn : t ≤ n := Nat.le_mul_of_pos_right _ (by positivity)
    have hn := ht.trans_le htn
    have hb := band_cost hn (hcount (n * 2) (by omega))
    rw [show t * 2 ^ (i + 1) = n * 2 by dsimp [n]; ring,
      ← sum_Ioc_consecutive tailCost htn (by omega : n ≤ n * 2)]
    change ∑ q ∈ Ioc t n, tailCost q ≤ 1 / (2 * (t : ℝ)) - 1 / (2 * (n : ℝ)) at ih
    refine (add_le_add ih hb).trans_eq ?_
    push_cast
    have hn₀ := (Nat.cast_pos (α := ℝ)).mpr hn
    field_simp
    ring

/-- Uniformly in `N`, the sum of `10 / q²` over prime powers `t < q ≤ N` is at most
`1 / (2t)` for all sufficiently large natural `t`. -/
public theorem eventually_prime_power_tail_cost : ∀ᶠ t : ℕ in atTop, ∀ N : ℕ,
    (∑ q ∈ (Ioc t N).filter IsPrimePow, (10 : ℝ) / q ^ 2) ≤ 1 / (2 * (t : ℝ)) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually
    (eventually_primePowerCount_le (ε := 1 / 80) (by norm_num)))
  filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with t ht ht₀
  intro N
  have H := sum_dyadic_bound ht₀ (fun n hn ↦ hT n (ht.trans hn)) N
  have hN : N ≤ t * 2 ^ N := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ ht₀)
  rw [sum_filter]
  calc
    ∑ q ∈ Ioc t N, tailCost q ≤ ∑ q ∈ Ioc t (t * 2 ^ N), tailCost q := by
      apply sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl hN)
      intro q _ _
      dsimp [tailCost]; split <;> positivity
    _ ≤ _ := H.trans (sub_le_self _ (by positivity))

end MathlibExt.NumberTheory.DenseEgyptian
