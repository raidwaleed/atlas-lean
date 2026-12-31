/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import MathlibExt.NumberTheory.ConsecutivePrimePowerSumsLowerBound
import MathlibExt.NumberTheory.GleefulNumbers
import MathlibExt.NumberTheory.PrimeCounting.Dusart2016Tail
import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates
import MathlibExt.NumberTheory.PrimeCounting.KadiriZeroFreeRegionRefined
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A lower bound for counting gleeful representations

`MetaMathlibExt.le_gleefulRepCount` bounds below the number of chains of consecutive prime
powers with sum at most `x`. A longest initial chain of length `M` contains at least `M² / 2`
chains, so it suffices to bound `M` below. For that, every prime `p_n` with `n ≥ 7`, counting
from `p_1 = 2`, satisfies `p_n ≤ n (log (n - 1) + 2 log log (n + 1))`.

The bound for `p_n` comes from a table of prime counts up to 8192 and, beyond, from lower
bounds `θ(t) ≥ (1 - δ) t` for Chebyshev's function at `t = p_n`: Chebyshev's explicit estimate
for `log t ≤ 37`, a signed sum of logarithms of factorials for `37 ≤ log t ≤ 400`, and Dusart's
bound with Kadiri's zero-free region for `log t ≥ 399`. The signed sum uses the divisor lists
and moment estimates of `MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope`, with its
floor-sum majorant checked below 262144 in short blocks.

## Reference

Sara Moore and Jonathan P. Sorenson, *Explicit Bounds and Parallel Algorithms for Counting
Multiply Gleeful Numbers*, INTEGERS 26 (2026), Article A84, Theorem 2.
-/

-- Elaborate one declaration at a time, so that the block checks below never run together.
set_option Elab.async false

namespace MetaMathlibExt
namespace le_gleefulRepCount

open Real Finset Chebyshev
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)

/-! ### Chebyshev's function from a signed sum of logarithms of factorials -/

private lemma sqrt_mul_log_le {z : ℝ} (hz : 2 ^ 32 ≤ z) : √z * log z ≤ 0.0004 * z := by
  have hs : √((2 : ℝ) ^ 32) = 65536 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have he : exp 2 ≤ (2 : ℝ) ^ 32 := by
    have h : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_lt_three, exp_pos 1]
  have h := log_div_sqrt_antitoneOn he (he.trans hz) hz
  change log z / √z ≤ log (2 ^ 32) / √(2 ^ 32) at h
  have hz₀ : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hr : 0 < √z := sqrt_pos.mpr hz₀
  rw [hs, log_pow] at h
  have hl : log z ≤ 0.0004 * √z := (div_le_iff₀ hr).mp (h.trans (by
    push_cast
    linarith [log_two_lt_d9]))
  nlinarith only [mul_le_mul_of_nonneg_left hl hr.le, mul_self_sqrt hz₀.le]

private lemma sqrt_mul_log_le_tiny {z : ℝ} (hz : 2 ^ 52 ≤ z) : √z * log z ≤ 0.000001 * z := by
  have hs : √((2 : ℝ) ^ 52) = 67108864 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have he : exp 2 ≤ (2 : ℝ) ^ 52 := by
    have h : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_lt_three, exp_pos 1]
  have h := log_div_sqrt_antitoneOn he (he.trans hz) hz
  change log z / √z ≤ log (2 ^ 52) / √(2 ^ 52) at h
  have hz₀ : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hr : 0 < √z := sqrt_pos.mpr hz₀
  rw [hs, log_pow] at h
  have hl : log z ≤ 0.000001 * √z := (div_le_iff₀ hr).mp (h.trans (by
    push_cast
    linarith [log_two_lt_d9]))
  nlinarith only [mul_le_mul_of_nonneg_left hl hr.le, mul_self_sqrt hz₀.le]

-- Stirling's lower bound, and the upper bound from the decreasing Stirling sequence.
private lemma log_factorial_bounds {n : ℕ} (hn : 1 ≤ n) :
    n * log n - n ≤ log (n.factorial : ℝ) ∧
      log (n.factorial : ℝ) ≤ n * log n - n + (log n / 2 + 1) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · have h := Stirling.le_log_factorial_stirling (n := n) (by omega)
    have h₁ : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
    have h₂ : 0 ≤ log (2 * π) := log_nonneg (by linarith [pi_gt_three])
    linarith
  · have hs : Stirling.stirlingSeq n ≤ exp 1 / √2 := by
      rw [← Stirling.stirlingSeq_one]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    have hpos : 0 < √(2 * n : ℝ) * (n / exp 1) ^ n := by positivity
    have hS : 0 < Stirling.stirlingSeq n := by
      unfold Stirling.stirlingSeq
      exact div_pos (by exact_mod_cast Nat.factorial_pos n) hpos
    have heq : Stirling.stirlingSeq n * (√(2 * n : ℝ) * (n / exp 1) ^ n) = n.factorial := by
      unfold Stirling.stirlingSeq
      rw [div_mul_cancel₀ _ hpos.ne']
    have h₁ := log_le_log hS hs
    rw [log_div (exp_pos 1).ne' (by positivity), log_exp, log_sqrt (by norm_num)] at h₁
    rw [← heq, log_mul hS.ne' hpos.ne', log_mul (by positivity) (by positivity), log_pow,
      log_div hn₀.ne' (exp_pos 1).ne', log_exp, log_sqrt (by positivity),
      log_mul (by norm_num) hn₀.ne']
    linarith

-- Move the Stirling bounds from the integer part to the real argument.
private lemma log_factorial_floor {x : ℝ} (hx : 1 ≤ x) :
    x * log x - x - (log x + 2) ≤ log (⌊x⌋₊.factorial : ℝ) ∧
      log (⌊x⌋₊.factorial : ℝ) ≤ x * log x - x + (log x + 2) := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hx₀ : 0 < x := by linarith
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx₀.le
  have hlt := Nat.lt_floor_add_one x
  obtain ⟨lo, up⟩ := log_factorial_bounds hn
  generalize ⌊x⌋₊ = n at *
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  have hlogx := log_nonneg hx
  have hlogn : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  have hmono := log_le_log hn₀ hle
  have hr : log (x / n) = log x - log n := log_div hx₀.ne' hn₀.ne'
  have t₁ := log_le_sub_one_of_pos (div_pos hx₀ hn₀)
  have t₂ := one_sub_inv_le_log_of_pos (div_pos hx₀ hn₀)
  rw [hr] at t₁ t₂
  rw [inv_div] at t₂
  have e₁ : (n : ℝ) * (x / n - 1) = x - n := by field_simp
  have e₂ : x * (1 - n / x) = x - n := by field_simp
  have u₁ := mul_le_mul_of_nonneg_left t₁ hn₀.le
  have u₂ := mul_le_mul_of_nonneg_left t₂ hx₀.le
  rw [e₁] at u₁
  rw [e₂] at u₂
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (show x - n ≤ 1 by linarith) hlogx]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hle) hlogn]

private lemma log_factorial_eq_sum (N : ℕ) :
    log (N.factorial : ℝ) = ∑ n ∈ Ioc 0 N, log (n : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos N).ne'), ih,
      sum_Ioc_succ_top (Nat.zero_le N), add_comm]

private lemma log_factorial_floor_div (y : ℝ) (d : ℕ) :
    log (⌊y / d⌋₊.factorial : ℝ) =
      ∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k * ((⌊y⌋₊ / k / d : ℕ) : ℝ) := by
  have hcomm (k : ℕ) : ⌊y⌋₊ / d / k = ⌊y⌋₊ / k / d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hexp : log ((⌊y⌋₊ / d).factorial : ℝ) =
      ∑ k ∈ Ioc 0 (⌊y⌋₊ / d), vonMangoldt k * (((⌊y⌋₊ / d) / k : ℕ) : ℝ) := by
    calc
      _ = ∑ n ∈ Ioc 0 (⌊y⌋₊ / d), log (n : ℝ) := log_factorial_eq_sum _
      _ = ∑ n ∈ Ioc 0 (⌊y⌋₊ / d),
          (vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
        simp only [ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.log_apply]
      _ = _ := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum _ _
  rw [Nat.floor_div_natCast, hexp]
  refine sum_subset_zero_on_sdiff (Ioc_subset_Ioc_right (Nat.div_le_self _ _))
    (fun k hk ↦ ?_) (fun k _ ↦ by rw [hcomm])
  obtain ⟨hk, hk'⟩ := mem_sdiff.mp hk
  have hlt : ⌊y⌋₊ / d < k := by
    by_contra hle
    exact hk' (mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, not_lt.mp hle⟩)
  rw [← hcomm, Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero]

/-- Sum over a list of the logarithms of the factorials of `⌊y / d⌋₊`. -/
private noncomputable def logF (l : List ℕ) (y : ℝ) : ℝ :=
  (l.map fun d : ℕ ↦ log (⌊y / d⌋₊.factorial : ℝ)).sum

private lemma logF_eq (l : List ℕ) (y : ℝ) :
    logF l y =
      ∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k * (LogPrimeEnvelope.floors l (⌊y⌋₊ / k) : ℝ) := by
  induction l with
  | nil => simp [logF, LogPrimeEnvelope.floors]
  | cons d l ih =>
    have hf (u : ℕ) : LogPrimeEnvelope.floors (d :: l) u =
        ((u / d : ℕ) : ℤ) + LogPrimeEnvelope.floors l u := rfl
    have hL : logF (d :: l) y = log (⌊y / d⌋₊.factorial : ℝ) + logF l y := rfl
    simp only [hL, hf, Int.cast_add, Int.cast_natCast, mul_add, sum_add_distrib]
    rw [log_factorial_floor_div y d, ih]

private lemma floors_bounds (l : List ℕ) (hl : ∀ d ∈ l, 0 < d) (u : ℕ) :
    (LogPrimeEnvelope.floors l u : ℝ) ≤ u * LogPrimeEnvelope.weight l ∧
      (u : ℝ) * LogPrimeEnvelope.weight l ≤ LogPrimeEnvelope.floors l u + l.length := by
  induction l with
  | nil => simp [LogPrimeEnvelope.floors, LogPrimeEnvelope.weight]
  | cons d l ih =>
    obtain ⟨h₁, h₂⟩ := ih fun e he ↦ hl e (List.mem_cons_of_mem _ he)
    have hd' := hl d List.mem_cons_self
    have hd : (0 : ℝ) < d := by exact_mod_cast hd'
    have a₁ : ((u / d : ℕ) : ℝ) ≤ u / d := Nat.cast_div_le
    have a₂ : (u : ℝ) < ((u / d : ℕ) : ℝ) * d + d := by
      exact_mod_cast Nat.lt_div_mul_add (a := u) hd'
    have a₃ : (u : ℝ) / d ≤ ((u / d : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hd]
      linarith
    have hf : LogPrimeEnvelope.floors (d :: l) u =
        ((u / d : ℕ) : ℤ) + LogPrimeEnvelope.floors l u := rfl
    have hw : LogPrimeEnvelope.weight (d :: l) = 1 / d + LogPrimeEnvelope.weight l := rfl
    rw [hf, hw, List.length_cons, Int.cast_add, Int.cast_natCast, Nat.cast_succ, mul_add,
      mul_one_div]
    constructor <;> linarith

private lemma countSteps_nonneg (l : List ℕ) (u : ℕ) : 0 ≤ LogPrimeEnvelope.countSteps l u := by
  induction l with
  | nil => simp [LogPrimeEnvelope.countSteps]
  | cons t l ih =>
    have hc : LogPrimeEnvelope.countSteps (t :: l) u =
        (if t ≤ u then 1 else 0) + LogPrimeEnvelope.countSteps l u := rfl
    rw [hc]
    split <;> omega

-- Sixteen short blocks, checked one at a time, cover the arguments below 262144.
set_option maxRecDepth 30000 in
private lemma good_0 : LogPrimeEnvelope.good 0 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_1 : LogPrimeEnvelope.good 16384 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_2 : LogPrimeEnvelope.good 32768 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_3 : LogPrimeEnvelope.good 49152 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_4 : LogPrimeEnvelope.good 65536 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_5 : LogPrimeEnvelope.good 81920 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_6 : LogPrimeEnvelope.good 98304 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_7 : LogPrimeEnvelope.good 114688 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_8 : LogPrimeEnvelope.good 131072 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_9 : LogPrimeEnvelope.good 147456 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_10 : LogPrimeEnvelope.good 163840 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_11 : LogPrimeEnvelope.good 180224 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_12 : LogPrimeEnvelope.good 196608 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_13 : LogPrimeEnvelope.good 212992 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_14 : LogPrimeEnvelope.good 229376 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

set_option maxRecDepth 30000 in
private lemma good_15 : LogPrimeEnvelope.good 245760 16384 LogPrimeEnvelope.pos LogPrimeEnvelope.neg
    LogPrimeEnvelope.steps = true := by
  decide +kernel

private lemma signed_floors_le_small {u : ℕ} (hu : u < 262144) :
    LogPrimeEnvelope.floors LogPrimeEnvelope.pos u -
        LogPrimeEnvelope.floors LogPrimeEnvelope.neg u ≤
      1 + LogPrimeEnvelope.countSteps LogPrimeEnvelope.steps u := by
  by_cases h0 : u < 16384
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_0 (by omega) (by omega)
  by_cases h1 : u < 32768
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_1 (by omega) (by omega)
  by_cases h2 : u < 49152
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_2 (by omega) (by omega)
  by_cases h3 : u < 65536
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_3 (by omega) (by omega)
  by_cases h4 : u < 81920
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_4 (by omega) (by omega)
  by_cases h5 : u < 98304
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_5 (by omega) (by omega)
  by_cases h6 : u < 114688
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_6 (by omega) (by omega)
  by_cases h7 : u < 131072
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_7 (by omega) (by omega)
  by_cases h8 : u < 147456
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_8 (by omega) (by omega)
  by_cases h9 : u < 163840
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_9 (by omega) (by omega)
  by_cases h10 : u < 180224
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_10 (by omega) (by omega)
  by_cases h11 : u < 196608
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_11 (by omega) (by omega)
  by_cases h12 : u < 212992
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_12 (by omega) (by omega)
  by_cases h13 : u < 229376
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_13 (by omega) (by omega)
  by_cases h14 : u < 245760
  · exact LogPrimeEnvelope.comparison (by decide) (by decide) good_14 (by omega) (by omega)
  exact LogPrimeEnvelope.comparison (by decide) (by decide) good_15 (by omega) (by omega)

-- The step majorant holds below 262144; above, the floor sums differ by at most 1430.
private lemma signed_floors_le (u : ℕ) :
    LogPrimeEnvelope.floors LogPrimeEnvelope.pos u -
        LogPrimeEnvelope.floors LogPrimeEnvelope.neg u ≤
      1 + LogPrimeEnvelope.countSteps LogPrimeEnvelope.steps u +
        1429 * LogPrimeEnvelope.countSteps [262144] u := by
  have h₀ := countSteps_nonneg [262144] u
  have h₁ := countSteps_nonneg LogPrimeEnvelope.steps u
  by_cases hu₁ : u < 262144
  · have := signed_floors_le_small hu₁
    omega
  have h262 : 262144 ≤ u := by omega
  have hc : LogPrimeEnvelope.countSteps [262144] u = 1 := by
    simp [LogPrimeEnvelope.countSteps, h262]
  have hp := (floors_bounds LogPrimeEnvelope.pos
    (fun d hd ↦ (LogPrimeEnvelope.pos_bounds d hd).1) u).1
  have hm := (floors_bounds LogPrimeEnvelope.neg
    (fun d hd ↦ (LogPrimeEnvelope.neg_bounds d hd).1) u).2
  rw [LogPrimeEnvelope.lengths.2.1] at hm
  push_cast at hm
  have hmass := mul_le_mul_of_nonneg_left LogPrimeEnvelope.mass_bounds.2
    (Nat.cast_nonneg (α := ℝ) u)
  have hF : ((LogPrimeEnvelope.floors LogPrimeEnvelope.pos u -
      LogPrimeEnvelope.floors LogPrimeEnvelope.neg u : ℤ) : ℝ) ≤ 1430 := by
    push_cast
    linarith
  have hF' : LogPrimeEnvelope.floors LogPrimeEnvelope.pos u -
      LogPrimeEnvelope.floors LogPrimeEnvelope.neg u ≤ 1430 := by exact_mod_cast hF
  omega

private lemma sum_vonMangoldt_countSteps (l : List ℕ) (hl : ∀ d ∈ l, 0 < d) (y : ℝ) :
    ∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k * (LogPrimeEnvelope.countSteps l (⌊y⌋₊ / k) : ℝ) =
      (l.map fun d : ℕ ↦ ψ (y / d)).sum := by
  induction l with
  | nil => simp [LogPrimeEnvelope.countSteps]
  | cons d l ih =>
    have hd := hl d List.mem_cons_self
    have hone : ∑ k ∈ Ioc 0 ⌊y⌋₊, vonMangoldt k * (if d ≤ ⌊y⌋₊ / k then (1 : ℝ) else 0) =
        ψ (y / d) := by
      rw [psi, Nat.floor_div_natCast]
      refine (sum_subset_zero_on_sdiff (Ioc_subset_Ioc_right (Nat.div_le_self _ _))
        (fun k hk ↦ ?_) fun k hk ↦ ?_).symm
      · obtain ⟨hk, hk'⟩ := mem_sdiff.mp hk
        obtain ⟨hk₀, -⟩ := mem_Ioc.mp hk
        have hlt : ⌊y⌋₊ / d < k := by
          by_contra hle
          exact hk' (mem_Ioc.mpr ⟨hk₀, not_lt.mp hle⟩)
        have hn : ¬ d ≤ ⌊y⌋₊ / k := by
          rw [Nat.le_div_iff_mul_le hk₀, Nat.mul_comm, ← Nat.le_div_iff_mul_le hd]
          omega
        simp [hn]
      · obtain ⟨hk₀, hk⟩ := mem_Ioc.mp hk
        have hy : d ≤ ⌊y⌋₊ / k := by
          rw [Nat.le_div_iff_mul_le hk₀, Nat.mul_comm, ← Nat.le_div_iff_mul_le hd]
          exact hk
        simp [hy]
    have hc (u : ℕ) : LogPrimeEnvelope.countSteps (d :: l) u =
        (if d ≤ u then 1 else 0) + LogPrimeEnvelope.countSteps l u := rfl
    simp only [hc, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_add,
      sum_add_distrib, List.map_cons, List.sum_cons]
    rw [hone, ih fun e he ↦ hl e (List.mem_cons_of_mem _ he)]

private lemma signed_logF_le (y : ℝ) :
    logF LogPrimeEnvelope.pos y - logF LogPrimeEnvelope.neg y ≤
      ψ y + (LogPrimeEnvelope.steps.map fun d : ℕ ↦ ψ (y / d)).sum +
        1429 * ψ (y / 262144) := by
  have h₁ := sum_vonMangoldt_countSteps LogPrimeEnvelope.steps
    (fun d hd ↦ (LogPrimeEnvelope.steps_bounds d hd).1) y
  have h₂ := sum_vonMangoldt_countSteps [262144] (by simp) y
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Nat.cast_ofNat] at h₂
  rw [logF_eq, logF_eq, ← sum_sub_distrib, ← h₁,
    ← h₂, mul_sum, psi, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun k _ ↦ ?_
  have h := signed_floors_le (⌊y⌋₊ / k)
  have h' : (LogPrimeEnvelope.floors LogPrimeEnvelope.pos (⌊y⌋₊ / k) : ℝ) -
      LogPrimeEnvelope.floors LogPrimeEnvelope.neg (⌊y⌋₊ / k) ≤
      1 + LogPrimeEnvelope.countSteps LogPrimeEnvelope.steps (⌊y⌋₊ / k) +
        1429 * LogPrimeEnvelope.countSteps [262144] (⌊y⌋₊ / k) := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left h' (vonMangoldt_nonneg (n := k))]

private lemma logF_near (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d ∧ d ≤ 5738) {y : ℝ}
    (hy : 5738 ≤ y) :
    y * ((log y - 1) * LogPrimeEnvelope.weight l - LogPrimeEnvelope.logWeight l) -
        l.length * (log y + 2) ≤ logF l y ∧
      logF l y ≤ y * ((log y - 1) * LogPrimeEnvelope.weight l -
        LogPrimeEnvelope.logWeight l) + l.length * (log y + 2) := by
  induction l with
  | nil => simp [LogPrimeEnvelope.weight, LogPrimeEnvelope.logWeight, logF]
  | cons d l ih =>
    obtain ⟨lo, up⟩ := ih fun e he ↦ hl e (List.mem_cons_of_mem _ he)
    obtain ⟨hd, hd'⟩ := hl d List.mem_cons_self
    have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h₂ : (d : ℝ) ≤ 5738 := by exact_mod_cast hd'
    have hd₀ : (0 : ℝ) < d := by linarith
    have hy₀ : 0 < y := by linarith
    obtain ⟨lo', up'⟩ := log_factorial_floor ((one_le_div hd₀).mpr (h₂.trans hy))
    rw [log_div hy₀.ne' hd₀.ne'] at lo' up'
    have hd₁ := log_nonneg h₁
    have hlog : log (y / d) ≤ log y := log_le_log (by positivity) (div_le_self hy₀.le h₁)
    rw [log_div hy₀.ne' hd₀.ne'] at hlog
    have he : y * ((log y - 1) * (1 / d + LogPrimeEnvelope.weight l) -
        (log d / d + LogPrimeEnvelope.logWeight l)) =
        (y / d * (log y - log d) - y / d) +
          y * ((log y - 1) * LogPrimeEnvelope.weight l - LogPrimeEnvelope.logWeight l) := by
      field_simp
      ring
    have hw : LogPrimeEnvelope.weight (d :: l) = 1 / d + LogPrimeEnvelope.weight l := rfl
    have hW : LogPrimeEnvelope.logWeight (d :: l) =
        log d / d + LogPrimeEnvelope.logWeight l := rfl
    have hf : logF (d :: l) y = log (⌊y / d⌋₊.factorial : ℝ) + logF l y := rfl
    rw [hw, hW, hf, he, List.length_cons]
    push_cast
    constructor <;> nlinarith

private lemma signed_logF_ge {y : ℝ} (hy : 10 ^ 16 ≤ y) (hy' : log y ≤ 400) :
    0.9997 * y ≤ logF LogPrimeEnvelope.pos y - logF LogPrimeEnvelope.neg y := by
  have hp := (logF_near _ LogPrimeEnvelope.pos_bounds (by linarith : 5738 ≤ y)).1
  have hm := (logF_near _ LogPrimeEnvelope.neg_bounds (by linarith : 5738 ≤ y)).2
  rw [LogPrimeEnvelope.lengths.1] at hp
  rw [LogPrimeEnvelope.lengths.2.1] at hm
  push_cast at hp hm
  have hmass := LogPrimeEnvelope.mass_bounds
  have hlog : 0 ≤ log y := log_nonneg (by linarith)
  have hmain : 0.99977 ≤ (log y - 1) * (LogPrimeEnvelope.weight LogPrimeEnvelope.pos -
      LogPrimeEnvelope.weight LogPrimeEnvelope.neg) +
      (LogPrimeEnvelope.logWeight LogPrimeEnvelope.neg -
        LogPrimeEnvelope.logWeight LogPrimeEnvelope.pos) := by
    nlinarith only [hmass.1, hmass.2, hlog, hy', LogPrimeEnvelope.logWeight_bound]
  have := mul_le_mul_of_nonneg_left hmain (show 0 ≤ y by linarith)
  nlinarith only [this, hp, hm, hy, hy']

private lemma sum_psi_le (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d ∧ d ≤ 1310720) {y : ℝ}
    (hy : 10 ^ 16 ≤ y) :
    (l.map fun d : ℕ ↦ ψ (y / d)).sum ≤ 1.12 * y * LogPrimeEnvelope.weight l := by
  induction l with
  | nil => simp [LogPrimeEnvelope.weight]
  | cons d l ih =>
    have ih' := ih fun e he ↦ hl e (List.mem_cons_of_mem _ he)
    obtain ⟨h₁, h₂⟩ := hl d List.mem_cons_self
    have h₁' : (1 : ℝ) ≤ d := by exact_mod_cast h₁
    have h₂' : (d : ℝ) ≤ 1310720 := by exact_mod_cast h₂
    have hz : (2 : ℝ) ^ 32 ≤ y / d := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hθ := (ExplicitPrimeEstimates.theta_bounds_of_65536_le (y / d) (by linarith)).1
    have hψ := psi_sub_theta_le (x := y / d) (by linarith)
    have hs := sqrt_mul_log_le hz
    have hw : LogPrimeEnvelope.weight (d :: l) = 1 / d + LogPrimeEnvelope.weight l := rfl
    rw [List.map_cons, List.sum_cons, hw, mul_add, mul_one_div]
    have : ψ (y / d) ≤ 1.12 * y / d := by
      rw [mul_div_assoc]
      nlinarith only [hθ, hψ, hs, hz]
    linarith

private lemma theta_ge {y : ℝ} (hy : 10 ^ 16 ≤ y) (hy' : log y ≤ 400) :
    0.987 * y ≤ θ y := by
  have h₁ := sum_psi_le LogPrimeEnvelope.steps LogPrimeEnvelope.steps_bounds hy
  have hz : (2 : ℝ) ^ 32 ≤ y / 262144 := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hθ := (ExplicitPrimeEstimates.theta_bounds_of_65536_le (y / 262144) (by linarith)).1
  have hψ := psi_sub_theta_le (x := y / 262144) (by linarith)
  have hs := sqrt_mul_log_le hz
  have h₂ : ψ (y / 262144) ≤ 1.12 * (y / 262144) := by nlinarith only [hθ, hψ, hs, hz]
  have hcost := mul_le_mul_of_nonneg_left LogPrimeEnvelope.step_cost
    (show 0 ≤ 1.12 * y by linarith)
  have hψy := psi_sub_theta_le (x := y) (by linarith)
  have hsy := sqrt_mul_log_le_tiny (z := y) (by linarith)
  linarith only [signed_logF_ge hy hy', signed_logF_le y, h₁, h₂, hcost, hψy, hsy, hy]

/-! ### The `n`th prime from prime counts and lower bounds for Chebyshev's function -/

-- Each pair `(r, b)` records that at least `r` primes are at most `b`.
private def primeCounts : List (ℕ × ℕ) :=
  [(8, 19), (11, 31), (14, 43), (18, 61), (23, 83), (30, 113), (37, 157), (46, 199), (58, 271),
   (72, 359), (91, 467), (115, 631), (145, 829), (184, 1097), (232, 1459), (293, 1913),
   (368, 2503), (462, 3271), (587, 4273), (739, 5623), (935, 7333), (1028, 8191)]

set_option maxRecDepth 100000 in
private lemma primeCounts_le : ∀ b ∈ primeCounts, b.1 ≤ Nat.primeCounting b.2 := by
  have h : ∀ b ∈ primeCounts, b.2 < 363 ^ 2 ∧ b.1 ≤ (List.range (b.2 + 1)).countP
      (fun p ↦ ExplicitPrimeEstimates.primeFlag p == 1) := by
    decide +kernel
  intro b hb
  rw [ExplicitPrimeEstimates.primeCounting_eq_countP_primeFlag (h b hb).1]
  exact (h b hb).2

set_option maxRecDepth 100000 in
private lemma primeCounting_8192 : Nat.primeCounting 8192 = 1028 := by
  rw [ExplicitPrimeEstimates.primeCounting_eq_countP_primeFlag (by decide)]
  decide +kernel

set_option maxRecDepth 100000 in
private lemma primeCounts_cover : ∀ i, i < 1029 → 7 ≤ i → ∃ b ∈ primeCounts,
    i ≤ b.1 ∧ 3000 * b.2 ≤ i * (1013 * ((i - 1) ^ 3).log2 + 1386) := by
  decide +kernel

private lemma eight_thousand_lt {n : ℕ} (hn : 1029 ≤ n) : 8192 < Nat.nth Nat.Prime (n - 1) := by
  by_contra! h
  have hc : Nat.primeCounting (Nat.nth Nat.Prime (n - 1)) = n - 1 + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have := Nat.monotone_primeCounting h
  rw [hc, primeCounting_8192] at this
  omega

-- The chord of the logarithm from 2 to 8 has slope and value proportional to `log 2`.
private lemma chord_le_log {t : ℝ} (h₂ : 2 ≤ t) (h₈ : t ≤ 8) :
    log 2 * (1 + t) / 3 ≤ log t := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 8)) (show 0 ≤ (8 - t) / 6 by linarith)
    (show 0 ≤ (t - 2) / 6 by linarith) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (8 - t) / 6 * 2 + (t - 2) / 6 * 8 = t by ring,
    show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow] at h
  refine le_trans (le_of_eq ?_) h
  push_cast
  ring

private lemma nth_prime_le_small {n : ℕ} (hn : 7 ≤ n) (hn' : n ≤ 1028) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      n * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))) := by
  obtain ⟨b, hb, hr, hsize⟩ := primeCounts_cover n (by omega) hn
  have hp : Nat.nth Nat.Prime (n - 1) ≤ b.2 :=
    Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count
      (lt_of_lt_of_le (by omega : n - 1 < n) (hr.trans (primeCounts_le b hb))))
  have hpR : (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ b.2 := by exact_mod_cast hp
  have hnR : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hnR' : (n : ℝ) ≤ 1028 := by exact_mod_cast hn'
  set j := ((n - 1) ^ 3).log2
  have hsizeR : 3000 * (b.2 : ℝ) ≤ n * (1013 * j + 1386) := by exact_mod_cast hsize
  have hj : (j : ℝ) * log 2 ≤ 3 * log ((n : ℝ) - 1) := by
    have h : 2 ^ j ≤ (n - 1) ^ 3 := Nat.log2_self_le (pow_pos (by omega : 0 < n - 1) 3).ne'
    have h' : (2 : ℝ) ^ j ≤ ((n : ℝ) - 1) ^ 3 := by
      have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [← hc]
      exact_mod_cast h
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) h'
  have hmono : log ((n : ℝ) - 1) ≤ log ((n : ℝ) + 1) := log_le_log (by linarith) (by linarith)
  have h₂ : 2 ≤ log ((n : ℝ) + 1) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 3) (show (2 : ℝ) ^ 3 ≤ n + 1 by linarith)
    rw [log_pow] at h
    push_cast at h
    linarith [log_two_gt_d9]
  have h₈ : log ((n : ℝ) + 1) ≤ 8 := by
    have h := log_le_log (by linarith : (0 : ℝ) < n + 1)
      (show (n : ℝ) + 1 ≤ 2 ^ 11 by linarith)
    rw [log_pow] at h
    push_cast at h
    linarith [log_two_lt_d9]
  have hchord := chord_le_log h₂ h₈
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hlog : 0.231 * (j : ℝ) ≤ log ((n : ℝ) - 1) := by
    nlinarith only [hj, mul_nonneg hj₀ (show 0 ≤ log 2 - 0.693 by linarith [log_two_gt_d9])]
  have hloglog : 0.231 * (1 + 0.231 * (j : ℝ)) ≤ log (log ((n : ℝ) + 1)) := by
    refine le_trans ?_ hchord
    rw [mul_div_right_comm]
    exact mul_le_mul (by linarith [log_two_gt_d9]) (by linarith) (by positivity)
      (by linarith [log_two_gt_d9])
  have : (1013 * j + 1386) / 3000 ≤ log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1)) := by
    linarith
  nlinarith only [hpR, hsizeR, mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ n by linarith)]

-- A lower bound for theta at the prime passes to its index through `θ x ≤ π x * log x`.
private lemma nth_prime_le_of_theta {n : ℕ} (hn : 1029 ≤ n) {δ e r : ℝ} (hδ : δ < 1)
    (he : δ ≤ e * (1 - δ))
    (hθ : (1 - δ) * (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      Chebyshev.theta (Nat.nth Nat.Prime (n - 1) : ℝ))
    (hP : 1 < log (Nat.nth Nat.Prime (n - 1) : ℝ))
    (hr : (1 + r) * (log (log (Nat.nth Nat.Prime (n - 1) : ℝ)) + e) ≤
      r * log (Nat.nth Nat.Prime (n - 1) : ℝ))
    (hpos : 0 < log (Nat.nth Nat.Prime (n - 1) : ℝ) -
      log (log (Nat.nth Nat.Prime (n - 1) : ℝ)) - e)
    (h : δ * log (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      (1 - δ) * (log (log (Nat.nth Nat.Prime (n - 1) : ℝ)) - e - 0.001 - 2 * r)) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      n * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))) := by
  have hcount : Nat.primeCounting (Nat.nth Nat.Prime (n - 1)) = n :=
    (Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (n - 1)).trans (by omega)
  have hπ := hθ.trans (Chebyshev.theta_le_pi_mul_log' (Nat.nth Nat.Prime (n - 1) : ℝ))
  rw [Nat.floor_natCast, hcount] at hπ
  have hp : (0 : ℝ) < Nat.nth Nat.Prime (n - 1) := by
    exact_mod_cast (Nat.prime_nth_prime (n - 1)).pos
  generalize (Nat.nth Nat.Prime (n - 1) : ℝ) = p at *
  have hnR : (1029 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ
  have hP₀ : 0 < log p := by linarith
  have hloss : -e ≤ log (1 - δ) := by
    have h₁ := one_sub_inv_le_log_of_pos hδ'
    have h₂ : (1 - δ)⁻¹ ≤ 1 + e := by
      rw [inv_le_iff_one_le_mul₀ hδ']
      linarith
    linarith
  have hlogn : log p - log (log p) - e ≤ log n := by
    have h₁ := log_le_log (mul_pos hδ' hp) hπ
    rw [log_mul hδ'.ne' hp.ne', log_mul hn₀.ne' hP₀.ne'] at h₁
    linarith
  have hprev : log n - 0.001 ≤ log ((n : ℝ) - 1) := by
    have hn₁ : (0 : ℝ) < n - 1 := by linarith
    have h₁ := log_le_sub_one_of_pos (div_pos hn₀ hn₁)
    rw [log_div hn₀.ne' hn₁.ne'] at h₁
    have h₂ : (n : ℝ) / (n - 1) ≤ 1.001 := (div_le_iff₀ hn₁).mpr (by linarith)
    linarith
  have hloglog : log (log p) - r ≤ log (log ((n : ℝ) + 1)) := by
    set T := log p - log (log p) - e with hT
    have h₁ : T ≤ log ((n : ℝ) + 1) := hlogn.trans (log_le_log hn₀ (by linarith))
    refine le_trans ?_ (log_le_log hpos h₁)
    have h₂ := log_le_sub_one_of_pos (div_pos hP₀ hpos)
    rw [log_div hP₀.ne' hpos.ne'] at h₂
    have h₃ : log p / T ≤ 1 + r := (div_le_iff₀ hpos).mpr (by rw [hT]; linarith)
    linarith
  have hfactor : log p ≤ (1 - δ) * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))) := by
    have : log p + (log (log p) - e - 0.001 - 2 * r) ≤
        log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1)) := by linarith
    linarith [mul_le_mul_of_nonneg_left this hδ'.le]
  refine le_of_mul_le_mul_left ?_ hP₀
  calc
    log p * p ≤ ((1 - δ) * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1)))) * p :=
      mul_le_mul_of_nonneg_right hfactor hp.le
    _ = ((1 - δ) * p) * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))) := by ring
    _ ≤ (n * log p) * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))) := by
      refine mul_le_mul_of_nonneg_right hπ ?_
      exact (pos_of_mul_pos_right (hP₀.trans_le hfactor) hδ'.le).le
    _ = _ := by ring

-- For `log p` between `a` and `b` it suffices to compare numbers, using the tangent at `a`.
private lemma nth_prime_le_of_block {n : ℕ} (hn : 1029 ≤ n) (a b qa qb δ e r : ℝ)
    (hθ : (1 - δ) * (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      Chebyshev.theta (Nat.nth Nat.Prime (n - 1) : ℝ))
    (ha : a ≤ log (Nat.nth Nat.Prime (n - 1) : ℝ))
    (hb : log (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ b)
    (hq : qa ≤ log a ∧ log a ≤ qb)
    (hnum : 1 < a ∧ 0 ≤ δ ∧ δ < 1 ∧ δ ≤ e * (1 - δ) ∧ 0 < r ∧ 1 ≤ qb + e ∧
      (1 + r) * (qb + e) ≤ r * a ∧ δ * b ≤ (1 - δ) * (qa - e - 0.001 - 2 * r)) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      n * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))) := by
  obtain ⟨ha₁, hδ₀, hδ, he, hr₀, hqe, hr, h⟩ := hnum
  have ha₀ : 0 < a := by linarith
  have hP₀ : 0 < log (Nat.nth Nat.Prime (n - 1) : ℝ) := ha₀.trans_le ha
  have hlo := log_le_log ha₀ ha
  have hup := log_le_sub_one_of_pos (div_pos hP₀ ha₀)
  rw [log_div hP₀.ne' ha₀.ne'] at hup
  have hslope : (1 + r) / a ≤ r := (div_le_iff₀ ha₀).mpr (by nlinarith only [hr, hqe, hr₀])
  have hr' : (1 + r) * (log (log (Nat.nth Nat.Prime (n - 1) : ℝ)) + e) ≤
      r * log (Nat.nth Nat.Prime (n - 1) : ℝ) := by
    generalize log (Nat.nth Nat.Prime (n - 1) : ℝ) = P at *
    calc
      (1 + r) * (log P + e) ≤ (1 + r) * (qb + e + (P / a - 1)) :=
        mul_le_mul_of_nonneg_left (by linarith [hq.2]) (by linarith)
      _ = (1 + r) * (qb + e) + (1 + r) / a * (P - a) := by field_simp
      _ ≤ r * a + r * (P - a) :=
        add_le_add hr (mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr ha))
      _ = r * P := by ring
  refine nth_prime_le_of_theta hn hδ he hθ (ha₁.trans_le ha) hr' ?_ ?_
  · have he₀ : 0 ≤ e := nonneg_of_mul_nonneg_left (hδ₀.trans he) (sub_pos.mpr hδ)
    have : 0 ≤ log (log (Nat.nth Nat.Prime (n - 1) : ℝ)) := log_nonneg (ha₁.le.trans ha)
    nlinarith only [hr', hP₀, hr₀, this, he₀]
  · refine (mul_le_mul_of_nonneg_left hb hδ₀).trans (h.trans ?_)
    have := sub_pos.mpr hδ
    gcongr
    linarith [hq.1]

private lemma theta_ge_of_8192_le {x : ℝ} (hx : 8192 ≤ x) :
    (1 - 0.114) * x ≤ Chebyshev.theta x := by
  have hs : √(8100 : ℝ) = 90 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have hl : log 8100 ≤ 13 * log 2 := by
    have h := log_le_log (by norm_num) (by norm_num : (8100 : ℝ) ≤ 2 ^ 13)
    simpa only [log_pow, Nat.cast_ofNat] using h
  have he : exp 2 ≤ (8100 : ℝ) := by
    have h : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_lt_three, exp_pos 1]
  have hx' : (8100 : ℝ) ≤ x := by linarith
  have h := log_div_sqrt_antitoneOn he (he.trans hx') hx'
  change log x / √x ≤ log 8100 / √8100 at h
  have hx₀ : 0 < x := by linarith
  have hr : 0 < √x := sqrt_pos.mpr hx₀
  rw [hs] at h
  have hlog : log x ≤ 0.10013 * √x := (div_le_iff₀ hr).mp (h.trans (by
    linarith [log_two_lt_d9]))
  have hroot : 90 ≤ √x := by rw [← hs]; exact sqrt_le_sqrt hx'
  have hsq := mul_self_sqrt hx₀.le
  have hlog₀ : 0 ≤ log x := log_nonneg (by linarith)
  have hlog₂ := mul_self_le_mul_self hlog₀ hlog
  have hθ := (ExplicitPrimeEstimates.theta_bounds x (by linarith)).2
  nlinarith only [hθ, hlog, hlog₂, hsq, hroot, hx, mul_le_mul_of_nonneg_right hroot hr.le]

private lemma theta_ge_of_two_pow_le {x : ℝ} (hx : 2 ^ 24 ≤ x) :
    (1 - 0.0797) * x ≤ Chebyshev.theta x := by
  have hs : √((2 : ℝ) ^ 24) = 4096 := by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have he : exp 2 ≤ (2 : ℝ) ^ 24 := by
    have h : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    nlinarith [exp_one_lt_three, exp_pos 1]
  have h := log_div_sqrt_antitoneOn he (he.trans hx) hx
  change log x / √x ≤ log (2 ^ 24) / √(2 ^ 24) at h
  have hx₀ : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hr : 0 < √x := sqrt_pos.mpr hx₀
  rw [hs, log_pow] at h
  have hlog : log x ≤ 0.0041 * √x := (div_le_iff₀ hr).mp (h.trans (by
    push_cast
    linarith [log_two_lt_d9]))
  have hroot : 4096 ≤ √x := by rw [← hs]; exact sqrt_le_sqrt hx
  have hsq := mul_self_sqrt hx₀.le
  have hlog₀ : 0 ≤ log x := log_nonneg (by linarith)
  have hlog₂ := mul_self_le_mul_self hlog₀ hlog
  have hθ := (ExplicitPrimeEstimates.theta_bounds x (by linarith)).2
  nlinarith only [hθ, hlog, hlog₂, hsq, hroot, hx, mul_le_mul_of_nonneg_right hroot hr.le]

-- Dusart's error term is `ε x` with `ε * log x ≤ 3.2` once `log x ≥ 399`.
private lemma theta_ge_tail {x : ℝ} (hx : 0 < x) (hx' : 399 ≤ log x) :
    ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 0.0081 ∧ ε * log x ≤ 3.2 ∧ (1 - ε) * x ≤ Chebyshev.theta x := by
  let X := √(log x / 5.69693)
  have hXsq : X ^ 2 = log x / 5.69693 := sq_sqrt (by positivity)
  have hX : 8.36 ≤ X := le_sqrt_of_sq_le (by
    rw [le_div_iff₀ (by norm_num)]
    norm_num
    linarith)
  have hX₀ : 0 < X := by linarith
  have hzero : ∀ s : ℂ, 2 * π ≤ |s.im| →
      1 - 1 / (5.69693 * log |s.im|) ≤ s.re → riemannZeta s ≠ 0 :=
    fun s hs ↦ kadiri_zero_free_region_refined s (by linarith [pi_gt_three])
  have h := (le_max_left _ _).trans_lt (dusart2016_tail_theorem hzero x (by
    rw [← le_log_iff_exp_le hx, max_eq_left (by norm_num)]
    norm_num
    linarith))
  change _ < x * √(8 / π) * √X * exp (-X) at h
  have h₁ : √(8 / π) ≤ 1.6 := by
    rw [sqrt_le_left (by norm_num), div_le_iff₀ pi_pos]
    linarith [pi_gt_d2]
  have h₂ : √X ≤ X / 2.89 := by
    have hroot : 2.89 ≤ √X := le_sqrt_of_sq_le (by norm_num; linarith)
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [mul_self_sqrt hX₀.le, mul_le_mul_of_nonneg_left hroot (sqrt_nonneg X)]
  have h₃ : exp (-X) ≤ 40320 / X ^ 8 := by
    have h := pow_div_factorial_le_exp X hX₀.le 8
    rw [show (Nat.factorial 8 : ℝ) = 40320 by norm_num [Nat.factorial]] at h
    rw [exp_neg, ← inv_div]
    exact inv_anti₀ (by positivity) h
  let ε := √(8 / π) * √X * exp (-X)
  have hε₀ : 0 ≤ ε := by positivity
  have hε : ε ≤ 1.6 * (X / 2.89) * (40320 / X ^ 8) := by
    dsimp only [ε]
    gcongr
  have hε' : ε * log x ≤ 3.2 := by
    have hlog : log x = 5.69693 * X ^ 2 := by rw [hXsq]; field_simp
    have h₅ : (8.36 : ℝ) ^ 5 ≤ X ^ 5 := pow_le_pow_left₀ (by norm_num) hX 5
    rw [hlog]
    calc
      ε * (5.69693 * X ^ 2) ≤ 1.6 * (X / 2.89) * (40320 / X ^ 8) * (5.69693 * X ^ 2) := by
        gcongr
      _ = 1.6 / 2.89 * 40320 * 5.69693 / X ^ 5 := by field_simp
      _ ≤ 3.2 := by
        rw [div_le_iff₀ (by positivity)]
        norm_num at h₅ ⊢
        linarith
  refine ⟨ε, hε₀, ?_, hε', ?_⟩
  · nlinarith only [hε', hx', mul_le_mul_of_nonneg_left hx' hε₀]
  · have := (abs_lt.mp h).1
    dsimp only [ε]
    linarith

private lemma nth_prime_le_tail {n : ℕ} (hn : 1029 ≤ n)
    (hP : 399 ≤ log (Nat.nth Nat.Prime (n - 1) : ℝ)) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      n * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))) := by
  obtain ⟨ε, hε₀, hε₁, hε, hθ⟩ := theta_ge_tail
    (by exact_mod_cast (Nat.prime_nth_prime (n - 1)).pos) hP
  have hP₀ : 0 < log (Nat.nth Nat.Prime (n - 1) : ℝ) := by linarith
  have h256 : log 256 = 8 * log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, log_pow]
    norm_num
  have hlo := log_le_log (by norm_num : (0 : ℝ) < 256) ((by norm_num : (256 : ℝ) ≤ 399).trans hP)
  have hup := log_le_sub_one_of_pos (div_pos hP₀ (by norm_num : (0 : ℝ) < 256))
  rw [log_div hP₀.ne' (by norm_num)] at hup
  rw [h256] at hlo hup
  refine nth_prime_le_of_theta hn (e := 0.009) (r := 0.03) (by linarith) (by linarith) hθ
    (by linarith) ?_ ?_ ?_
  · linarith [log_two_lt_d9]
  · linarith [log_two_lt_d9]
  · refine hε.trans ?_
    nlinarith only [hlo, log_two_gt_d9, hε₀, hε₁]

private lemma nth_prime_le_large {n : ℕ} (hn : 1029 ≤ n)
    (theta_ge : ∀ y : ℝ, 10 ^ 16 ≤ y → log y ≤ 400 → 0.987 * y ≤ Chebyshev.theta y)
    (hp : 8192 < Nat.nth Nat.Prime (n - 1)) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      n * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))) := by
  have hpR : (8192 : ℝ) ≤ Nat.nth Nat.Prime (n - 1) := by exact_mod_cast hp.le
  have hp₀ : (0 : ℝ) < Nat.nth Nat.Prime (n - 1) := by linarith
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have l3 := log_three_gt_d9
  have l3' := log_three_lt_d9
  have l5 := log_five_gt_d9
  have l5' := log_five_lt_d9
  have hlog2 (j : ℕ) : log ((2 : ℝ) ^ j) = j * log 2 := log_pow _ _
  have l10 : log 10 = log 2 + log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have l36 : log 36 = 2 * log 2 + 2 * log 3 := by
    rw [show (36 : ℝ) = 2 ^ 2 * 3 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow, log_pow]
    norm_num
  rcases le_or_gt (Nat.nth Nat.Prime (n - 1) : ℝ) 65536 with h₁ | h₁
  · have hθ := theta_ge_of_8192_le hpR
    have lo : 9 ≤ log (Nat.nth Nat.Prime (n - 1) : ℝ) := by
      have h := log_le_log (by norm_num) ((by norm_num : (2 : ℝ) ^ 13 ≤ 8192).trans hpR)
      rw [hlog2] at h
      norm_num at h
      linarith
    have up : log (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ 11.1 := by
      have h := log_le_log hp₀ (h₁.trans (by norm_num : (65536 : ℝ) ≤ 2 ^ 16))
      rw [hlog2] at h
      norm_num at h
      linarith
    rcases le_total (log (Nat.nth Nat.Prime (n - 1) : ℝ)) 10 with h₂ | h₂
    · refine nth_prime_le_of_block hn 9 10 2.197 2.198 0.114 0.1287 0.349 hθ lo h₂ ?_ (by norm_num)
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
      push_cast
      constructor <;> linarith
    · refine nth_prime_le_of_block hn 10 11.1 2.302 2.303 0.114 0.1287 0.322 hθ h₂ up ?_
        (by norm_num)
      rw [l10]
      constructor <;> linarith
  rcases le_or_gt (log (Nat.nth Nat.Prime (n - 1) : ℝ)) 17 with h₂ | h₂
  · have hθ : (1 - 0.09) * (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
        Chebyshev.theta (Nat.nth Nat.Prime (n - 1) : ℝ) := by
      have := (ExplicitPrimeEstimates.theta_bounds_of_65536_le _ h₁.le).2
      linarith
    have lo : 10 ≤ log (Nat.nth Nat.Prime (n - 1) : ℝ) := by
      have h := log_le_log (by norm_num) ((by norm_num : (2 : ℝ) ^ 16 ≤ 65536).trans h₁.le)
      rw [hlog2] at h
      norm_num at h
      linarith
    rcases le_total (log (Nat.nth Nat.Prime (n - 1) : ℝ)) 15 with h₃ | h₃
    · refine nth_prime_le_of_block hn 10 15 2.302 2.303 0.09 0.099 0.317 hθ lo h₃ ?_ (by norm_num)
      rw [l10]
      constructor <;> linarith
    · refine nth_prime_le_of_block hn 15 17 2.708 2.709 0.09 0.099 0.231 hθ h₃ h₂ ?_ (by norm_num)
      rw [show (15 : ℝ) = 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num)]
      constructor <;> linarith
  rcases le_or_gt (log (Nat.nth Nat.Prime (n - 1) : ℝ)) 37 with h₃ | h₃
  · have hθ := theta_ge_of_two_pow_le (x := (Nat.nth Nat.Prime (n - 1) : ℝ)) (by
      rw [← log_le_log_iff (by norm_num) hp₀, hlog2]
      norm_num
      linarith)
    rcases le_total (log (Nat.nth Nat.Prime (n - 1) : ℝ)) 25 with h₄ | h₄
    · refine nth_prime_le_of_block hn 16 25 2.772 2.773 0.0797 0.0867 0.218 hθ (by linarith) h₄ ?_
        (by norm_num)
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, hlog2]
      push_cast
      constructor <;> linarith
    rcases le_total (log (Nat.nth Nat.Prime (n - 1) : ℝ)) 32 with h₅ | h₅
    · refine nth_prime_le_of_block hn 25 32 3.218 3.219 0.0797 0.0867 0.153 hθ h₄ h₅ ?_
        (by norm_num)
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, log_pow]
      push_cast
      constructor <;> linarith
    rcases le_total (log (Nat.nth Nat.Prime (n - 1) : ℝ)) 36 with h₆ | h₆
    · refine nth_prime_le_of_block hn 32 36 3.465 3.466 0.0797 0.0867 0.125 hθ h₅ h₆ ?_
        (by norm_num)
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, hlog2]
      push_cast
      constructor <;> linarith
    · refine nth_prime_le_of_block hn 36 37 3.583 3.584 0.0797 0.0867 0.114 hθ h₆ h₃ ?_
        (by norm_num)
      rw [l36]
      constructor <;> linarith
  rcases le_or_gt (log (Nat.nth Nat.Prime (n - 1) : ℝ)) 400 with h₄ | h₄
  · have hθ : (1 - 0.013) * (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
        Chebyshev.theta (Nat.nth Nat.Prime (n - 1) : ℝ) := by
      have := theta_ge (Nat.nth Nat.Prime (n - 1)) (by
        rw [← log_le_log_iff (by norm_num) hp₀, log_pow, l10]
        push_cast
        linarith) h₄
      linarith
    rcases le_total (log (Nat.nth Nat.Prime (n - 1) : ℝ)) 250 with h₅ | h₅
    · refine nth_prime_le_of_block hn 36 250 3.583 3.584 0.013 0.0132 0.112 hθ (by linarith) h₅ ?_
        (by norm_num)
      rw [l36]
      constructor <;> linarith
    · refine nth_prime_le_of_block hn 250 400 5.521 5.522 0.013 0.0132 0.023 hθ h₅ h₄ ?_
        (by norm_num)
      rw [show (250 : ℝ) = 2 * 5 ^ 3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
      push_cast
      constructor <;> linarith
  · exact nth_prime_le_tail hn (by linarith)

private lemma nth_prime_le (n : ℕ) (hn : 7 ≤ n) :
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      n * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))) := by
  rcases le_or_gt n 1028 with h | h
  · exact nth_prime_le_small hn h
  · exact nth_prime_le_large h (fun y hy hy' ↦ theta_ge hy hy') (eight_thousand_lt h)

/-! ### Counting chains -/

private lemma sum_succ_pow_le (k N : ℕ) :
    ((k : ℝ) + 1) * ∑ i ∈ Finset.range N, ((i : ℝ) + 1) ^ k ≤ ((N : ℝ) + 1) ^ (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add]
    push_cast
    have ht : (0 : ℝ) < N + 1 := by positivity
    have hc : ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) = 1 := mul_one_div_cancel ht.ne'
    have hb := one_add_mul_le_pow
      (show (-2 : ℝ) ≤ 1 / ((N : ℝ) + 1) by linarith [one_div_pos.mpr ht]) (k + 1)
    have h := mul_le_mul_of_nonneg_left hb (pow_nonneg ht.le (k + 1))
    have e₁ : ((N : ℝ) + 1) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * (1 / ((N : ℝ) + 1))) =
        ((N : ℝ) + 1) ^ (k + 1) + ((k : ℝ) + 1) * ((N : ℝ) + 1) ^ k := by
      calc
        _ = ((N : ℝ) + 1) ^ (k + 1) +
            ((k : ℝ) + 1) * ((N : ℝ) + 1) ^ k * (((N : ℝ) + 1) * (1 / ((N : ℝ) + 1))) := by
          rw [pow_succ]
          push_cast
          ring
        _ = _ := by rw [hc, mul_one]
    have e₂ : ((N : ℝ) + 1) ^ (k + 1) * (1 + 1 / ((N : ℝ) + 1)) ^ (k + 1) =
        ((N : ℝ) + 1 + 1) ^ (k + 1) := by
      rw [← mul_pow, mul_add, mul_one, hc]
    rw [e₁, e₂] at h
    linarith

private lemma log_two_le_log_log {y : ℝ} (hy : 6 ≤ y) : 0.7 ≤ log (log (y + 2)) := by
  have h₁ : 3 * log 2 ≤ log (y + 2) := by
    have h := log_le_log (by norm_num) (show (2 : ℝ) ^ 3 ≤ y + 2 by linarith)
    simpa only [log_pow, Nat.cast_ofNat] using h
  -- `2.0794 ^ 10 > 2 ^ 10.5`, so the double logarithm exceeds `log 2 * 1.05`.
  have h₂ : 21 / 20 * log 2 ≤ log (log (y + 2)) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 21)
      (show (2 : ℝ) ^ 21 ≤ (3 * log 2) ^ 20 from
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.079)
          (by linarith [log_two_gt_d9]) 20))
    rw [log_pow, log_pow] at h
    push_cast at h
    linarith [log_le_log (by linarith [log_two_gt_d9]) h₁]
  linarith [log_two_gt_d9]

-- The ratio of logarithms in `D` increases with the length.
private lemma ratio_mono {y m : ℝ} (hy : 6 ≤ y) (hm : y ≤ m) :
    log (y / 2) / (log y + 2 * log (log (y + 2))) ≤
      log (m / 2) / (log m + 2 * log (log (m + 2))) := by
  have hy₀ : 0 < y := by linarith
  have hm₀ : 0 < m := by linarith
  have hly : 0 < log y := log_pos (by linarith)
  have hlm := log_le_log hy₀ hm
  have hy₂ : log y ≤ log (y + 2) := log_le_log hy₀ (by linarith)
  have hm₂ : log (y + 2) ≤ log (m + 2) := log_le_log (by linarith) (by linarith)
  have hl₂ : 0 < log (y + 2) := hly.trans_le hy₂
  have hll := log_two_le_log_log hy
  have hll' := log_two_le_log_log (hy.trans hm)
  have hdiff : log (m + 2) - log (y + 2) ≤ log m - log y := by
    rw [← log_div (by positivity) (by positivity), ← log_div hm₀.ne' hy₀.ne']
    exact log_le_log (by positivity) ((div_le_div_iff₀ (by positivity) hy₀).mpr (by linarith))
  have hgap : log (y + 2) * (log (log (m + 2)) - log (log (y + 2))) ≤ log m - log y := by
    have h := log_le_sub_one_of_pos (div_pos (hl₂.trans_le hm₂) hl₂)
    rw [log_div (hl₂.trans_le hm₂).ne' hl₂.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hl₂.le
    rw [mul_sub (log (y + 2)) (_ / _), mul_div_cancel₀ _ hl₂.ne'] at h'
    linarith
  have hinc : 0 ≤ log (log (m + 2)) - log (log (y + 2)) :=
    sub_nonneg.mpr (log_le_log hl₂ hm₂)
  rw [log_div hy₀.ne' two_ne_zero, log_div hm₀.ne' two_ne_zero,
    div_le_div_iff₀ (by linarith) (by linarith)]
  have h₁ : (log y - log 2) * (log (log (m + 2)) - log (log (y + 2))) ≤ log m - log y :=
    (mul_le_mul_of_nonneg_right (by linarith [log_two_gt_d9]) hinc).trans hgap
  have h₂ : log m - log y ≤ (log m - log y) * (log (log (y + 2)) + log 2 / 2) := by
    nlinarith only [hlm, hll, log_two_gt_d9]
  nlinarith only [h₁, h₂]

private lemma count_ge_half_sq (k x M : ℕ) (hk : 1 < k)
    (hM : M ≤ Nat.findGreatest
      (fun m ↦ ∑ i ∈ Finset.range m, Nat.nth Nat.Prime i ^ k ≤ x) x) :
    (M : ℝ) ^ 2 / 2 ≤
      ({q : ℕ × ℕ | 0 < q.2 ∧
        ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ k ≤ x}.ncard : ℝ) := by
  refine le_trans ?_ (((card_consecutivePrimePowerSums_ge k hk).1 x).trans ?_)
  · gcongr
    exact Nat.cast_le.mpr hM
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  have hterm (n m i : ℕ) (hi : i < m)
      (h : ∑ i ∈ Finset.range m, Nat.nth Nat.Prime (n + i) ^ k ≤ x) : n + i + 2 ≤ x := by
    have h₁ := (Finset.single_le_sum (f := fun i ↦ Nat.nth Nat.Prime (n + i) ^ k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)).trans h
    exact (Nat.add_two_le_nth_prime (n + i)).trans
      ((Nat.le_self_pow (by omega) _).trans h₁)
  refine Set.ncard_le_ncard (fun q hq ↦ ?_) ?_
  · simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at hq ⊢
    exact ⟨by omega, hq.2⟩
  · refine (Finset.finite_toSet (Finset.range x ×ˢ Finset.range (x + 1))).subset fun q hq ↦ ?_
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
    have h₁ := hterm q.1 q.2 0 hq.1 hq.2
    have h₂ := hterm q.1 q.2 (q.2 - 1) (by have := hq.1; omega) hq.2
    omega

private lemma prime_le_index_mul
    (nth_prime_le : ∀ n : ℕ, 7 ≤ n → (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      n * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))))
    {M j : ℕ} (hM : 6 ≤ M) (hj : j ≤ M) :
    (Nat.nth Nat.Prime j : ℝ) ≤
      ((j : ℝ) + 1) * (log M + 2 * log (log ((M : ℝ) + 2))) := by
  have hMR : (6 : ℝ) ≤ M := by exact_mod_cast hM
  by_cases h : 6 ≤ j
  · have hjR : (6 : ℝ) ≤ j := by exact_mod_cast h
    have hjM : (j : ℝ) ≤ M := by exact_mod_cast hj
    have hp := nth_prime_le (j + 1) (by omega)
    rw [Nat.add_sub_cancel] at hp
    push_cast at hp
    rw [add_sub_cancel_right, add_assoc, one_add_one_eq_two] at hp
    refine hp.trans ?_
    have h₁ := log_le_log (by linarith) hjM
    have h₂ := log_le_log (log_pos (by linarith : (1 : ℝ) < j + 2))
      (log_le_log (by linarith) (by linarith : (j : ℝ) + 2 ≤ M + 2))
    gcongr
  · have hlog : 2 * log 2 ≤ log M := by
      have h := log_le_log (by norm_num) (show (2 : ℝ) ^ 2 ≤ M by linarith)
      simpa only [log_pow, Nat.cast_ofNat] using h
    have hΛ : 11 / 5 ≤ log M + 2 * log (log ((M : ℝ) + 2)) := by
      linarith [log_two_le_log_log hMR, log_two_gt_d9]
    have hp₅ : Nat.nth Nat.Prime 5 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hΛ (by positivity : (0 : ℝ) ≤ j + 1))
    have hj' : j < 6 := by omega
    interval_cases j <;> norm_num [hp₅]

private lemma mul_le_of_lt_sum
    (nth_prime_le : ∀ n : ℕ, 7 ≤ n → (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      n * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))))
    {k M x : ℕ} (hM : 6 ≤ M)
    (hx : x < ∑ i ∈ Finset.range (M + 1), Nat.nth Nat.Prime i ^ k) :
    ((k : ℝ) + 1) * x ≤
      (log M + 2 * log (log ((M : ℝ) + 2))) ^ k * ((M : ℝ) + 2) ^ (k + 1) := by
  have hMR : (6 : ℝ) ≤ M := by exact_mod_cast hM
  set Λ := log M + 2 * log (log ((M : ℝ) + 2)) with hΛ
  have hΛ₀ : 0 ≤ Λ := by
    linarith [log_two_le_log_log hMR, log_nonneg (by linarith : (1 : ℝ) ≤ M)]
  have hsum : (x : ℝ) ≤ Λ ^ k * ∑ i ∈ Finset.range (M + 1), ((i : ℝ) + 1) ^ k := by
    calc
      (x : ℝ) ≤ ∑ i ∈ Finset.range (M + 1), (Nat.nth Nat.Prime i : ℝ) ^ k := by
        exact_mod_cast hx.le
      _ ≤ ∑ i ∈ Finset.range (M + 1), Λ ^ k * ((i : ℝ) + 1) ^ k := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [← mul_pow, mul_comm Λ]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (prime_le_index_mul nth_prime_le hM (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) k
      _ = _ := by rw [Finset.mul_sum]
  have hpow := sum_succ_pow_le k (M + 1)
  push_cast at hpow
  rw [add_assoc (M : ℝ), one_add_one_eq_two] at hpow
  calc
    ((k : ℝ) + 1) * x ≤
        ((k : ℝ) + 1) * (Λ ^ k * ∑ i ∈ Finset.range (M + 1), ((i : ℝ) + 1) ^ k) := by gcongr
    _ = Λ ^ k * (((k : ℝ) + 1) * ∑ i ∈ Finset.range (M + 1), ((i : ℝ) + 1) ^ k) := by ring
    _ ≤ _ := by gcongr

-- Raising `x / ℓ ^ k ≤ (u / (k + 1)) ^ (k + 1) * (Λ / a) ^ k` to the power `2 / (k + 1)`.
private lemma rpow_bound (k : ℕ) {x ℓ u Λ a : ℝ} (hx : 0 < x) (hu : 0 < u) (hΛ : 0 < Λ)
    (ha : 0 < a) (hℓ : ((k : ℝ) + 1) * a ≤ ℓ) (h : ((k : ℝ) + 1) * x ≤ Λ ^ k * u ^ (k + 1)) :
    ((k : ℝ) + 1) ^ 2 * (x ^ (2 / ((k : ℝ) + 1)) / ℓ ^ (2 * (k : ℝ) / (k + 1))) ≤
      u ^ 2 * ((Λ / a) ^ ((k : ℝ) / (k + 1))) ^ 2 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hℓ₀ : 0 < ℓ := (mul_pos hk ha).trans_le hℓ
  have hbase : x / ℓ ^ k ≤ (u / (k + 1)) ^ (k + 1) * (Λ / a) ^ k := by
    calc
      x / ℓ ^ k ≤ x / (((k : ℝ) + 1) * a) ^ k := by gcongr
      _ = ((k : ℝ) + 1) * x / (((k : ℝ) + 1) ^ (k + 1) * a ^ k) := by
        rw [mul_pow, pow_succ]
        field_simp
      _ ≤ Λ ^ k * u ^ (k + 1) / (((k : ℝ) + 1) ^ (k + 1) * a ^ k) := by gcongr
      _ = _ := by
        rw [div_pow, div_pow, div_mul_div_comm, mul_comm (u ^ (k + 1))]
  have hpow := rpow_le_rpow (by positivity) hbase (show 0 ≤ 2 / ((k : ℝ) + 1) by positivity)
  have hexp : (k : ℝ) * (2 / ((k : ℝ) + 1)) = 2 * k / (k + 1) := by ring
  have hexp' : ((k + 1 : ℕ) : ℝ) * (2 / ((k : ℝ) + 1)) = (2 : ℕ) := by
    push_cast
    field_simp
  rw [div_rpow hx.le (by positivity), ← rpow_natCast_mul hℓ₀.le, hexp,
    mul_rpow (by positivity) (by positivity), ← rpow_natCast_mul (by positivity), hexp',
    rpow_natCast, ← rpow_natCast_mul (by positivity : 0 ≤ Λ / a), hexp] at hpow
  have hsq : ((Λ / a) ^ ((k : ℝ) / (k + 1))) ^ 2 = (Λ / a) ^ (2 * (k : ℝ) / (k + 1)) := by
    rw [← rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  rw [hsq]
  calc
    _ ≤ ((k : ℝ) + 1) ^ 2 * ((u / (k + 1)) ^ 2 * (Λ / a) ^ (2 * (k : ℝ) / (k + 1))) := by gcongr
    _ = _ := by field_simp

private lemma mul_log_half_le {k M x : ℕ} (hk : 1 < k) (hM : 6 ≤ M)
    (hx : ∑ i ∈ Finset.range M, Nat.nth Nat.Prime i ^ k ≤ x)
    (hx' : x < ∑ i ∈ Finset.range (M + 1), Nat.nth Nat.Prime i ^ k) :
    ((k : ℝ) + 1) * log ((M : ℝ) / 2) ≤ log x := by
  have hMR : (6 : ℝ) ≤ M := by exact_mod_cast hM
  have hl : 0 < log (M : ℝ) := log_pos (by linarith)
  have ha : 0 < log ((M : ℝ) / 2) := log_pos (by linarith)
  have h := (log_maxChainLength_bounds k M M x hk hM le_rfl hx hx').1
  have hk₀ : (0 : ℝ) < k + 1 := by positivity
  rw [one_div_div, div_mul_div_comm, lt_div_iff₀ (mul_pos hk₀ ha), mul_comm (log (x : ℝ))] at h
  exact (lt_of_mul_lt_mul_left h hl.le).le

private theorem le_count_of_nth_prime_le
    (nth_prime_le : ∀ n : ℕ, 7 ≤ n → (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      n * (log ((n : ℝ) - 1) + 2 * log (log ((n : ℝ) + 1))))
    (k M₀ x : ℕ) (hk : 1 < k) (hM₀ : 6 ≤ M₀)
    (hx : ∑ i ∈ Finset.range M₀, Nat.nth Nat.Prime i ^ k ≤ x) :
    let y : ℝ := M₀
    let κ : ℝ := k
    let D := (y / (y + 3)) *
      (Real.log (y / 2) / (Real.log y + 2 * Real.log (Real.log (y + 2)))) ^ (κ / (κ + 1))
    let L := (y - 1) / y * D ^ 2
    (κ + 1) ^ 2 / 2 * ((x : ℝ) ^ (2 / (κ + 1)) / Real.log x ^ (2 * κ / (κ + 1))) * L ≤
      ({q : ℕ × ℕ | 0 < q.2 ∧
        ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ k ≤ x}.ncard : ℝ) := by
  intro y κ D L
  have hlen : M₀ ≤ x := by
    refine le_trans ?_ hx
    simpa using Finset.card_nsmul_le_sum (Finset.range M₀) (fun i ↦ Nat.nth Nat.Prime i ^ k) 1
      fun i _ ↦ Nat.one_le_pow _ _ (Nat.prime_nth_prime i).pos
  obtain ⟨M, hMdef⟩ : ∃ M, M = Nat.findGreatest
    (fun m ↦ ∑ i ∈ Finset.range m, Nat.nth Nat.Prime i ^ k ≤ x) x := ⟨_, rfl⟩
  have hM : M₀ ≤ M := hMdef ▸ Nat.le_findGreatest hlen hx
  have hxM := sum_range_nth_prime_pow_findGreatest_le k x
  have hxM' := lt_sum_range_nth_prime_pow_findGreatest_succ k x
  rw [← hMdef] at hxM hxM'
  refine le_trans ?_ (count_ge_half_sq k x M hk hMdef.le)
  have hM6 : 6 ≤ M := hM₀.trans hM
  have hy : 6 ≤ y := by dsimp only [y]; exact_mod_cast hM₀
  have hyM : y ≤ M := by dsimp only [y]; exact_mod_cast hM
  have hMR : (6 : ℝ) ≤ M := hy.trans hyM
  have hy₀ : 0 < y := by linarith
  have hM₁ : (0 : ℝ) < M := by linarith
  have hx₀ : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hκ : 0 < κ := by dsimp only [κ]; exact_mod_cast (show 0 < k by omega)
  let e := κ / (κ + 1)
  have he : 0 ≤ e := by positivity
  let Λ := log M + 2 * log (log ((M : ℝ) + 2))
  let a := log ((M : ℝ) / 2)
  have ha : 0 < a := log_pos (by linarith)
  have hΛ : 0 < Λ := by
    linarith [log_two_le_log_log hMR, log_pos (by linarith : (1 : ℝ) < M)]
  have hmain := rpow_bound k hx₀ (by linarith : (0 : ℝ) < M + 2) hΛ ha
    (mul_log_half_le hk hM6 hxM hxM') (mul_le_of_lt_sum nth_prime_le hM6 hxM')
  have hratio₀ : 0 ≤ log (y / 2) / (log y + 2 * log (log (y + 2))) := by
    refine div_nonneg (log_nonneg (by linarith)) ?_
    linarith [log_two_le_log_log hy, log_nonneg (by linarith : 1 ≤ y)]
  have hD₀ : 0 ≤ D := by positivity
  have hD : D ≤ M / (M + 3) * (a / Λ) ^ e := by
    refine mul_le_mul ?_ (rpow_le_rpow hratio₀ (ratio_mono hy hyM) he) (by positivity)
      (by positivity)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hcancel : (Λ / a) ^ e * (a / Λ) ^ e = 1 := by
    rw [← mul_rpow (by positivity) (by positivity), div_mul_div_cancel₀ ha.ne', div_self hΛ.ne',
      one_rpow]
  have hDM : ((M : ℝ) + 2) * (Λ / a) ^ e * D ≤ M := by
    calc
      _ ≤ ((M : ℝ) + 2) * (Λ / a) ^ e * (M / (M + 3) * (a / Λ) ^ e) := by gcongr
      _ = ((M : ℝ) + 2) / (M + 3) * M * ((Λ / a) ^ e * (a / Λ) ^ e) := by ring
      _ = ((M : ℝ) + 2) / (M + 3) * M := by rw [hcancel, mul_one]
      _ ≤ 1 * M := by
        gcongr
        exact (div_le_one (by linarith)).mpr (by linarith)
      _ = M := one_mul _
  have hL : L ≤ D ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg D) ((div_le_one hy₀).mpr (by linarith))
  let Q := (x : ℝ) ^ (2 / (κ + 1)) / log x ^ (2 * κ / (κ + 1))
  have hQ : 0 ≤ Q := by
    have : 0 ≤ log (x : ℝ) := log_natCast_nonneg x
    positivity
  calc
    (κ + 1) ^ 2 / 2 * Q * L ≤ (κ + 1) ^ 2 / 2 * Q * D ^ 2 := by gcongr
    _ = ((κ + 1) ^ 2 * Q) * D ^ 2 / 2 := by ring
    _ ≤ (((M : ℝ) + 2) ^ 2 * ((Λ / a) ^ e) ^ 2) * D ^ 2 / 2 := by gcongr
    _ = (((M : ℝ) + 2) * (Λ / a) ^ e * D) ^ 2 / 2 := by ring
    _ ≤ (M : ℝ) ^ 2 / 2 := by gcongr

end le_gleefulRepCount

open Real le_gleefulRepCount

@[expose] public section

/-- **Lower bound for the number of gleeful representations.** Let $p_1 = 2, p_2 = 3, \dots$ be
the primes in increasing order, and for natural numbers $k$ and $x$ let $s_k(x)$ be the number
of pairs $(n, m)$ of natural numbers with $m \ge 1$ and $p_{n+1}^k + \cdots + p_{n+m}^k \le x$.
Let $k > 1$, $M_0 \ge 6$ and $x$ be natural numbers with $p_1^k + \cdots + p_{M_0}^k \le x$. Put
$y = M_0$, let $\log$ be the natural logarithm, and set
$$D = \frac{y}{y+3} \Big(\frac{\log(y/2)}{\log y + 2 \log\log(y+2)}\Big)^{k/(k+1)}$$
and $L = \frac{y-1}{y} D^2$. Then
$$\frac{(k+1)^2}{2} \cdot \frac{x^{2/(k+1)}}{(\log x)^{2k/(k+1)}} \cdot L \le s_k(x).$$

The paper prints the exponent of $\log x$ as $k/(k+1)$; its proof gives $2k/(k+1)$, which is
stated here. The printed form contradicts the upper bound for $s_k(x)$ for large $x$.

Source: Sara Moore and Jonathan P. Sorenson, *Explicit Bounds and Parallel
Algorithms for Counting Multiply Gleeful Numbers*, INTEGERS 26 (2026), Article A84,
Theorem 2 and its proof (`integers-2026-A84-thm-2`), with `D`, `L` from Section 2. -/
public theorem le_gleefulRepCount (k M₀ x : ℕ) (hk : 1 < k) (hM₀ : 6 ≤ M₀)
    (hx : ∑ i ∈ Finset.range M₀, Nat.nth Nat.Prime i ^ k ≤ x) :
    let y : ℝ := M₀
    let κ : ℝ := k
    let D := (y / (y + 3)) *
      (Real.log (y / 2) / (Real.log y + 2 * Real.log (Real.log (y + 2)))) ^ (κ / (κ + 1))
    let L := (y - 1) / y * D ^ 2
    (κ + 1) ^ 2 / 2 * ((x : ℝ) ^ (2 / (κ + 1)) / Real.log x ^ (2 * κ / (κ + 1))) * L ≤
      ({q : ℕ × ℕ | 0 < q.2 ∧
        ∑ i ∈ Finset.range q.2, Nat.nth Nat.Prime (q.1 + i) ^ k ≤ x}.ncard : ℝ) := by
  exact le_count_of_nth_prime_le nth_prime_le k M₀ x hk hM₀ hx

end

end MetaMathlibExt
