/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureSeries
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset PowerSeries

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

private theorem norm_choose {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) : ‖Ring.choose z n‖ ≤ 1 := by
  have hprod : (∏ j ∈ range n, ((j : ℝ) + 1)) = n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm]
  apply (mul_le_mul_iff_of_pos_left (by positivity : 0 < (n.factorial : ℝ))).mp
  rw [mul_one, ← Complex.norm_natCast, ← norm_mul, factorial_choose, norm_prod,
    Complex.norm_natCast, ← hprod]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro i _
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_natCast, add_comm]
  exact add_le_add_right hz _

variable {ι K : Type*} [Field K] [CharZero K] {l : ℕ}

private theorem norm_atom (σ : K →+* ℂ) (hl : l ≠ 0) {z : K} (hz : ‖σ z‖ = 1)
    {e : ℤ} (he : e.natAbs ≤ l) (n : ℕ) : ‖σ (coeff n (atom l z e))‖ ≤ 1 := by
  rw [coeff_atom, map_mul, map_pow, map_neg, norm_mul, norm_pow, norm_neg, hz, one_pow,
    mul_one, Ring.map_choose, map_div₀, map_intCast, map_natCast]
  apply norm_choose
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast, div_le_one (by positivity)]
  exact_mod_cast he

private theorem coeff_mul_range (σ : K →+* ℂ) (f g : PowerSeries K) (n : ℕ) :
    σ (coeff n (f * g)) = ∑ j ∈ range (n + 1), σ (coeff j f) * σ (coeff (n - j) g) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i f * coeff j g), map_sum]
  simp only [map_mul]

-- Bound the Cauchy product by summing a geometric majorant for the previous factors.
public theorem norm_coeff_F [Fintype ι] (σ : K →+* ℂ) (hl : l ≠ 0) {z : ι → K}
    (hz : ∀ i, ‖σ (z i)‖ = 1) {e : ι → ℤ} (he : ∀ i, (e i).natAbs ≤ l) (n : ℕ) :
    ‖σ (coeff n (F l z e))‖ ≤ (2 : ℝ) ^ (n + Fintype.card ι) := by
  classical
  rw [← card_univ]
  unfold F
  induction (univ : Finset ι) using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty, coeff_one, card_empty, add_zero]
    split
    · rw [map_one, norm_one]
      exact one_le_pow₀ (by norm_num)
    · rw [map_zero, norm_zero]
      positivity
  | @insert i s hi ih =>
    rw [prod_insert hi, coeff_mul_range, card_insert_of_notMem hi]
    calc
      _ ≤ ∑ j ∈ range (n + 1), (2 : ℝ) ^ (n - j + s.card) := by
        refine (norm_sum_le _ _).trans (sum_le_sum ?_)
        intro j _
        rw [norm_mul]
        exact (mul_le_mul (norm_atom σ hl (hz i) (he i) j) (ih (n - j))
          (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      _ = ∑ j ∈ range (n + 1), (2 : ℝ) ^ (j + s.card) := by
        simpa only [Nat.add_sub_cancel] using
          sum_range_reflect (fun j ↦ (2 : ℝ) ^ (j + s.card)) (n + 1)
      _ ≤ (2 : ℝ) ^ (n + (s.card + 1)) := by
        simp only [pow_add, ← sum_mul]
        have hsum := geom_sum_mul (2 : ℝ) (n + 1)
        rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, pow_succ] at hsum
        rw [hsum]
        nlinarith [show (0 : ℝ) ≤ 2 ^ s.card by positivity]

private theorem sum_atom (σ : K →+* ℂ) (l : ℕ) {z : K} (e : ℤ) {t : ℂ}
    (ht : ‖σ z * t‖ < 1) : HasSum (fun n ↦ σ (coeff n (atom l z e)) * t ^ n)
      ((1 - σ z * t) ^ ((e : ℂ) / l)) := by
  have hball : -σ z * t ∈ Metric.eball 0 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal, Metric.mem_ball, dist_zero_right,
      neg_mul, norm_neg]
    exact ht
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero
    (a := (e : ℂ) / l)).hasSum hball
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    zero_add, mul_pow] at h
  rw [show 1 + -σ z * t = 1 - σ z * t by ring] at h
  simpa only [coeff_atom, map_mul, map_pow, map_neg, Ring.map_choose, map_div₀,
    map_intCast, map_natCast, mul_assoc] using h

private theorem sum_product (σ : K →+* ℂ) {f g : PowerSeries K} {t u v : ℂ}
    (hf : HasSum (fun n ↦ σ (coeff n f) * t ^ n) u)
    (hg : HasSum (fun n ↦ σ (coeff n g) * t ^ n) v) :
    HasSum (fun n ↦ σ (coeff n (f * g)) * t ^ n) (u * v) := by
  have h := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [hf.tsum_eq, hg.tsum_eq] at h
  convert h using 1
  funext n
  rw [coeff_mul_range, sum_mul]
  apply sum_congr rfl
  intro j hj
  have hle := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_mul_mul_comm (σ (coeff j f)) (t ^ j), ← pow_add, Nat.add_sub_of_le hle]

-- At all points strictly inside each binomial disk, the sum equals the chosen branch.
public theorem hasSum_F [Fintype ι] (σ : K →+* ℂ) (l : ℕ) {z : ι → K} (e : ι → ℤ) {t : ℂ}
    (ht : ∀ i, ‖σ (z i) * t‖ < 1) : HasSum (fun n ↦ σ (coeff n (F l z e)) * t ^ n)
      (value l (σ ∘ z) e t) := by
  classical
  unfold F value
  induction (univ : Finset ι) using Finset.induction_on with
  | empty =>
    rw [prod_empty, prod_empty]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
    funext n
    by_cases hn : n = 0 <;> simp [hn]
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact sum_product σ (sum_atom σ l (e i) (ht i)) ih

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
