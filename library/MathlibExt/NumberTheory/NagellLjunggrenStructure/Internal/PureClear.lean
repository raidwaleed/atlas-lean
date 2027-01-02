/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PureSeries
public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenTaylorGap
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset PowerSeries

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure

variable {K ι : Type*} [Field K] [CharZero K] {l : ℕ}

private theorem clear_nat (hl : l.Prime) (a n : ℕ) :
    ∃ b : ℤ, (l : K) ^ scaleExp l n * Ring.choose ((a : K) / l) n = b := by
  obtain ⟨b, hb, _⟩ := binomial_clear hl a n
  have hr : Ring.choose ((a : ℝ) / l) n =
      (descPochhammer ℝ n).eval ((a : ℝ) / l) / n.factorial := by
    rw [eq_div_iff (by positivity : (n.factorial : ℝ) ≠ 0), mul_comm, factorial_choose,
      descPochhammer_eval_eq_prod_range]
  rw [← hr, ← scaleExp] at hb
  have hq : (l : ℚ) ^ scaleExp l n * Ring.choose ((a : ℚ) / l) n = b := by
    apply (algebraMap ℚ ℝ).injective
    simpa only [map_mul, map_pow, map_natCast, Ring.map_choose, map_div₀, map_intCast] using hb
  refine ⟨b, ?_⟩
  simpa only [map_mul, map_pow, map_natCast, Ring.map_choose, map_div₀, map_intCast] using
    congrArg (algebraMap ℚ K) hq

-- Negative exponents also reduce to the positive-numerator denominator formula.
private theorem clear_choose (hl : l.Prime) (a : ℤ) (n : ℕ) :
    IsIntegral ℤ ((l : K) ^ scaleExp l n * Ring.choose ((a : K) / l) n) := by
  have hnat (p : ℕ) : IsIntegral ℤ ((l : K) ^ scaleExp l n * Ring.choose ((p : K) / l) n) := by
    obtain ⟨b, hb⟩ := clear_nat (K := K) hl p n
    rw [hb]
    exact isIntegral_intCast b
  cases a with
  | ofNat a => simpa using hnat a
  | negSucc a =>
    cases n with
    | zero =>
      rw [Ring.choose_zero_right, mul_one]
      exact (isIntegral_natCast _).pow _
    | succ n =>
      have hdiv : (((a : K) + 1) / l + (↑(n + 1 : ℕ) : K) - 1) =
          (↑(a + 1 + l * n : ℕ) : K) / l := by
        have hl0 : (l : K) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
        push_cast
        field_simp
        ring
      rw [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        neg_div, Ring.choose_neg, hdiv, Units.smul_def, zsmul_eq_mul, mul_left_comm]
      exact (isIntegral_intCast _).mul (hnat _)

private theorem scale_add (hl : l.Prime) (i j : ℕ) :
    scaleExp l i + scaleExp l j ≤ scaleExp l (i + j) := by
  unfold scaleExp
  have hd := (Nat.mul_dvd_mul (pow_multiplicity_dvd l i.factorial)
    (pow_multiplicity_dvd l j.factorial)).trans (Nat.factorial_mul_factorial_dvd_factorial_add i j)
  rw [← pow_add] at hd
  have := (Nat.pow_dvd_iff_le_multiplicity hl.ne_one (Nat.factorial_ne_zero _)).mp hd
  omega

omit [CharZero K] in
private theorem larger_power {u : K} {i j : ℕ} (hij : i ≤ j)
    (hu : IsIntegral ℤ ((l : K) ^ i * u)) : IsIntegral ℤ ((l : K) ^ j * u) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [pow_add, mul_right_comm]
  exact hu.mul ((isIntegral_natCast l).pow k)

-- The full factorial valuation clears each coefficient, including the cross terms.
private theorem F_integral [Fintype ι] (hl : l.Prime) {z : ι → K}
    (hz : ∀ i, IsIntegral ℤ (z i)) (e : ι → ℤ) (n : ℕ) :
    IsIntegral ℤ ((l : K) ^ scaleExp l n * coeff n (F l z e)) := by
  classical
  unfold F
  induction (univ : Finset ι) using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty, coeff_one]
    split
    · rw [mul_one]
      exact (isIntegral_natCast _).pow _
    · rw [mul_zero]
      exact isIntegral_zero
  | @insert i s hi ih =>
    rw [prod_insert hi, coeff_mul, mul_sum]
    apply IsIntegral.sum
    rintro ⟨u, v⟩ huv
    have hsum : u + v = n := mem_antidiagonal.mp huv
    apply larger_power ((scale_add hl u v).trans (by rw [hsum]))
    rw [pow_add, mul_mul_mul_comm, coeff_atom, ← mul_assoc ((l : K) ^ scaleExp l u)]
    exact ((clear_choose hl (e i) u).mul ((hz i).neg.pow u)).mul (ih v)

public theorem F_integral_half [Fintype ι] (hl : l.Prime) (hl3 : 3 ≤ l) {z : ι → K}
    (hz : ∀ i, IsIntegral ℤ (z i)) (e : ι → ℤ) (n : ℕ) :
    IsIntegral ℤ ((l : K) ^ (n + n / 2) * coeff n (F l z e)) := by
  apply larger_power _ (F_integral hl hz e n)
  have : Fact l.Prime := ⟨hl⟩
  unfold scaleExp
  by_cases hn : n = 0
  · simp [hn]
  have h := sub_one_mul_multiplicity_factorial_lt_of_ne_zero l hn
  have h2 := Nat.mul_le_mul_right (multiplicity l n.factorial) (show 2 ≤ l - 1 by omega)
  omega

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Pure
