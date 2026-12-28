/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.PrimeMass
public import MathlibExt.NumberTheory.DenseEgyptian.WindowMultiples
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The part of a denominator window removed by large primes

Distinct primes above the square root have disjoint sets of positive multiples up
to the endpoint. This statement uses primes, not arbitrary prime powers.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset Filter Topology Real

/-- Numbers in `(u,x]` divisible by a prime exceeding the large cutoff. -/
@[expose] public noncomputable def primeRemoved (u x : ℝ) : Finset ℕ :=
  (largePrimes x).biUnion (windowMultiples u x)

private theorem prime_disjoint {u x : ℝ} (hu : 0 ≤ u) (hx : 0 < x)
    (hz : √x ≤ largePowerCutoff x) :
    (↑(largePrimes x) : Set ℕ).PairwiseDisjoint (windowMultiples u x) := by
  intro p hp q hq hne
  apply disjoint_left.mpr
  intro n hn₁ hn₂
  have hpos := (sqrt_pos.mpr hx).trans_le hz
  have pp {k : ℕ} (hk : k ∈ largePrimes x) : √x < k ∧ k.Prime := by
    obtain ⟨hm, hpr⟩ := mem_filter.mp hk
    exact ⟨hz.trans_lt ((Nat.floor_lt hpos.le).mp (mem_Ioc.mp hm).1), hpr⟩
  obtain ⟨h₁, hd₁⟩ := mem_filter.mp hn₁
  obtain ⟨_, hd₂⟩ := mem_filter.mp hn₂
  obtain ⟨hn₀, hnx⟩ := (mem_integerWindow hu hx.le).mp h₁
  have hd := ((Nat.coprime_primes (pp hp).2 (pp hq).2).mpr hne).mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hle : (p : ℝ) * q ≤ n := by
    exact_mod_cast Nat.le_of_dvd (Nat.cast_pos.mp (hu.trans_lt hn₀)) hd
  have hbig : x < (p : ℝ) * q := calc
    x = √x * √x := (mul_self_sqrt hx.le).symm
    _ < _ := mul_lt_mul_of_pos_right (pp hp).1 (sqrt_pos.mpr hx) |>.trans
      (mul_lt_mul_of_pos_left (pp hq).1 (Nat.cast_pos.mpr (pp hp).2.pos))
  exact hbig.not_ge (hle.trans hnx)

private theorem error_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (C : ℝ)
    (h : ∀ i ∈ s, |f i - g i| ≤ C) : |(∑ i ∈ s, f i) - ∑ i ∈ s, g i| ≤ s.card * C := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by simp))

/-- If the cutoff is at least `√x` and `0 ≤ u ≤ x` with `x > 0`, the large-prime count
in `(u,x]` differs from `(x − u) ∑ 1/p` by at most the number of primes in the band. -/
public theorem primeRemoved_card_error {u x : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (hux : u ≤ x)
    (hz : √x ≤ largePowerCutoff x) :
    |((primeRemoved u x).card : ℝ) - (x - u) * (∑ p ∈ largePrimes x, (1 : ℝ) / p)| ≤
      (largePrimes x).card := by
  rw [primeRemoved, card_biUnion (prime_disjoint hu hx hz), Nat.cast_sum, mul_sum]
  have h := error_sum (largePrimes x) (fun p ↦ ((windowMultiples u x p).card : ℝ))
    (fun p ↦ (x - u) / p) 1 (fun p hp ↦ windowMultiples_card_error hu hux (mem_filter.mp hp).2.pos)
  simpa only [mul_one, div_eq_mul_inv, one_mul] using h

/-- Under the same separation condition with `u > 0`, the reciprocal mass of the large-prime
multiples differs from `(log x − log u) ∑ 1/p` by at most `4/u` per prime. -/
public theorem primeRemoved_mass_error {u x : ℝ} (hu : 0 < u) (hux : u ≤ x)
    (hz : √x ≤ largePowerCutoff x) :
    |(∑ n ∈ primeRemoved u x, (1 : ℝ) / n) -
      (log x - log u) * (∑ p ∈ largePrimes x, (1 : ℝ) / p)| ≤ (largePrimes x).card * (4 / u) := by
  rw [primeRemoved, sum_biUnion (prime_disjoint hu.le (hu.trans_le hux) hz), mul_sum]
  have h := error_sum (largePrimes x) (fun p ↦ ∑ n ∈ windowMultiples u x p, (1 : ℝ) / n)
    (fun p ↦ (log x - log u) / p) (4 / u) (fun p hp ↦
      windowMultiples_mass_error hu hux (mem_filter.mp hp).2.pos)
  simpa only [div_eq_mul_inv, one_mul] using h

end MathlibExt.NumberTheory.DenseEgyptian
