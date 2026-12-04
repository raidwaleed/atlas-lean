/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Defs
public import MathlibExt.NumberTheory.PowerFree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of 7-free Brocard–Ramanujan solutions

This module proves `MetaMathlibExt.brocardRamanujan_sevenFree_subset`: the only pairs `(n, x)`
of natural numbers satisfying `n! + 1 = x ^ 2` with `x - 1` or `x + 1` being `7`-free are
`(4, 5)`, `(5, 11)`, and `(7, 71)`.

For `n ≥ 49`, the `7`-free neighbour `y ∈ {x - 1, x + 1}` satisfies `y.factorization 2 ≤ 1`
(since `2 ^ 8 ∣ n!`) and has no odd prime factor `p ≤ n / 7` (since `gcd(x - 1, x + 1) ≤ 2`
forces `p ^ (n!).factorization p ∣ y`), while every remaining prime factor satisfies `n < p ^ 2`.
Using `primorial_le_four_pow` and the lower bound `(n / 3) ^ n ≤ n!` reduces the problem
to `n < 2700`. The interval `49 ≤ n < 2700` is eliminated in 18 subintervals by bounding the
odd-prime product via small-factor sieving, and `8 ≤ n ≤ 48` is eliminated by quadratic
non-residuosity modulo small primes `q > n`.
-/

open Nat

namespace MetaMathlibExt

namespace BrocardRamanujanSevenFree

private theorem sq_ne_of_between {m x : ℕ} (a : ℕ) (hlo : a ^ 2 < m)
    (hhi : m < (a + 1) ^ 2) : x ^ 2 ≠ m := by
  intro h
  rcases le_or_gt x a with hxa | hax
  · exact (not_le_of_gt hlo) (h ▸ Nat.pow_le_pow_left hxa 2)
  · exact (not_le_of_gt hhi) (h ▸ Nat.pow_le_pow_left hax 2)

private def factMod (n q : ℕ) : ℕ :=
  match n with
  | 0 => 1 % q
  | n + 1 => ((n + 1) * factMod n q) % q

private theorem factMod_eq (n q : ℕ) : n ! % q = factMod n q := by
  induction n with
  | zero => simp [factMod]
  | succ n ih => rw [Nat.factorial_succ, factMod, ← Nat.mul_mod_mod, ih]

private theorem not_brocard_of_mod (n x q : ℕ) (hq : 0 < q)
    (hsol : n ! + 1 = x ^ 2)
    (hno : ∀ r < q, r ^ 2 % q ≠ (factMod n q + 1) % q) : False := by
  have h1 : (x % q) ^ 2 % q = (factMod n q + 1) % q := by
    rw [← Nat.pow_mod, ← hsol, Nat.add_mod, factMod_eq, Nat.add_mod_mod]
  exact hno (x % q) (Nat.mod_lt x hq) h1

private def modPrime : ℕ → ℕ
  | 8 => 11 | 9 => 11 | 10 => 13 | 11 => 13 | 12 => 29 | 13 => 23 | 14 => 31
  | 15 => 37 | 16 => 19 | 17 => 19 | 18 => 31 | 19 => 23 | 20 => 29 | 21 => 31
  | 22 => 37 | 23 => 59 | 24 => 31 | 25 => 31 | 26 => 29 | 27 => 29 | 28 => 43
  | 29 => 37 | 30 => 37 | 31 => 41 | 32 => 41 | 33 => 37 | 34 => 37 | 35 => 37
  | 36 => 41 | 37 => 43 | 38 => 53 | 39 => 43 | 40 => 43 | 41 => 43 | 42 => 47
  | 43 => 61 | 44 => 53 | 45 => 53 | 46 => 71 | 47 => 53 | 48 => 53 | _ => 1

private def modCheck (n : ℕ) : Bool :=
  let q := modPrime n
  0 < q && (List.range q).all (fun r => r ^ 2 % q != (factMod n q + 1) % q)

private theorem small_mod_ok :
    (List.range 41).all (fun i => modCheck (8 + i)) = true := by
  decide

private theorem not_brocard_between_8_48 {n x : ℕ} (hn1 : 8 ≤ n) (hn2 : n ≤ 48)
    (hsol : n ! + 1 = x ^ 2) : False := by
  have hmem : n - 8 ∈ List.range 41 := List.mem_range.mpr (by omega)
  have hok : modCheck n = true := by
    have h := List.all_eq_true.mp small_mod_ok (n - 8) hmem
    rwa [show 8 + (n - 8) = n by omega] at h
  simp only [modCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne, ne_eq] at hok
  exact not_brocard_of_mod n x (modPrime n) hok.1 hsol hok.2

private theorem factorization_factorial_ge_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ (n !).factorization p := by
  by_cases hnp : n < p
  · simp [Nat.div_eq_of_lt hnp]
  · have hb : Nat.log p n < Nat.log p n + 2 := by omega
    rw [Nat.factorization_factorial hp hb]
    have hmem : 1 ∈ Finset.Ico 1 (Nat.log p n + 2) := by
      rw [Finset.mem_Ico]
      omega
    simpa using Finset.single_le_sum (f := fun i => n / p ^ i)
      (fun _ _ => Nat.zero_le _) hmem

private theorem factorization_factorial_eq_div_of_lt_sq {p n : ℕ} (hp : p.Prime)
    (hnp : n < p ^ 2) : (n !).factorization p = n / p := by
  have hb : Nat.log p n < 2 := Nat.log_lt_of_lt_pow' (by decide) hnp
  rw [Nat.factorization_factorial hp hb, show Finset.Ico 1 2 = {1} by decide,
    Finset.sum_singleton, pow_one]

private theorem exists_y_bound {n x : ℕ} (hn : 49 ≤ n) (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7) :
    ∃ y : ℕ, n ! < (y + 1) ^ 2 ∧
      y ≤ 2 * ∏ p ∈ (Nat.primesLE n).filter (fun p => n < 7 * p), p ^ (n / p) := by
  have hx : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · simp at hsol
    · exact h
  obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
  have hfac : n ! = m * (m + 2) := by
    have : n ! + 1 = m * (m + 2) + 1 := by rw [hsol]; ring
    omega
  obtain ⟨y, z, hy, hyz, hdiff, hm_le⟩ :
      ∃ y z : ℕ, y.IsPowerFree 7 ∧ y * z = n ! ∧ (z = y + 2 ∨ y = z + 2) ∧ m + 1 ≤ y + 1 := by
    rcases hfree with h | h
    · rw [Nat.add_sub_cancel] at h
      exact ⟨m, m + 2, h, hfac.symm, Or.inl rfl, le_rfl⟩
    · exact ⟨m + 2, m, h, (Nat.mul_comm _ _).trans hfac.symm, Or.inr rfl, by omega⟩
  refine ⟨y, ?_, ?_⟩
  · calc
      n ! < (m + 1) ^ 2 := hsol ▸ Nat.lt_succ_self _
      _ ≤ (y + 1) ^ 2 := Nat.pow_le_pow_left hm_le 2
  have hy0 : y ≠ 0 := hy.pos.ne'
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [mul_zero] at hyz
    exact Nat.factorial_ne_zero n hyz.symm
  have h256 : 2 ^ 8 ∣ n ! :=
    (by decide : 2 ^ 8 ∣ 10 !).trans (Nat.factorial_dvd_factorial (by omega))
  have h8 : 8 ≤ (n !).factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)]
    exact h256
  have hy2 : y.factorization 2 ≤ 6 := by
    by_contra! h
    exact hy.not_dvd Nat.prime_two
      ((Nat.prime_two.pow_dvd_iff_le_factorization hy0).mpr (by omega))
  have hfac2 : (n !).factorization 2 = y.factorization 2 + z.factorization 2 := by
    rw [← hyz, Nat.factorization_mul hy0 hz0, Finsupp.coe_add, Pi.add_apply]
  have hz2 : 2 ≤ z.factorization 2 := by omega
  have h4z : 4 ∣ z := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.prime_two.pow_dvd_iff_le_factorization hz0]
    exact hz2
  have h4ny : ¬ 4 ∣ y := by
    intro h4y
    have h42 : 4 ∣ 2 := by
      rcases hdiff with rfl | rfl
      · exact (Nat.dvd_add_right h4y).mp h4z
      · exact (Nat.dvd_add_right h4z).mp h4y
    revert h42
    decide
  have hy2_le : y.factorization 2 ≤ 1 := by
    by_contra! h
    exact h4ny (by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.prime_two.pow_dvd_iff_le_factorization hy0]
      omega)
  have hodd : ∀ p ∈ y.primeFactors.erase 2,
      y.factorization p = n / p ∧ p ∈ (Nat.primesLE n).filter (fun p => n < 7 * p) := by
    intro p hp_mem
    rw [Finset.mem_erase] at hp_mem
    obtain ⟨hp2, hp_mem⟩ := hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpy : p ∣ y := Nat.dvd_of_mem_primeFactors hp_mem
    have hpnz : ¬ p ∣ z := by
      intro hpz
      have hpdvd2 : p ∣ 2 := by
        rcases hdiff with rfl | rfl
        · exact (Nat.dvd_add_right hpy).mp hpz
        · exact (Nat.dvd_add_right hpz).mp hpy
      have := Nat.le_of_dvd (by decide) hpdvd2
      have := hp.two_le
      omega
    have hzp : z.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpnz
    have hyp : y.factorization p = (n !).factorization p := by
      rw [← hyz, Nat.factorization_mul hy0 hz0, Finsupp.coe_add, Pi.add_apply, hzp, add_zero]
    have hyle6 : y.factorization p ≤ 6 := by
      by_contra! h
      exact hy.not_dvd hp ((hp.pow_dvd_iff_le_factorization hy0).mpr (by omega))
    have hdiv : n / p ≤ 6 := (factorization_factorial_ge_div hp n).trans (hyp ▸ hyle6)
    have hn7p : n < 7 * p := (Nat.div_lt_iff_lt_mul hp.pos).mp (by omega)
    have hp7 : 7 < p := by omega
    have hnp2 : n < p ^ 2 := calc
      n < 7 * p := hn7p
      _ ≤ p * p := Nat.mul_le_mul_right p hp7.le
      _ = p ^ 2 := (pow_two p).symm
    refine ⟨hyp.trans (factorization_factorial_eq_div_of_lt_sq hp hnp2), ?_⟩
    rw [Finset.mem_filter, Nat.mem_primesLE]
    refine ⟨⟨?_, hp⟩, hn7p⟩
    exact hp.dvd_factorial.mp (hpy.trans ⟨z, hyz.symm⟩)
  have hsplit : y ≤ 2 * ∏ p ∈ y.primeFactors.erase 2, p ^ y.factorization p := by
    nth_rw 1 [Nat.prod_primeFactors_pow_factorization hy0]
    by_cases h2 : 2 ∈ y.primeFactors
    · rw [← Finset.mul_prod_erase y.primeFactors (fun p => p ^ y.factorization p) h2]
      exact Nat.mul_le_mul_right _
        ((Nat.pow_le_pow_right (by decide : 0 < 2) hy2_le).trans_eq (pow_one 2))
    · rw [Finset.erase_eq_of_notMem h2]
      exact Nat.le_mul_of_pos_left _ (by decide)
  refine hsplit.trans (Nat.mul_le_mul_left 2 ?_)
  calc
    ∏ p ∈ y.primeFactors.erase 2, p ^ y.factorization p
        = ∏ p ∈ y.primeFactors.erase 2, p ^ (n / p) := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [(hodd p hp).1]
    _ ≤ ∏ p ∈ (Nat.primesLE n).filter (fun p => n < 7 * p), p ^ (n / p) := by
          refine Finset.prod_le_prod_of_subset_of_one_le
            (fun p hp => (hodd p hp).2) fun p hp _ => ?_
          rw [Finset.mem_filter, Nat.mem_primesLE] at hp
          exact Nat.one_le_pow _ _ hp.1.2.pos

private theorem prod_primes_le_four_pow (n : ℕ) :
    ∏ p ∈ (Nat.primesLE n).filter (fun p => n < 7 * p), p ^ (n / p) ≤
      4 ^ (∑ k ∈ Finset.Icc 1 6, n / k) := by
  let S := (Nat.primesLE n).filter (fun p => n < 7 * p)
  have hrewrite : ∀ p ∈ S,
      p ^ (n / p) = ∏ k ∈ Finset.Icc 1 6, (if k ≤ n / p then p else 1) := by
    intro p hp
    simp only [S, Finset.mem_filter, Nat.mem_primesLE] at hp
    have hdiv6 : n / p ≤ 6 := by
      have := (Nat.div_lt_iff_lt_mul hp.1.2.pos).mpr hp.2
      omega
    have hIcc : Finset.Icc 1 (n / p) = (Finset.Icc 1 6).filter (fun k => k ≤ n / p) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    calc
      p ^ (n / p) = ∏ _k ∈ Finset.Icc 1 (n / p), p := by simp [Finset.prod_const]
      _ = ∏ k ∈ Finset.Icc 1 6, (if k ≤ n / p then p else 1) := by
          rw [hIcc, Finset.prod_filter]
  calc
    ∏ p ∈ S, p ^ (n / p)
        = ∏ p ∈ S, ∏ k ∈ Finset.Icc 1 6, (if k ≤ n / p then p else 1) :=
          Finset.prod_congr rfl hrewrite
    _ = ∏ k ∈ Finset.Icc 1 6, ∏ p ∈ S, (if k ≤ n / p then p else 1) := Finset.prod_comm
    _ ≤ ∏ k ∈ Finset.Icc 1 6, 4 ^ (n / k) := by
          refine Finset.prod_le_prod fun k hk => ?_
          rw [Finset.mem_Icc] at hk
          rw [← Finset.prod_filter]
          have hsub : S.filter (fun p => k ≤ n / p) ⊆ Nat.primesLE (n / k) := by
            intro p hp
            simp only [S, Finset.mem_filter, Nat.mem_primesLE] at hp
            rw [Nat.mem_primesLE]
            refine ⟨?_, hp.1.1.2⟩
            rw [Nat.le_div_iff_mul_le (by omega)]
            exact (Nat.mul_le_mul_left p hp.2).trans
              (by rw [mul_comm]; exact Nat.div_mul_le_self n p)
          calc
            ∏ p ∈ S.filter (fun p => k ≤ n / p), p
                ≤ ∏ p ∈ Nat.primesLE (n / k), p :=
                  Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
                    (Nat.prime_of_mem_primesLE hp).one_le
            _ = primorial (n / k) := (primorial_eq_prod_primesLE (n / k)).symm
            _ ≤ 4 ^ (n / k) := primorial_le_four_pow (n / k)
    _ = 4 ^ (∑ k ∈ Finset.Icc 1 6, n / k) := Finset.prod_pow_eq_pow_sum _ _ _

private theorem sum_div_le (n : ℕ) :
    20 * (∑ k ∈ Finset.Icc 1 6, n / k) ≤ 49 * n := by
  have hsum : ∑ k ∈ Finset.Icc 1 6, n / k =
      n / 1 + (n / 2 + (n / 3 + (n / 4 + (n / 5 + n / 6)))) := by
    rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    simp
  rw [hsum]
  have := Nat.div_mul_le_self n 2
  have := Nat.div_mul_le_self n 3
  have := Nat.div_mul_le_self n 4
  have := Nat.div_mul_le_self n 5
  have := Nat.div_mul_le_self n 6
  omega

private theorem real_div_three_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / 3) ^ n ≤ (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n
    · norm_num
    · have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have h1 : (1 + (((n + 1 : ℕ) : ℝ))⁻¹) ^ (n + 1) ≤ 3 :=
        Real.one_add_inv_pow_le_exp.trans (Real.exp_one_lt_d9.le.trans (by norm_num))
      have h2 : (((n + 2 : ℕ) : ℝ) / 3) ^ (n + 1) ≤
          3 * (((n + 1 : ℕ) : ℝ) / 3) ^ (n + 1) := by
        have heq : (((n + 2 : ℕ) : ℝ) / 3) =
            (1 + (((n + 1 : ℕ) : ℝ))⁻¹) * (((n + 1 : ℕ) : ℝ) / 3) := by
          rw [add_mul, one_mul, ← mul_div_assoc, inv_mul_cancel₀ hm.ne']
          push_cast
          ring
        rw [heq, mul_pow]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      calc
        (((n + 2 : ℕ) : ℝ) / 3) ^ (n + 2)
            = (((n + 2 : ℕ) : ℝ) / 3) ^ (n + 1) * (((n + 2 : ℕ) : ℝ) / 3) := by rw [pow_succ]
        _ ≤ (3 * (((n + 1 : ℕ) : ℝ) / 3) ^ (n + 1)) * (((n + 2 : ℕ) : ℝ) / 3) := by gcongr
        _ = ((n + 2 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / 3) ^ (n + 1) := by ring
        _ ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1)! : ℝ) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (((n + 2)! : ℕ) : ℝ) := by
            rw [Nat.factorial_succ]
            simp only [Nat.succ_eq_add_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            ring

private theorem div_three_pow_le_factorial (n : ℕ) : (n / 3) ^ n ≤ n ! := by
  have h1 : ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast Nat.div_mul_le_self n 3
  have h2 : (((n / 3) ^ n : ℕ) : ℝ) ≤ ((n : ℝ) / 3) ^ n := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) h1 n
  exact_mod_cast h2.trans (real_div_three_pow_le_factorial n)

private theorem lt_2700_of_brocard {n x : ℕ} (hn : 49 ≤ n) (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7) : n < 2700 := by
  by_contra! hn2700
  obtain ⟨y, hy1, hy2⟩ := exists_y_bound hn hsol hfree
  set e : ℕ := ∑ k ∈ Finset.Icc 1 6, n / k
  have hye : y ≤ 2 * 4 ^ e := hy2.trans (Nat.mul_le_mul_left 2 (prod_primes_le_four_pow n))
  have h4pos : 1 ≤ 4 ^ e := Nat.one_le_pow e 4 (by decide)
  have hpow10 : (n !) ^ 10 < (9 * 892 ^ n) ^ 10 := calc
    (n !) ^ 10 < ((y + 1) ^ 2) ^ 10 := Nat.pow_lt_pow_left hy1 (by decide)
    _ ≤ ((3 * 4 ^ e) ^ 2) ^ 10 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) 2) 10
    _ = 9 ^ 10 * 4 ^ (20 * e) := by
        rw [← pow_mul, show 2 * 10 = 20 by decide, mul_pow, ← pow_mul, mul_comm e 20,
          show 3 ^ 20 = 9 ^ 10 by decide]
    _ ≤ 9 ^ 10 * 4 ^ (49 * n) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (sum_div_le n))
    _ = 9 ^ 10 * (4 ^ 49) ^ n := by rw [pow_mul]
    _ ≤ 9 ^ 10 * (892 ^ 10) ^ n :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) n)
    _ = (9 * 892 ^ n) ^ 10 := by rw [← pow_mul, mul_comm 10 n, pow_mul, ← mul_pow]
  have hlt : n ! < 9 * 892 ^ n := by
    by_contra! hle
    exact (not_le_of_gt hpow10) (Nat.pow_le_pow_left hle 10)
  have hle : 9 * 892 ^ n ≤ n ! := calc
    9 * 892 ^ n = (9 * 892 ^ 250) * 892 ^ (n - 250) := by
      rw [mul_assoc, ← pow_add, show 250 + (n - 250) = n by omega]
    _ ≤ 900 ^ 250 * 900 ^ (n - 250) :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    _ = 900 ^ n := by rw [← pow_add, show 250 + (n - 250) = n by omega]
    _ ≤ (n / 3) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ n ! := div_three_pow_le_factorial n
  omega

private def ok7 (m : ℕ) : Bool :=
  m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0

private def ok19 (m : ℕ) : Bool :=
  ok7 m && m % 11 != 0 && m % 13 != 0 && m % 17 != 0 && m % 19 != 0

private def ok47 (m : ℕ) : Bool :=
  ok19 m && m % 23 != 0 && m % 29 != 0 && m % 31 != 0 && m % 37 != 0 &&
    m % 41 != 0 && m % 43 != 0 && m % 47 != 0

private theorem mod_ne_zero_of_prime_lt {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q)
    (hqp : q < p) : (p % q != 0) = true := by
  rw [bne_iff_ne, ne_eq]
  intro h
  rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h) with rfl | rfl <;> omega

private theorem ok7_of_prime {p : ℕ} (hp : p.Prime) (hp8 : 8 ≤ p) : ok7 p = true := by
  simp only [ok7, Bool.and_eq_true]
  exact ⟨⟨⟨mod_ne_zero_of_prime_lt hp (by decide) (by omega),
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩

private theorem ok19_of_prime {p : ℕ} (hp : p.Prime) (hp20 : 20 ≤ p) : ok19 p = true := by
  simp only [ok19, Bool.and_eq_true]
  exact ⟨⟨⟨⟨ok7_of_prime hp (by omega),
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩

private theorem ok47_of_prime {p : ℕ} (hp : p.Prime) (hp48 : 48 ≤ p) : ok47 p = true := by
  simp only [ok47, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨ok19_of_prime hp (by omega),
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩,
    mod_ne_zero_of_prime_lt hp (by decide) (by omega)⟩

private def term (ok : ℕ → Bool) (B m : ℕ) : ℕ :=
  if ok m then m ^ (B / m) else 1

private def prodOdd (ok : ℕ → Bool) (B m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => term ok B m * prodOdd ok B (m + 2) k

private def prodOdd8 (ok : ℕ → Bool) (B m : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    term ok B m * term ok B (m + 2) * term ok B (m + 4) * term ok B (m + 6) *
      term ok B (m + 8) * term ok B (m + 10) * term ok B (m + 12) * term ok B (m + 14) *
      prodOdd8 ok B (m + 16) k

private theorem prodOdd_add (ok : ℕ → Bool) (B m a b : ℕ) :
    prodOdd ok B m (a + b) = prodOdd ok B m a * prodOdd ok B (m + 2 * a) b := by
  induction a generalizing m with
  | zero => simp [prodOdd]
  | succ a ih =>
    rw [Nat.succ_add, prodOdd, prodOdd, ih, mul_assoc]
    congr 1
    rw [show m + 2 * (a + 1) = (m + 2) + 2 * a by omega]

private theorem prodOdd8_eq_prodOdd (ok : ℕ → Bool) (B m k : ℕ) :
    prodOdd8 ok B m k = prodOdd ok B m (8 * k) := by
  induction k generalizing m with
  | zero => simp [prodOdd8, prodOdd]
  | succ k ih =>
    rw [prodOdd8, Nat.mul_succ, Nat.add_comm (8 * k) 8, prodOdd_add]
    simp only [prodOdd, Nat.add_assoc, ih]
    ring

private theorem prodOdd8_add (ok : ℕ → Bool) (B m a b : ℕ) :
    prodOdd8 ok B m (a + b) = prodOdd8 ok B m a * prodOdd8 ok B (m + 16 * a) b := by
  rw [prodOdd8_eq_prodOdd, prodOdd8_eq_prodOdd, prodOdd8_eq_prodOdd,
    Nat.mul_add, prodOdd_add]
  congr 1
  rw [show m + 2 * (8 * a) = m + 16 * a by omega]

private theorem prodOdd_eq_finset (ok : ℕ → Bool) (B m len : ℕ) :
    prodOdd ok B m len = ∏ i ∈ Finset.range len, term ok B (m + 2 * i) := by
  induction len generalizing m with
  | zero => simp [prodOdd]
  | succ len ih =>
    rw [Finset.prod_range_succ', prodOdd, ih, mul_comm]
    simp only [mul_zero, add_zero]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show m + 2 + 2 * k = m + 2 * (k + 1) by omega]

private theorem primes_prod_le_prodOdd8 (ok : ℕ → Bool)
    (A B m0 k8 n : ℕ) (hnA : A ≤ n) (hnB : n ≤ B) (hA49 : 49 ≤ A)
    (hm0_odd : m0 % 2 = 1) (hm0_lo : A / 7 < m0) (hm0_hi : m0 ≤ A / 7 + 2)
    (hB_cov : B < m0 + 2 * (8 * k8))
    (hok : ∀ p : ℕ, p.Prime → m0 ≤ p → ok p = true) :
    ∏ p ∈ (Nat.primesLE n).filter (fun p => n < 7 * p), p ^ (n / p) ≤
      prodOdd8 ok B m0 k8 := by
  let S := (Nat.primesLE n).filter (fun p => n < 7 * p)
  let T := (Finset.range (8 * k8)).image (fun i => m0 + 2 * i)
  have hp_props : ∀ p ∈ S,
      p.Prime ∧ m0 ≤ p ∧ p ≤ B ∧ p % 2 = 1 ∧ ok p = true := by
    intro p hp_mem
    simp only [S, Finset.mem_filter, Nat.mem_primesLE] at hp_mem
    rcases hp_mem with ⟨⟨hpn, hp⟩, hn7p⟩
    have hA7p : A < 7 * p := by omega
    have hp7 : 7 < p := by omega
    have hp2 : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hdiv7 : A / 7 < p := by
      have := Nat.div_mul_le_self A 7
      omega
    have hm0_le : m0 ≤ p := by omega
    have hpB : p ≤ B := hpn.trans hnB
    exact ⟨hp, hm0_le, hpB, hp2, hok p hp hm0_le⟩
  have hST : S ⊆ T := by
    intro p hp_mem
    obtain ⟨_, hm0_le, hpB, hp2, _⟩ := hp_props p hp_mem
    simp only [T, Finset.mem_image]
    refine ⟨(p - m0) / 2, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
  have h1 : ∏ p ∈ S, p ^ (n / p) ≤ ∏ p ∈ S, term ok B p := by
    refine Finset.prod_le_prod fun p hp_mem => ?_
    obtain ⟨hp, _, _, _, hokp⟩ := hp_props p hp_mem
    simp only [term, hokp, ↓reduceIte]
    exact Nat.pow_le_pow_right hp.pos (Nat.div_le_div_right hnB)
  have h2 : ∏ p ∈ S, term ok B p ≤ ∏ m ∈ T, term ok B m := by
    refine Finset.prod_le_prod_of_subset_of_one_le hST fun m hm _ => ?_
    simp only [T, Finset.mem_image] at hm
    obtain ⟨i, _, rfl⟩ := hm
    dsimp only [term]
    by_cases hokm : ok (m0 + 2 * i) = true
    · simp only [hokm, ↓reduceIte]
      exact Nat.one_le_pow _ _ (by omega)
    · simp only [hokm, ↓reduceIte, le_rfl]
  have h3 : ∏ m ∈ T, term ok B m = prodOdd8 ok B m0 k8 := by
    have hinj : Set.InjOn (fun i => m0 + 2 * i) (Finset.range (8 * k8)) := by
      intro i _ j _ h
      dsimp only at h
      omega
    dsimp only [T]
    rw [Finset.prod_image hinj, ← prodOdd_eq_finset, ← prodOdd8_eq_prodOdd]
  exact h1.trans (h2.trans_eq h3)

private theorem interval_elim_fact (ok : ℕ → Bool)
    (A B m0 k8 n x : ℕ) (hnA : A ≤ n) (hnB : n ≤ B) (hA49 : 49 ≤ A)
    (hm0_odd : m0 % 2 = 1) (hm0_lo : A / 7 < m0) (hm0_hi : m0 ≤ A / 7 + 2)
    (hB_cov : B < m0 + 2 * (8 * k8))
    (hok : ∀ p : ℕ, p.Prime → m0 ≤ p → ok p = true)
    (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7)
    (hcheck : (2 * prodOdd8 ok B m0 k8 + 1) ^ 2 ≤ A !) : False := by
  obtain ⟨y, hy1, hy2⟩ := exists_y_bound (hA49.trans hnA) hsol hfree
  have hy3 : y ≤ 2 * prodOdd8 ok B m0 k8 := hy2.trans (Nat.mul_le_mul_left 2
    (primes_prod_le_prodOdd8 ok A B m0 k8 n hnA hnB hA49 hm0_odd hm0_lo hm0_hi hB_cov hok))
  have hsq : (y + 1) ^ 2 ≤ (2 * prodOdd8 ok B m0 k8 + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hfact : A ! ≤ n ! := Nat.factorial_le hnA
  omega

private theorem interval_elim_pow (ok : ℕ → Bool)
    (A B m0 k8 M n x : ℕ) (hnA : A ≤ n) (hnB : n ≤ B) (hA49 : 49 ≤ A)
    (hm0_odd : m0 % 2 = 1) (hm0_lo : A / 7 < m0) (hm0_hi : m0 ≤ A / 7 + 2)
    (hB_cov : B < m0 + 2 * (8 * k8))
    (hok : ∀ p : ℕ, p.Prime → m0 ≤ p → ok p = true)
    (hM : prodOdd8 ok B m0 k8 ≤ M)
    (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7)
    (hcheck : (2 * M + 1) ^ 2 ≤
      ((A / 3) ^ 100) ^ (A / 100) * (A / 3) ^ (A % 100)) : False := by
  obtain ⟨y, hy1, hy2⟩ := exists_y_bound (hA49.trans hnA) hsol hfree
  have hy3 : y ≤ 2 * M := hy2.trans (Nat.mul_le_mul_left 2
    ((primes_prod_le_prodOdd8 ok A B m0 k8 n hnA hnB hA49 hm0_odd hm0_lo hm0_hi hB_cov hok).trans
      hM))
  have hsq : (y + 1) ^ 2 ≤ (2 * M + 1) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hpow : ((A / 3) ^ 100) ^ (A / 100) * (A / 3) ^ (A % 100) = (A / 3) ^ A := by
    rw [← pow_mul, ← pow_add, show 100 * (A / 100) + A % 100 = A by omega]
  have hfact : (A / 3) ^ A ≤ n ! :=
    (div_three_pow_le_factorial A).trans (Nat.factorial_le hnA)
  omega

private theorem chk_449_0 : prodOdd8 ok47 618 65 20 ≤ 1121 * 10000 ^ 95 * 100 := by decide
private theorem chk_449_1 : prodOdd8 ok47 618 385 15 ≤ 6619 * 10000 ^ 24 := by decide

private theorem bound_449_618 :
    prodOdd8 ok47 618 65 35 ≤ (1121 * 10000 ^ 95 * 100) * (6619 * 10000 ^ 24) := by
  rw [show (35 : ℕ) = 20 + 15 by decide, prodOdd8_add]
  exact Nat.mul_le_mul chk_449_0 chk_449_1

private theorem elim_449_618 {n x : ℕ} (hn1 : 449 ≤ n) (hn2 : n ≤ 618) (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7) : False :=
  interval_elim_pow ok47 449 618 65 35 _ n x hn1 hn2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun p hp hmp => ok47_of_prime hp (by omega)) bound_449_618
    hsol hfree (by decide)

private theorem chk_619_0 : prodOdd8 ok47 885 89 20 ≤ 2754 * 10000 ^ 121 * 1000 := by decide
private theorem chk_619_1 : prodOdd8 ok47 885 409 20 ≤ 1046 * 10000 ^ 37 * 100 := by decide
private theorem chk_619_2 : prodOdd8 ok47 885 729 10 ≤ 6121 * 10000 ^ 16 * 100 := by decide

private theorem bound_619_885 :
    prodOdd8 ok47 885 89 50 ≤
      (2754 * 10000 ^ 121 * 1000) *
        ((1046 * 10000 ^ 37 * 100) * (6121 * 10000 ^ 16 * 100)) := by
  rw [show (50 : ℕ) = 20 + (20 + 10) by decide, prodOdd8_add, prodOdd8_add]
  exact Nat.mul_le_mul chk_619_0 (Nat.mul_le_mul chk_619_1 chk_619_2)

private theorem elim_619_885 {n x : ℕ} (hn1 : 619 ≤ n) (hn2 : n ≤ 885) (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7) : False :=
  interval_elim_pow ok47 619 885 89 50 _ n x hn1 hn2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun p hp hmp => ok47_of_prime hp (by omega)) bound_619_885
    hsol hfree (by decide)

private theorem chk_886_0 : prodOdd8 ok47 1305 127 20 ≤ 4142 * 10000 ^ 157 * 100 := by decide
private theorem chk_886_1 : prodOdd8 ok47 1305 447 20 ≤ 5001 * 10000 ^ 55 := by decide
private theorem chk_886_2 : prodOdd8 ok47 1305 767 20 ≤ 2440 * 10000 ^ 32 * 100 := by decide
private theorem chk_886_3 : prodOdd8 ok47 1305 1087 14 ≤ 3643 * 10000 ^ 24 * 100 := by decide

private theorem bound_886_1305 :
    prodOdd8 ok47 1305 127 74 ≤
      (4142 * 10000 ^ 157 * 100) * ((5001 * 10000 ^ 55) *
        ((2440 * 10000 ^ 32 * 100) * (3643 * 10000 ^ 24 * 100))) := by
  rw [show (74 : ℕ) = 20 + (20 + (20 + 14)) by decide, prodOdd8_add, prodOdd8_add, prodOdd8_add]
  exact Nat.mul_le_mul chk_886_0 (Nat.mul_le_mul chk_886_1
    (Nat.mul_le_mul chk_886_2 chk_886_3))

private theorem elim_886_1305 {n x : ℕ} (hn1 : 886 ≤ n) (hn2 : n ≤ 1305) (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7) : False :=
  interval_elim_pow ok47 886 1305 127 74 _ n x hn1 hn2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun p hp hmp => ok47_of_prime hp (by omega)) bound_886_1305
    hsol hfree (by decide)

private theorem chk_1306_0 : prodOdd8 ok47 2026 187 20 ≤ 8380 * 10000 ^ 197 * 100 := by decide
private theorem chk_1306_1 : prodOdd8 ok47 2026 507 20 ≤ 1514 * 10000 ^ 83 * 100 := by decide
private theorem chk_1306_2 : prodOdd8 ok47 2026 827 20 ≤ 3506 * 10000 ^ 53 * 100 := by decide
private theorem chk_1306_3 : prodOdd8 ok47 2026 1147 20 ≤ 8277 * 10000 ^ 32 * 100 := by decide
private theorem chk_1306_4 : prodOdd8 ok47 2026 1467 20 ≤ 1463 * 10000 ^ 34 * 100 := by decide
private theorem chk_1306_5 : prodOdd8 ok47 2026 1787 15 ≤ 2575 * 10000 ^ 23 * 1000 := by decide

private theorem bound_1306_2026 :
    prodOdd8 ok47 2026 187 115 ≤
      (8380 * 10000 ^ 197 * 100) * ((1514 * 10000 ^ 83 * 100) *
        ((3506 * 10000 ^ 53 * 100) * ((8277 * 10000 ^ 32 * 100) *
          ((1463 * 10000 ^ 34 * 100) * (2575 * 10000 ^ 23 * 1000))))) := by
  rw [show (115 : ℕ) = 20 + (20 + (20 + (20 + (20 + 15)))) by decide]
  iterate 5 rw [prodOdd8_add]
  exact Nat.mul_le_mul chk_1306_0 (Nat.mul_le_mul chk_1306_1 (Nat.mul_le_mul chk_1306_2
    (Nat.mul_le_mul chk_1306_3 (Nat.mul_le_mul chk_1306_4 chk_1306_5))))

private theorem elim_1306_2026 {n x : ℕ} (hn1 : 1306 ≤ n) (hn2 : n ≤ 2026)
    (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7) : False :=
  interval_elim_pow ok47 1306 2026 187 115 _ n x hn1 hn2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun p hp hmp => ok47_of_prime hp (by omega)) bound_1306_2026
    hsol hfree (by decide)

private theorem chk_2027_0 : prodOdd8 ok47 2699 291 20 ≤ 5481 * 10000 ^ 187 * 10 := by decide
private theorem chk_2027_1 : prodOdd8 ok47 2699 611 20 ≤ 1474 * 10000 ^ 105 * 100 := by decide
private theorem chk_2027_2 : prodOdd8 ok47 2699 931 20 ≤ 1752 * 10000 ^ 69 := by decide
private theorem chk_2027_3 : prodOdd8 ok47 2699 1251 20 ≤ 8061 * 10000 ^ 43 := by decide
private theorem chk_2027_4 : prodOdd8 ok47 2699 1571 20 ≤ 1491 * 10000 ^ 34 := by decide
private theorem chk_2027_5 : prodOdd8 ok47 2699 1891 20 ≤ 1408 * 10000 ^ 31 * 100 := by decide
private theorem chk_2027_6 : prodOdd8 ok47 2699 2211 20 ≤ 7483 * 10000 ^ 32 * 1000 := by decide
private theorem chk_2027_7 : prodOdd8 ok47 2699 2531 11 ≤ 1114 * 10000 ^ 19 * 1000 := by decide

private theorem bound_2027_2699 :
    prodOdd8 ok47 2699 291 151 ≤
      (5481 * 10000 ^ 187 * 10) * ((1474 * 10000 ^ 105 * 100) *
        ((1752 * 10000 ^ 69) * ((8061 * 10000 ^ 43) *
          ((1491 * 10000 ^ 34) * ((1408 * 10000 ^ 31 * 100) *
            ((7483 * 10000 ^ 32 * 1000) * (1114 * 10000 ^ 19 * 1000))))))) := by
  rw [show (151 : ℕ) = 20 + (20 + (20 + (20 + (20 + (20 + (20 + 11)))))) by decide]
  iterate 7 rw [prodOdd8_add]
  exact Nat.mul_le_mul chk_2027_0 (Nat.mul_le_mul chk_2027_1 (Nat.mul_le_mul chk_2027_2
    (Nat.mul_le_mul chk_2027_3 (Nat.mul_le_mul chk_2027_4 (Nat.mul_le_mul chk_2027_5
      (Nat.mul_le_mul chk_2027_6 chk_2027_7))))))

private theorem elim_2027_2699 {n x : ℕ} (hn1 : 2027 ≤ n) (hn2 : n ≤ 2699)
    (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7) : False :=
  interval_elim_pow ok47 2027 2699 291 151 _ n x hn1 hn2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun p hp hmp => ok47_of_prime hp (by omega)) bound_2027_2699
    hsol hfree (by decide)

private theorem not_brocard_between_49_2699 {n x : ℕ} (hn1 : 49 ≤ n) (hn2 : n < 2700)
    (hsol : n ! + 1 = x ^ 2)
    (hfree : (x - 1).IsPowerFree 7 ∨ (x + 1).IsPowerFree 7) : False := by
  have hok7 : ∀ m0 : ℕ, 8 ≤ m0 → ∀ p : ℕ, p.Prime → m0 ≤ p → ok7 p = true :=
    fun _ hm0 p hp hmp => ok7_of_prime hp (hm0.trans hmp)
  have hok19 : ∀ m0 : ℕ, 20 ≤ m0 → ∀ p : ℕ, p.Prime → m0 ≤ p → ok19 p = true :=
    fun _ hm0 p hp hmp => ok19_of_prime hp (hm0.trans hmp)
  have hok47 : ∀ m0 : ℕ, 48 ≤ m0 → ∀ p : ℕ, p.Prime → m0 ≤ p → ok47 p = true :=
    fun _ hm0 p hp hmp => ok47_of_prime hp (hm0.trans hmp)
  by_cases h57 : n ≤ 57
  · exact interval_elim_fact ok7 49 57 9 4 n x hn1 h57 (by decide) (by decide) (by decide)
      (by decide) (by decide) (hok7 9 (by decide)) hsol hfree (by decide)
  by_cases h65 : n ≤ 65
  · exact interval_elim_fact ok7 58 65 9 4 n x (by omega) h65 (by decide) (by decide) (by decide)
      (by decide) (by decide) (hok7 9 (by decide)) hsol hfree (by decide)
  by_cases h72 : n ≤ 72
  · exact interval_elim_fact ok7 66 72 11 4 n x (by omega) h72 (by decide) (by decide) (by decide)
      (by decide) (by decide) (hok7 11 (by decide)) hsol hfree (by decide)
  by_cases h77 : n ≤ 77
  · exact interval_elim_fact ok7 73 77 11 5 n x (by omega) h77 (by decide) (by decide) (by decide)
      (by decide) (by decide) (hok7 11 (by decide)) hsol hfree (by decide)
  by_cases h88 : n ≤ 88
  · exact interval_elim_fact ok7 78 88 13 5 n x (by omega) h88 (by decide) (by decide) (by decide)
      (by decide) (by decide) (hok7 13 (by decide)) hsol hfree (by decide)
  by_cases h100 : n ≤ 100
  · exact interval_elim_fact ok7 89 100 13 6 n x (by omega) h100 (by decide) (by decide)
      (by decide) (by decide) (by decide) (hok7 13 (by decide)) hsol hfree (by decide)
  by_cases h118 : n ≤ 118
  · exact interval_elim_fact ok7 101 118 15 7 n x (by omega) h118 (by decide) (by decide)
      (by decide) (by decide) (by decide) (hok7 15 (by decide)) hsol hfree (by decide)
  by_cases h132 : n ≤ 132
  · exact interval_elim_fact ok7 119 132 19 8 n x (by omega) h132 (by decide) (by decide)
      (by decide) (by decide) (by decide) (hok7 19 (by decide)) hsol hfree (by decide)
  by_cases h165 : n ≤ 165
  · exact interval_elim_pow ok19 133 165 21 10 _ n x (by omega) h165 (by decide) (by decide)
      (by decide) (by decide) (by decide) (hok19 21 (by decide)) le_rfl hsol hfree (by decide)
  by_cases h210 : n ≤ 210
  · exact interval_elim_pow ok19 166 210 25 12 _ n x (by omega) h210 (by decide) (by decide)
      (by decide) (by decide) (by decide) (hok19 25 (by decide)) le_rfl hsol hfree (by decide)
  by_cases h266 : n ≤ 266
  · exact interval_elim_pow ok19 211 266 31 15 _ n x (by omega) h266 (by decide) (by decide)
      (by decide) (by decide) (by decide) (hok19 31 (by decide)) le_rfl hsol hfree (by decide)
  by_cases h328 : n ≤ 328
  · exact interval_elim_pow ok19 267 328 39 19 _ n x (by omega) h328 (by decide) (by decide)
      (by decide) (by decide) (by decide) (hok19 39 (by decide)) le_rfl hsol hfree (by decide)
  by_cases h448 : n ≤ 448
  · exact interval_elim_pow ok47 329 448 49 25 _ n x (by omega) h448 (by decide) (by decide)
      (by decide) (by decide) (by decide) (hok47 49 (by decide)) le_rfl hsol hfree (by decide)
  by_cases h618 : n ≤ 618
  · exact elim_449_618 (by omega) h618 hsol hfree
  by_cases h885 : n ≤ 885
  · exact elim_619_885 (by omega) h885 hsol hfree
  by_cases h1305 : n ≤ 1305
  · exact elim_886_1305 (by omega) h1305 hsol hfree
  by_cases h2026 : n ≤ 2026
  · exact elim_1306_2026 (by omega) h2026 hsol hfree
  exact elim_2027_2699 (by omega) (by omega) hsol hfree

end BrocardRamanujanSevenFree

@[expose] public section

open BrocardRamanujanSevenFree in
/-- **Brocard–Ramanujan solutions with $x - 1$ or $x + 1$ seven-free.** If natural numbers $n$
and $x$ satisfy $n! + 1 = x^2$ and $x - 1$ or $x + 1$ is $7$-free, then $(n, x)$ is one of
$(4, 5)$, $(5, 11)$ and $(7, 71)$.

Source: Abderrahim Makki Naciri, *On the Brocard-Ramanujan Equation with 7-Free
Integers and Prime Powers*, INTEGERS 25 (2025), Article A71, Theorem 1(i),
second sentence (`integers-2025-A71-thm-1`). -/
theorem brocardRamanujan_sevenFree_subset :
    {p : ℕ × ℕ | p.1 ! + 1 = p.2 ^ 2 ∧
      ((p.2 - 1).IsPowerFree 7 ∨ (p.2 + 1).IsPowerFree 7)} ⊆
      {(4, 5), (5, 11), (7, 71)} := by
  rintro ⟨n, x⟩ ⟨hsol, hfree⟩
  dsimp only at hsol hfree
  by_cases hn8 : n < 8
  · interval_cases n <;> norm_num [Nat.factorial] at hsol
    · exact (sq_ne_of_between 1 (by decide) (by decide) hsol.symm).elim
    · exact (sq_ne_of_between 1 (by decide) (by decide) hsol.symm).elim
    · exact (sq_ne_of_between 1 (by decide) (by decide) hsol.symm).elim
    · exact (sq_ne_of_between 2 (by decide) (by decide) hsol.symm).elim
    · have hx : x = 5 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsol.symm
      subst x
      simp
    · have hx : x = 11 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsol.symm
      subst x
      simp
    · exact (sq_ne_of_between 26 (by decide) (by decide) hsol.symm).elim
    · have hx : x = 71 := Nat.pow_left_injective (by decide : 2 ≠ 0) hsol.symm
      subst x
      simp
  · by_cases hn49 : n ≤ 48
    · exact (not_brocard_between_8_48 (by omega) hn49 hsol).elim
    · have hn2700 := lt_2700_of_brocard (by omega) hsol hfree
      exact (not_brocard_between_49_2699 (by omega) hn2700 hsol hfree).elim

end

end MetaMathlibExt
