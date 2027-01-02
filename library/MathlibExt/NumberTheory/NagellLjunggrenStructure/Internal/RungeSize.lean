/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- A dyadic estimate tight enough at the endpoint s = 29.
private theorem fifth_power_le {s : ℕ} (hs : 29 ≤ s) : (2 * s) ^ 5 ≤ 2 ^ (s + 1) := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    calc
      (2 * (s + 1)) ^ 5 ≤ (2 * s) ^ 5 * 2 := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
        ring_nf
        omega
      _ ≤ 2 ^ (s + 1) * 2 := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

private theorem fifth_power_bounds {r s l m : ℕ} (hr : 29 ≤ r) (hrs : r ≤ s) (hl : 3 ≤ l)
    (hub : l ≤ (2 * r) ^ r) (hm : m * l ≤ s * l + s * r) :
    (m + 3) ^ 5 ≤ 2 ^ ((s + 1) * 2) ∧
    (l ^ (m + 1)) ^ 5 ≤ 2 ^ ((s + 1) * (s * (s + 1)) + 5 * s ^ 2) := by
  have hs := hr.trans hrs
  have hf := fifth_power_le hs
  have ht : (m - s) * l ≤ s ^ 2 := by
    rw [Nat.sub_mul, sq]
    have := Nat.mul_le_mul_left s hrs
    omega
  constructor
  · have hms : m + 3 ≤ (2 * s) ^ 2 := by
      have h3 := (Nat.mul_le_mul_left (m - s) hl).trans ht
      have hs2 := Nat.mul_le_mul_left s hs
      rw [sq] at h3
      ring_nf at hs2 h3 ⊢
      omega
    calc
      _ ≤ ((2 * s) ^ 2) ^ 5 := Nat.pow_le_pow_left hms _
      _ = ((2 * s) ^ 5) ^ 2 := pow_right_comm _ _ _
      _ ≤ (2 ^ (s + 1)) ^ 2 := Nat.pow_le_pow_left hf _
      _ = _ := (pow_mul _ _ _).symm
  -- Use the upper bound on l only for the first s+1 powers. For the rest, l ≤ 2^l suffices.
  have hl' : l ≤ (2 * s) ^ s :=
    hub.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hrs) _).trans
      (Nat.pow_le_pow_right (by omega) hrs))
  have hsplit : l ^ (m + 1) ≤ (2 * s) ^ (s * (s + 1)) * 2 ^ (s ^ 2) := by
    calc
      _ ≤ l ^ (s + 1 + (m - s)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = l ^ (s + 1) * l ^ (m - s) := pow_add _ _ _
      _ ≤ ((2 * s) ^ s) ^ (s + 1) * (2 ^ l) ^ (m - s) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hl' _) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul, mul_comm l]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht)
  refine (Nat.pow_le_pow_left hsplit 5).trans ?_
  rw [mul_pow, pow_right_comm (2 * s), pow_right_comm 2 (s ^ 2), pow_add 2,
    pow_mul 2 (s + 1), pow_mul 2 5]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hf _)

private theorem exponent_bound {s : ℕ} (hs : 29 ≤ s) :
    (5 + (s + 1) * 2 * 4 + ((s + 1) * (s * (s + 1)) + 5 * s ^ 2) * 2) * 2 < s ^ 3 * 5 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  ring_nf
  omega

-- The square of the threshold already fits below the base x^k.
public theorem runge_size_sq {r s k x l m : ℕ} (hr : 29 ≤ r) (hrs : r ≤ s) (hk : s ^ 3 ≤ k)
    (hx : 2 ≤ x) (hl : 3 ≤ l) (hub : l ≤ (2 * r) ^ r) (hm : m * l ≤ s * l + s * r) :
    (2 * (m + 3) ^ 4 * l ^ (2 * m + 2)) ^ 2 < x ^ k := by
  obtain ⟨h1, h2⟩ := fifth_power_bounds hr hrs hl hub hm
  apply (Nat.pow_lt_pow_iff_left (by decide : 5 ≠ 0)).mp
  calc
    _ = (2 ^ 5 * ((m + 3) ^ 5) ^ 4 * ((l ^ (m + 1)) ^ 5) ^ 2) ^ 2 := by
      rw [pow_right_comm _ 2 5, show 2 * m + 2 = (m + 1) * 2 by omega, pow_mul l,
        mul_pow _ _ 5, mul_pow _ _ 5, pow_right_comm (m + 3) 4 5, pow_right_comm (l ^ (m + 1)) 2 5]
    _ ≤ (2 ^ 5 * (2 ^ ((s + 1) * 2)) ^ 4 *
        (2 ^ ((s + 1) * (s * (s + 1)) + 5 * s ^ 2)) ^ 2) ^ 2 := by gcongr
    _ = 2 ^ ((5 + (s + 1) * 2 * 4 + ((s + 1) * (s * (s + 1)) + 5 * s ^ 2) * 2) * 2) := by
      simp only [← pow_mul, ← pow_add]
    _ < 2 ^ (s ^ 3 * 5) := Nat.pow_lt_pow_right (by decide) (exponent_bound (hr.trans hrs))
    _ ≤ (x ^ k) ^ 5 := by rw [pow_mul]; gcongr; omega

open ArithmeticFunction

private theorem strip_minFac {n j : ℕ} (hΩ : j + 2 ≤ cardFactors n) :
    n.minFac.Prime ∧ n.minFac ≤ (n / n.minFac).minFac ∧ j + 1 ≤ cardFactors (n / n.minFac) := by
  have hn : 1 < n := cardFactors_pos_iff_one_lt.mp (by omega)
  have hp := Nat.minFac_prime hn.ne'
  have hq0 := Nat.div_pos (Nat.minFac_le (show 0 < n by omega)) hp.pos
  have he := cardFactors_mul hp.ne_zero hq0.ne'
  rw [Nat.mul_div_cancel' (Nat.minFac_dvd n), cardFactors_apply_prime hp] at he
  have hq : 1 < n / n.minFac := cardFactors_pos_iff_one_lt.mp (by omega)
  refine ⟨hp, Nat.minFac_le_of_dvd (Nat.minFac_prime hq.ne').two_le ?_, by omega⟩
  exact (Nat.minFac_dvd _).trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))

-- Remove the least prime factor twice, counting multiplicity.
public theorem runge_decomposition {n : ℕ} (hm : 29 ≤ n.minFac)
    (hΩ : 5 ≤ ArithmeticFunction.cardFactors n) :
    ∃ r s k : ℕ, r = n.minFac ∧ s = (n / r).minFac ∧ n = r * s * k ∧
      r.Prime ∧ s.Prime ∧ 29 ≤ r ∧ r ≤ s ∧ s ≤ k.minFac ∧ s ^ 3 ≤ k := by
  let r := n.minFac
  let s := (n / r).minFac
  let k := (n / r) / s
  obtain ⟨hr, hrs, h4⟩ := strip_minFac (j := 3) hΩ
  obtain ⟨hs, hsk, h3⟩ := strip_minFac (j := 2) h4
  refine ⟨r, s, k, rfl, rfl, ?_, hr, hs, hm, hrs, hsk, ?_⟩
  · have hsk' : s * k = n / r := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    rw [mul_assoc, hsk']
    exact (Nat.mul_div_cancel' (Nat.minFac_dvd _)).symm
  have hk : 1 < k := cardFactors_pos_iff_one_lt.mp (lt_of_lt_of_le (by decide) h3)
  calc
    s ^ 3 ≤ s ^ k.primeFactorsList.length := Nat.pow_le_pow_right hs.pos h3
    _ ≤ k.primeFactorsList.prod := by
      apply List.pow_length_le_prod
      intro p hp
      exact hsk.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp))
    _ = k := Nat.prod_primeFactorsList (by omega)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
