/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Multiplicity
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.CubeReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PowerGap

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- At odd primes dividing x − 1, lifting the exponent gives vᵣ(n) = l vᵣ(y).
public theorem ramified_dvd_factorization {x y n l r : ℕ} (hx : 2 ≤ x) (hy : y ≠ 0)
    (hn : n ≠ 0) (hr : r.Prime) (ho : Odd r) (hd : r ∣ x - 1)
    (h : (x ^ n - 1) / (x - 1) = y ^ l) : l ∣ n.factorization r := by
  have : Fact r.Prime := ⟨hr⟩
  have hxr : ¬r ∣ x := by
    intro hdx
    have h1 := Nat.dvd_sub hdx hd
    rw [show x - (x - 1) = 1 by omega] at h1
    exact hr.not_dvd_one h1
  have hv := Nat.multiplicity_pow_sub_pow ho (show 1 < x from hx) hd hxr hn
  rw [one_pow, ← Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one x n), h] at hv
  simp only [Nat.multiplicity_eq_factorization hr,
    Nat.factorization_mul (by omega : x - 1 ≠ 0) (pow_ne_zero l hy), Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hv
  exact ⟨y.factorization r, (Nat.add_left_cancel hv).symm⟩

-- If the least prime does not divide x − 1, its final geometric factor is itself a power.
public theorem pure_last_factor {x y k r l : ℕ} (hx : 2 ≤ x) (hr : r.Prime)
    (hk : 1 < k) (hm : r ≤ k.minFac) (hd : ¬r ∣ x - 1)
    (h : (x ^ (k * r) - 1) / (x - 1) = y ^ l) :
    ∃ w : ℕ, 2 ≤ w ∧ ((x ^ k) ^ r - 1) / (x ^ k - 1) = w ^ l := by
  have hc := hr.coprime_iff_not_dvd.mpr (minFac_not_dvd_geom hx hr hk hm hd)
  obtain ⟨_, w, _, hw⟩ := geom_split_pow hx h hc.symm
  have hxk := hx.trans (Nat.le_self_pow (by omega : k ≠ 0) x)
  exact ⟨w, geom_root_ge hxk hr.one_lt hw, hw⟩

private theorem not_dvd_first_length {x w k r l : ℕ} (hx : 2 ≤ x) (hk : 1 < k)
    (hr : 2 ≤ r) (hle : r ≤ l) (hw : ((x ^ k) ^ r - 1) / (x ^ k - 1) = w ^ l) :
    ¬l ∣ k := by
  rintro ⟨a, ha⟩
  have ha0 : a ≠ 0 := by rintro rfl; rw [mul_zero] at ha; omega
  rw [ha, Nat.pow_mul'] at hw
  exact power_gap (hx.trans (Nat.le_self_pow ha0 x)) hr hle hw

-- When l divides the length, only the least prime can be l, and it occurs just once.
public theorem diagonal_reduction {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (h : (x ^ n - 1) / (x - 1) = y ^ l) (hm : 29 ≤ n.minFac)
    (hΩ : ArithmeticFunction.cardFactors n ≤ 4) (hd : l ∣ n) :
    n = l ∨ ∃ k w : ℕ, n = k * l ∧ 1 < k ∧ l < k.minFac ∧ 2 ≤ w ∧
      ((x ^ k) ^ l - 1) / (x ^ k - 1) = w ^ l := by
  by_cases he : n = l
  · exact Or.inl he
  let r := n.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr29 : 29 ≤ r := hm
  have hrd : r ∣ n := Nat.minFac_dvd n
  have hle : r ≤ l := Nat.minFac_le_of_dvd hl.two_le hd
  have hxr : ¬r ∣ x - 1 := by
    intro hdx
    have hrn := ramified_dvd_factorization hx (by omega) (by omega) hr
      (hr.odd_of_ne_two (by omega)) hdx h
    have hlow := Nat.le_of_dvd (hr.factorization_pos_of_dvd (by omega) hrd) hrn
    rw [← Nat.primeFactorsList_count_eq] at hlow
    have hhigh := (List.count_le_length.trans hΩ : n.primeFactorsList.count r ≤ 4)
    omega
  obtain ⟨k, hk⟩ := hrd
  rw [mul_comm] at hk
  have hk1 : 1 < k := by
    have hkn : k ≠ 0 := by rintro rfl; rw [zero_mul] at hk; omega
    have hlower := Nat.le_of_dvd (show 0 < n by omega) hd
    by_contra! hsmall
    rw [show k = 1 by omega, one_mul] at hk
    omega
  have hmk : r ≤ k.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hk1.ne').two_le
    ((Nat.minFac_dvd k).trans (by rw [hk]; exact dvd_mul_right _ _))
  rw [hk] at h hd
  obtain ⟨w, hw, hw'⟩ := pure_last_factor hx hr hk1 hmk hxr h
  have hnk := not_dvd_first_length hx hk1 hr.two_le hle hw'
  have hlr := (Nat.prime_dvd_prime_iff_eq hl hr).mp ((hl.dvd_mul.mp hd).resolve_left hnk)
  have hlt : r < k.minFac := hmk.lt_of_ne fun heq ↦ hnk (by rw [hlr, heq]; exact Nat.minFac_dvd _)
  rw [hlr] at hw' ⊢
  exact Or.inr ⟨k, w, hk, hk1, hlt, hw, hw'⟩

end MetaMathlibExt.NagellLjunggrenStructure.Internal
