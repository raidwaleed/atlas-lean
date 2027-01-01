/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.NumberTheory.Multiplicity

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

public lemma geom_dvd_iff_length {X d r : ℕ} (hX : 2 ≤ X) (hd : d ∣ X - 1) :
    d ∣ ∑ i ∈ range r, X ^ i ↔ d ∣ r := by
  have hd' := Int.natCast_dvd_natCast.mpr hd
  rw [Nat.cast_sub (by omega), Nat.cast_one] at hd'
  have h := dvd_geom_sum₂_iff_of_dvd_sub (n := r) hd'
  rw [geom_sum₂_with_one, one_pow, mul_one] at h
  exact_mod_cast h

-- The geometric sum is congruent to r modulo X - 1. If the common factor
-- is r, the congruence even holds modulo r² since r is odd.
public lemma geom_common_factor {X r : ℕ} (hX : 2 ≤ X) (hr : r.Prime) (hr3 : 3 ≤ r) :
    ∃ c b : ℕ, (c = 1 ∨ c = r) ∧ (r ∣ X - 1 → c = r) ∧ (∑ i ∈ range r, X ^ i) = c * b ∧
      Nat.Coprime b c ∧ Nat.Coprime b (X - 1) := by
  let B := ∑ i ∈ range r, X ^ i
  let c := Nat.gcd B (X - 1)
  have hcB : c ∣ B := Nat.gcd_dvd_left _ _
  have hcX : c ∣ X - 1 := Nat.gcd_dvd_right _ _
  have hc : c = 1 ∨ c = r := (Nat.dvd_prime hr).mp ((geom_dvd_iff_length hX hcX).mp hcB)
  obtain ⟨b, hb⟩ := hcB
  have hbc : Nat.Coprime b c := by
    rcases hc with h1 | h1
    · simp [h1]
    rw [h1] at hcX hb ⊢
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro hd
    have hdiv := Int.natCast_dvd_natCast.mpr hcX
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hdiv
    obtain ⟨t, ht⟩ := hdiv
    have hs := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) t (hr.odd_of_ne_two (by omega))
    rw [← show (X : ℤ) = 1 + r * t by omega, geom_sum₂_with_one, one_pow, mul_one] at hs
    have hsq : r ^ 2 ∣ B := by rw [hb, pow_two]; exact Nat.mul_dvd_mul_left r hd
    have hsq' : (r : ℤ) ^ 2 ∣ ∑ i ∈ range r, (X : ℤ) ^ i := by exact_mod_cast hsq
    have hrr : r ^ 2 ∣ r ^ 1 := by
      rw [pow_one]
      exact_mod_cast (dvd_sub_right hsq').mp hs
    exact (by decide : ¬2 ≤ (1 : ℕ)) ((Nat.pow_dvd_pow_iff_le_right hr.one_lt).mp hrr)
  have hram (h : r ∣ X - 1) : c = r := by
    have hrc : r ∣ c := Nat.dvd_gcd ((geom_dvd_iff_length hX h).mpr (dvd_refl r)) h
    exact hc.resolve_left (fun h1 => hr.not_dvd_one (h1 ▸ hrc))
  refine ⟨c, b, hc, hram, hb, hbc, ?_⟩
  have hbB : b ∣ B := by rw [hb]; exact Nat.dvd_mul_left _ _
  have h := hbc.gcd_eq_one
  unfold c at h
  rw [← Nat.gcd_assoc, Nat.gcd_eq_left hbB] at h
  exact h

public theorem prime_split_pair {x y k r l : ℕ} (hx : 2 ≤ x) (hk : 0 < k) (hr : r.Prime)
    (hr3 : 3 ≤ r) (h : (x ^ (k * r) - 1) / (x - 1) = y ^ l) :
    ∃ c u w : ℕ, (c = 1 ∨ c = r) ∧ (r ∣ x ^ k - 1 → c = r) ∧
      c * ((x ^ k - 1) / (x - 1)) = u ^ l ∧ ((x ^ k) ^ r - 1) / (x ^ k - 1) = c * w ^ l := by
  have hX : 2 ≤ x ^ k := hx.trans (Nat.le_self_pow hk.ne' x)
  obtain ⟨c, b, hc, hram, he, hbc, hbx⟩ := geom_common_factor hX hr hr3
  let A := ∑ i ∈ range k, x ^ i
  have hA : A * (x - 1) = x ^ k - 1 := geom_sum_mul_of_one_le (by omega) _
  have hprod : b * (c * A) = y ^ l := by
    rw [← h, pow_mul, ← geom_sum_mul_of_one_le (show 1 ≤ x ^ k by omega) r, he, ← hA,
      ← mul_assoc (c * b), Nat.mul_div_cancel _ (by omega), mul_comm c b, mul_assoc]
  have cop := hbc.mul_right (hbx.of_dvd_right (show A ∣ x ^ k - 1 from ⟨x - 1, hA.symm⟩))
  obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow
    (by rw [gcd_eq_nat_gcd, cop.gcd_eq_one]; exact isUnit_one) hprod
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    ((mul_comm _ _).trans hprod)
  exact ⟨c, u, w, hc, hram, by rw [← Nat.geomSum_eq hx]; exact hu,
    by rw [← Nat.geomSum_eq hX, he, hw]⟩

public theorem prime_split {x y k r l : ℕ} (hx : 2 ≤ x) (hk : 0 < k) (hr : r.Prime)
    (hr3 : 3 ≤ r) (h : (x ^ (k * r) - 1) / (x - 1) = y ^ l) :
    ∃ c w : ℕ, (c = 1 ∨ c = r) ∧ ((x ^ k) ^ r - 1) / (x ^ k - 1) = c * w ^ l := by
  obtain ⟨c, _, w, hc, _, _, hw⟩ := prime_split_pair hx hk hr hr3 h
  exact ⟨c, w, hc, hw⟩

end MetaMathlibExt.NagellLjunggrenStructure.Internal
