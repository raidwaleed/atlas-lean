/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeSplit
import Mathlib.Algebra.GCDMonoid.Nat
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RungeSize

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- The lower block divides X - 1, while the upper block is congruent to p^j
-- modulo the chosen factor. Neither block shares a prime other than p with it.
private lemma ramified_block {x y k l p j : ℕ} (hx : 2 ≤ x) (hk : 0 < k) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hd : p ∣ x - 1) (h : (x ^ (k * p * p ^ j) - 1) / (x - 1) = y ^ l) :
    ∃ w : ℕ, ((x ^ k) ^ p - 1) / (x ^ k - 1) = p * w ^ l := by
  let X := x ^ k
  have hX : 2 ≤ X := hx.trans (Nat.le_self_pow hk.ne' x)
  have hpx : p ∣ X - 1 := hd.trans (Nat.sub_one_dvd_pow_sub_one x k)
  obtain ⟨c, b, _, hc, he, hbp, hbx⟩ := geom_common_factor hX hp hp3
  rw [hc hpx] at he hbp
  let A := ∑ i ∈ range k, x ^ i
  let D := ∑ i ∈ range (p ^ j), (X ^ p) ^ i
  have hA : A * (x - 1) = X - 1 := geom_sum_mul_of_one_le (by omega) k
  have hQ : p * b * (X - 1) = X ^ p - 1 := by
    rw [← he]
    exact geom_sum_mul_of_one_le (by omega) p
  have hXp := hX.trans (Nat.le_self_pow hp.ne_zero X)
  have hD : D * (X ^ p - 1) = x ^ (k * p * p ^ j) - 1 := by
    rw [pow_mul x (k * p), pow_mul x k]
    exact geom_sum_mul_of_one_le (by omega : 1 ≤ X ^ p) _
  have hbA := hbx.of_dvd_right (show A ∣ X - 1 from ⟨x - 1, hA.symm⟩)
  have hbD : Nat.Coprime b D := by
    have hb : b ∣ X ^ p - 1 := by rw [← hQ]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hg := Nat.gcd_dvd_left b D
    have hgj : Nat.gcd b D ∣ p ^ j :=
      (geom_dvd_iff_length hXp (hg.trans hb)).mp (Nat.gcd_dvd_right b D)
    have h1 := Nat.dvd_gcd hg hgj
    rw [(hbp.pow_right j).gcd_eq_one] at h1
    exact Nat.dvd_one.mp h1
  have hprod : b * (p * A * D) = y ^ l := by
    rw [← h, ← hD, ← hQ, ← hA, ← mul_assoc (p * b), ← mul_assoc D,
      Nat.mul_div_cancel _ (by omega)]
    ac_rfl
  have cop := (hbp.mul_right hbA).mul_right hbD
  obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) hprod
  exact ⟨w, by rw [← Nat.geomSum_eq hX, he, hw]⟩

public theorem ramified_split {x y n l p k : ℕ} (hx : 2 ≤ x) (hk : 0 < k) (hp : p.Prime)
    (hp3 : 3 ≤ p) (hd : p ∣ x - 1) (hn : n = k * p ^ 3)
    (h : (x ^ n - 1) / (x - 1) = y ^ l) :
    ∀ i : ℕ, i < 3 → ∃ w : ℕ, (((x ^ k) ^ (p ^ i)) ^ p - 1) / ((x ^ k) ^ (p ^ i) - 1) =
      p * w ^ l := by
  intro i hi
  have he : n = k * p ^ i * p * p ^ (2 - i) := by
    rw [hn, mul_assoc k (p ^ i) p, ← pow_succ, mul_assoc k, ← pow_add,
      show i + 1 + (2 - i) = 3 by omega]
  rw [he] at h
  rw [← pow_mul x k (p ^ i)]
  exact ramified_block hx (Nat.mul_pos hk (pow_pos hp.pos i)) hp hp3 hd h

-- The upper two factors have a common factor p. Weighting them by p - 1 and 1
-- absorbs it into a p-th power. The new base is itself a p-th power.
public theorem ramified_diagonal_data {x y n p : ℕ} (hx : 2 ≤ x) (hp : p.Prime)
    (hp29 : 29 ≤ p) (hd : p ∣ x - 1) (hpn : p ^ p ∣ n) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ p) :
    ∃ t j V : ℕ, 2 ≤ t ∧ 2 * p ≤ t ∧ 1 ≤ j ∧ (2 * (j + 2) ^ 4 * p ^ (2 * j)) ^ 2 < t ∧
      ((t ^ p - 1) / (t - 1)) ^ (p - 1) * (((t ^ p) ^ p - 1) / (t ^ p - 1)) *
        t ^ (j * p - (p - 1) * (2 * p - 1)) = V ^ p ∧ (p - 1) * (2 * p - 1) ≤ j * p := by
  obtain ⟨k, hk⟩ := (pow_dvd_pow p (show 3 ≤ p by omega)).trans hpn
  rw [mul_comm] at hk
  have hk0 : 0 < k := by
    by_contra! h0
    rw [show k = 0 by omega, zero_mul] at hk
    omega
  have hk3 : p ^ 3 ∣ k := by
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 3)).mp
    rw [← pow_add, mul_comm _ k, ← hk]
    exact (pow_dvd_pow p (by omega)).trans hpn
  have hkp : p ^ 3 ≤ k * p := (Nat.le_of_dvd hk0 hk3).trans (Nat.le_mul_of_pos_right _ hp.pos)
  let j := 2 * p
  let t := (x ^ k) ^ p
  have hbound : p ≤ (2 * p) ^ p := (show p ≤ 2 * p by omega).trans (Nat.le_self_pow hp.ne_zero _)
  have hj : j * p ≤ p * p + p * p := by unfold j; rw [two_mul, add_mul]
  have hsize : (2 * (j + 2) ^ 4 * p ^ (2 * j)) ^ 2 < t := by
    have hb := runge_size_sq hp29 le_rfl hkp hx (by omega) hbound hj
    rw [pow_mul x k] at hb
    refine lt_of_le_of_lt ?_ hb
    gcongr <;> omega
  have ht : 2 * p ≤ t := by
    calc
      2 * p ≤ 2 * (j + 2) ^ 4 * p ^ (2 * j) :=
        Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
          (Nat.le_self_pow (by omega) _)
      _ ≤ t := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hsize.le
  have hM : (p - 1) * (2 * p - 1) ≤ j * p := by
    rw [mul_comm j]
    exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hsplit := ramified_split hx hk0 hp (by omega) hd hk h
  obtain ⟨u, hu⟩ := hsplit 1 (by decide)
  obtain ⟨v, hv⟩ := hsplit 2 (by decide)
  rw [pow_one] at hu
  rw [pow_two p, pow_mul (x ^ k)] at hv
  have hprod : (p * u ^ p) ^ (p - 1) * (p * v ^ p) = (p * (u ^ (p - 1) * v)) ^ p := by
    rw [mul_pow p, mul_mul_mul_comm, ← pow_succ p, Nat.sub_add_cancel hp.pos,
      mul_pow p, mul_pow, pow_right_comm u]
  refine ⟨t, j, p * (u ^ (p - 1) * v) * (x ^ k) ^ (j * p - (p - 1) * (2 * p - 1)),
    by omega, ht, by omega, hsize, ?_, hM⟩
  unfold t
  rw [hu, hv, hprod, mul_pow (p * _), pow_right_comm (x ^ k)]

end MetaMathlibExt.NagellLjunggrenStructure.Internal
