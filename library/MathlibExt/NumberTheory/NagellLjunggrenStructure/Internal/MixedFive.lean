/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Pow
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.CubeReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RamifiedProduct
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RamifiedProductSize
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RungeCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Polynomial

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- A prime divisor of the short length s cannot divide a sum of length p^i.
private theorem short_coprime {x p s i : ℕ} (hx : 2 ≤ x) (hp : p.Prime) (hs : 1 < s)
    (hsp : s < p) (hi : i ≠ 0) : Nat.Coprime ((x ^ (p ^ i) - 1) / (x - 1)) s := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro q hq hqs
  have hqp := (Nat.le_of_dvd (show 0 < s by omega) hqs).trans_lt hsp
  by_cases hd : q ∣ x - 1
  · intro hdiv
    have hqi := ((geom_modEq_length hx hd (p ^ i)).dvd_iff (dvd_refl q)).mp hdiv
    exact hqp.ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqi))
  exact minFac_not_dvd_geom hx hq (hp.one_lt.trans_le (Nat.le_self_pow hi p))
    (by rw [hp.pow_minFac hi]; exact hqp.le) hd

-- The length-s sum at the penultimate base is coprime to both adjacent factors.
private theorem middle_fifth {x y n p s : ℕ} (hx : 2 ≤ x) (hp : p.Prime) (hs : 1 < s)
    (hsp : s < p) (hd : p ∣ x - 1) (hn : n = s * p ^ 5) (h : (x ^ n - 1) / (x - 1) = y ^ 5) :
    ∃ u : ℕ, ((x ^ (p ^ 4)) ^ s - 1) / (x ^ (p ^ 4) - 1) = u ^ 5 := by
  let X := x ^ (p ^ 4)
  let A := (X - 1) / (x - 1)
  let B := (X ^ s - 1) / (X - 1)
  let C := ((X ^ s) ^ p - 1) / (X ^ s - 1)
  have hp4 := pow_ne_zero 4 hp.ne_zero
  have hX := hx.trans (Nat.le_self_pow hp4 x)
  have hBA : B.Coprime A := geom_pair_coprime hx hp4 (short_coprime hx hp hs hsp (by decide))
  have hB : B.Coprime p := by
    have hpx : p ∣ X - 1 := hd.trans (Nat.sub_one_dvd_pow_sub_one _ _)
    exact (geom_modEq_length hX hpx s).gcd_eq.trans
      (Nat.coprime_of_lt_prime (by omega) hsp hp).symm.gcd_eq_one
  have hCB : C.Coprime B := geom_pair_coprime hX (by omega : s ≠ 0) hB
  have hprod : B * (A * C) = y ^ 5 := by
    have hA : x - 1 ∣ X - 1 := Nat.sub_one_dvd_pow_sub_one _ _
    have hAB : B * A = (X ^ s - 1) / (x - 1) :=
      Nat.div_mul_div (Nat.sub_one_dvd_pow_sub_one X s) hA
    have he : x ^ n = (X ^ s) ^ p := by
      unfold X
      rw [← pow_mul, ← pow_mul, hn, show s * p ^ 5 = p ^ 4 * (s * p) by ring]
    rw [he] at h
    rw [show B * (A * C) = C * (B * A) by ring, hAB]
    exact (Nat.div_mul_div (Nat.sub_one_dvd_pow_sub_one (X ^ s) p)
      (hA.trans (Nat.sub_one_dvd_pow_sub_one X s))).trans h
  exact exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr (hBA.mul_right hCB.symm).gcd_eq_one) hprod

private theorem mixed_weight {p s : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) (hsp : s < p) :
    ∃ a m : ℕ, 0 < a ∧ a < 5 ∧ (s - 1) * (a + p) = m * 5 ∧ m ≤ p ^ 3 := by
  have hnd : ¬5 ∣ p := fun hd ↦ (by omega : 5 ≠ p)
    ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp hd)
  let a := 5 - p % 5
  have ha : 0 < a := by unfold a; omega
  have ha5 : a < 5 := by unfold a; omega
  have hd : 5 ∣ a + p := by unfold a; omega
  obtain ⟨m, hm⟩ := dvd_mul_of_dvd_right hd (s - 1)
  rw [mul_comm 5] at hm
  refine ⟨a, m, ha, ha5, hm, ?_⟩
  have hle : m * 5 ≤ p ^ 2 * 5 := by
    rw [← hm, show p ^ 2 * 5 = p * (5 * p) by ring]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (show m ≤ p ^ 2 by omega).trans (Nat.pow_le_pow_right hp.pos (by decide))

private theorem mixed_product {X p s a : ℕ} (hx : 2 ≤ X) (hs : 1 < s) (hsp : s < p)
    (ha : 0 < a) (ha5 : a < 5) :
    ∃ P : Polynomial ℕ, P.eval 0 = a ∧ P.eval₂ (Nat.castRingHom ℝ) (10 : ℝ)⁻¹ ≤ 10 ∧
      (((X ^ s - 1) / (X - 1) : ℕ) : ℝ) ^ a * ((((X ^ p) ^ s - 1) / (X ^ p - 1) : ℕ) : ℝ) =
        (X : ℝ) ^ ((s - 1) * (a + p)) *
          (1 + (X : ℝ)⁻¹ * P.eval₂ (Nat.castRingHom ℝ) ((X : ℝ)⁻¹)) := by
  obtain ⟨P, h0, hP⟩ := shifted_product_tail (by omega : 2 ≤ p) hs (le_refl 1) a 1
  simp only [geom_sum_one, pow_one, mul_one] at hP
  refine ⟨P, h0, ?_, ?_⟩
  · let t := (10 : ℝ)⁻¹
    have ht0 : 0 < t := by unfold t; norm_num
    have ht1 : t ≤ 1 := by unfold t; norm_num
    have hts := pow_le_pow_of_le_one ht0.le ht1 hsp.le
    have hb := product_bound (r := s) hs ha ha5 (show t = (2 * ((5 : ℕ) : ℝ))⁻¹ by
      unfold t; norm_num)
    have hb' : 1 + t * P.eval₂ (Nat.castRingHom ℝ) t ≤ 2 := by
      rw [← hP]
      refine le_trans ?_ hb
      gcongr
    change P.eval₂ (Nat.castRingHom ℝ) t ≤ 10
    rw [← mul_le_mul_iff_of_pos_left ht0]
    have he : t * 10 = 1 := inv_mul_cancel₀ (by norm_num)
    linarith only [he, hb']
  · have hxp := hx.trans (Nat.le_self_pow (by omega : p ≠ 0) X)
    rw [reciprocal_sum hx, reciprocal_sum hxp, Nat.cast_pow, ← inv_pow, ← hP,
      show (s - 1) * (a + p) = (s - 1) * a + p * (s - 1) by ring]
    simp only [pow_add, pow_mul, mul_pow]
    ring

-- For n = s p^5, combine the length-s factors at the last two bases.
public theorem mixed_five {x y n p s : ℕ} (hx : 2 ≤ x) (hp : p.Prime) (hp29 : 29 ≤ p)
    (hs : 1 < s) (hsp : s < p) (hd : p ∣ x - 1) (hn : n = s * p ^ 5)
    (h : (x ^ n - 1) / (x - 1) = y ^ 5) : False := by
  let X := x ^ (p ^ 4)
  have hx4 : 2 ^ (p ^ 4) ≤ X := Nat.pow_le_pow_left hx _
  have hX : 10 ≤ X := by
    have hp4 := Nat.le_self_pow (by decide : 4 ≠ 0) p
    exact (show 10 ≤ 2 ^ 4 by decide).trans
      ((Nat.pow_le_pow_right (by decide) (by omega)).trans hx4)
  obtain ⟨u, hu⟩ := middle_fifth hx hp hs hsp hd hn h
  have he : n = p ^ 5 * s := hn.trans (mul_comm _ _)
  rw [he] at h
  obtain ⟨_, v, _, hv⟩ := geom_split_pow hx h (short_coprime hx hp hs hsp (by decide))
  have hXp : x ^ (p ^ 5) = X ^ p := by rw [show X = x ^ (p ^ 4) from rfl, ← pow_mul, ← pow_succ]
  rw [hXp] at hv
  obtain ⟨a, m, ha, ha5, hm, hm3⟩ := mixed_weight hp hp29 hsp
  obtain ⟨P, h0, hb, hprod⟩ := mixed_product (by omega : 2 ≤ X) hs hsp ha ha5
  have hsize := fixed_size_sq hp29 hm3 (by decide : 5 ≤ 128) hx4
  have hnd : ¬5 ∣ P.eval 0 := by rw [h0]; exact Nat.not_dvd_of_pos_of_lt ha ha5
  have hbound : P.eval₂ (Nat.castRingHom ℝ) ((10 : ℕ) : ℝ)⁻¹ ≤ (10 : ℕ) := by
    simpa only [Nat.cast_ofNat] using hb
  apply runge_criterion (Y := X * (u ^ a * v)) (j := m + 1) (M := 5) P (by decide : Nat.Prime 5)
    (by omega) le_rfl (by decide) (by decide) (by decide) hX hnd hbound
    (by rw [show 2 * (m + 1) = 2 * m + 2 by omega]; exact hsize)
  change (X ^ s - 1) / (X - 1) = u ^ 5 at hu
  rw [hu, hv, hm] at hprod
  push_cast at hprod ⊢
  rw [pow_succ' (X : ℝ) m, mul_pow (X : ℝ) ((X : ℝ) ^ m), ← pow_mul (X : ℝ), mul_assoc, ← hprod]
  ring

end MetaMathlibExt.NagellLjunggrenStructure.Internal
