/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenTaylorGap
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenCassels
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenConsecutive
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- Modulo l² only the first two terms of the geometric sum are needed.
private theorem square_dvd_base {X u p l : ℕ} (hx : 2 ≤ X) (hp : 2 ≤ p)
    (hl : l.Prime) (ho : Odd l) (hd : l ∣ X) (hu : (X ^ p - 1) / (X - 1) = u ^ l) :
    l ^ 2 ∣ X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  let a := ∑ i ∈ range k, X ^ i
  have h : X + X ^ 2 * a + 1 = u ^ l := by
    rw [← hu, ← Nat.geomSum_eq hx, sum_range_add]
    simp only [a, sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add, mul_sum, pow_add]
    ring
  have hd2 : l ^ 2 ∣ X ^ 2 * a := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
  have hd' : l ∣ X + X ^ 2 * a := dvd_add hd ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd2)
  have hsq := (center_dvd (by omega) hl ho hd' h).2
  exact (Nat.dvd_add_iff_left hd2).mpr hsq

private theorem power_lower {X v p l : ℕ} (hx : 2 ≤ X) (hv : 2 ≤ v)
    (hp : p.Prime) (ho : Odd p) (hl : l.Prime) (hl' : Odd l) (he : X ^ p + 1 = v ^ l) :
    p ^ (l - 1) ≤ X + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd := consecutive_prime_dvd hx hv hp ho hl hl' he
  have hd' : p ∣ X + 1 := by
    simpa only [hp.minFac_eq] using even_minFac_dvd hx hv hp.two_le ho hl hl' he
  have hnd : ¬p ∣ X := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hd')
  have hm := Nat.multiplicity_pow_add_pow ho hd' hnd ho
  rw [one_pow, he, Nat.multiplicity_pow, Nat.multiplicity_self hp.one_lt] at hm
  have hm1 : 1 ≤ multiplicity p v :=
    (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega : v ≠ 0)).mp (by simpa using hd)
  apply Nat.le_of_dvd (by omega)
  rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (by omega : X + 1 ≠ 0)]
  have := Nat.mul_le_mul_left l hm1
  omega

-- Write l = p + d. The factor (l/p)^(p-1) costs at most exp(d),
-- while p^d ≥ 7^d and d ≥ 2.
private theorem power_comparison {p l : ℕ} (hp : 7 ≤ p) (hl : p + 2 ≤ l) :
    5 * l ^ (p - 1) ≤ p ^ (l - 1) := by
  let d := l - p
  have hd : 2 ≤ d := by unfold d; omega
  have hdp : l = d + p := (Nat.sub_add_cancel (by omega : p ≤ l)).symm
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hratio : ((l : ℝ) / p) ^ (p - 1) ≤ 3 ^ d := by
    have hle : (l : ℝ) / p ≤ Real.exp ((d : ℝ) / p) := by
      rw [hdp, Nat.cast_add, add_div, div_self hp0.ne']
      exact Real.add_one_le_exp _
    calc
      _ ≤ Real.exp ((d : ℝ) / p) ^ (p - 1) := by gcongr
      _ ≤ Real.exp ((d : ℝ) / p) ^ p :=
        pow_le_pow_right₀ (Real.one_le_exp (by positivity)) (Nat.sub_le _ _)
      _ = Real.exp 1 ^ d := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_cancel₀ _ hp0.ne', mul_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hbase : l ^ (p - 1) ≤ 3 ^ d * p ^ (p - 1) := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hratio
    exact_mod_cast hratio
  have hd' : 5 * 3 ^ d ≤ p ^ d := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
    rw [hk, pow_add, pow_add, ← mul_assoc]
    gcongr <;> norm_num <;> nlinarith
  calc
    _ ≤ 5 * (3 ^ d * p ^ (p - 1)) := Nat.mul_le_mul_left _ hbase
    _ ≤ p ^ d * p ^ (p - 1) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hd'
    _ = _ := by rw [← pow_add, show d + (p - 1) = l - 1 by omega]

public theorem even_lower {X u v p l n : ℕ} (hx : 2 ≤ X) (hv : 2 ≤ v)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hl : l.Prime) (hl5 : 5 ≤ l) (hne : p ≠ l)
    (hu : (X ^ p - 1) / (X - 1) = u ^ l) (he : X ^ p + 1 = v ^ l) (hn : n < p) :
    2 * l ^ scaleExp l n < X - 1 := by
  have : Fact l.Prime := ⟨hl⟩
  have ho := hp.odd_of_ne_two (by omega)
  have hl' := hl.odd_of_ne_two (by omega)
  have hpos := Nat.one_le_pow (scaleExp l n) l hl.pos
  rcases lt_or_gt_of_ne hne with h | h
  · have hgap : p + 2 ≤ l := by
      have := Nat.odd_iff.mp ho
      have := Nat.odd_iff.mp hl'
      omega
    have hm : multiplicity l n.factorial = 0 := by
      by_contra! hpos'
      have hd : l ∣ n.factorial := by
        simpa using (Nat.pow_dvd_iff_le_multiplicity hl.ne_one (Nat.factorial_ne_zero n)).mpr
          (by omega : 1 ≤ multiplicity l n.factorial)
      exact (not_le_of_gt (hn.trans h)) (hl.dvd_factorial.mp hd)
    have hs : scaleExp l n ≤ p - 1 := by unfold scaleExp; omega
    have hle := Nat.pow_le_pow_right hl.pos hs
    have hpow := (power_comparison hp7 hgap).trans (power_lower hx hv hp ho hl hl' he)
    omega
  · have hdx := consecutive_small_dvd hv hl h.le he
    have hdx' := square_dvd_base hx hp.two_le hl hl' hdx hu
    have hlarge := consecutive_growth hx hv hp hl hl' h he hdx'
    have hs : scaleExp l n + 1 ≤ 2 * p - 2 := by
      have hmono := (scaleExp_strict hl).monotone (show n ≤ p - 1 by omega)
      have hm := multiplicity_factorial_lt_of_ne_zero l (by omega : p - 1 ≠ 0)
      unfold scaleExp at *
      omega
    have hle := Nat.pow_le_pow_right hl.pos hs
    rw [pow_succ'] at hle
    have := Nat.mul_le_mul_right (l ^ scaleExp l n) hl5
    omega

end MetaMathlibExt.NagellLjunggrenStructure.Internal
