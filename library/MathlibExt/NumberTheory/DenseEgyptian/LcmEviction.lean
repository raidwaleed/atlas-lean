/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DenseEgyptian.LcmTelescope
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing one prime-power threshold by a single unit fraction

Divisibility by `Nat.lcmUpto q` expresses the denominator bound without choosing
a largest prime factor. A numerator reduced modulo the jump in the lcm gives
the unit fraction to subtract.
-/

namespace MathlibExt.NumberTheory.DenseEgyptian

open Finset

/-- A rational has reduced denominator dividing a positive integer `k` exactly when it
can be expressed with integer numerator and denominator `k`. -/
public theorem den_dvd_iff_repr {r : ℚ} {k : ℕ} (hk : 0 < k) :
    r.den ∣ k ↔ ∃ z : ℤ, r = (z : ℚ) / k := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨r.num * c, ?_⟩
    have hc₀ : c ≠ 0 := by rintro rfl; simp_all
    rw [hc, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    calc
      r = (r.num : ℚ) / r.den := r.num_div_den.symm
      _ = _ := by field_simp [hc₀]
  · rintro ⟨z, rfl⟩
    exact_mod_cast (show (((z : ℚ) / k).den : ℤ) ∣ k by
      simpa only [Rat.divInt_eq_div, Int.cast_natCast] using Rat.den_dvd z k)

private theorem numerator_residue (r : ℚ) {K p : ℕ} (hK : 0 < K) (hp : 0 < p)
    (hr : r.den ∣ K * p) (hprev : ¬ r.den ∣ K) :
    ∃ (a : ℕ) (u : ℤ), 0 < a ∧ a < p ∧ r = (u : ℚ) / K + a / ((K : ℚ) * p) := by
  obtain ⟨z, hz⟩ := (den_dvd_iff_repr (r := r) (Nat.mul_pos hK hp)).mp hr
  let a := (z % (p : ℤ)).toNat
  let u := z / (p : ℤ)
  have hpz : (0 : ℤ) < p := Int.natCast_pos.mpr hp
  have ha : (a : ℤ) = z % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hpz.ne')
  have hap : a < p := by
    exact_mod_cast (show (a : ℤ) < p from ha.trans_lt (Int.emod_lt_of_pos _ hpz))
  have he : (a : ℤ) + (p : ℤ) * u = z := ha ▸ Int.emod_add_mul_ediv z p
  have heq : r = (u : ℚ) / K + a / ((K : ℚ) * p) := by
    rw [hz, ← he, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul]
    field_simp
    ring
  refine ⟨a, u, Nat.pos_of_ne_zero ?_, hap, heq⟩
  intro hzero
  apply hprev
  exact (den_dvd_iff_repr (r := r) hK).mpr ⟨u, by simpa [hzero] using heq⟩

/-- Let `q = j + 1` be a prime power. If the reduced denominator of `r` divides
`lcm(1, …, q)` but not `lcm(1, …, j)`, one positive denominator `n` from the same
lcm threshold removes that obstruction. Its reciprocal is at most `(p − 1) / lcm(1, …, q)`,
where `p` is the underlying prime.

Source: [G. Martin, *Denser Egyptian fractions* (p. 250, Lemma 16)][martin2000denser]. -/
public theorem exists_lcm_eviction (r : ℚ) {j : ℕ} (hq : IsPrimePow (j + 1))
    (hr : r.den ∣ (j + 1).lcmUpto) (hprev : ¬ r.den ∣ j.lcmUpto) :
    ∃ n : ℕ, 0 < n ∧ n ∣ (j + 1).lcmUpto ∧ ¬ n ∣ j.lcmUpto ∧
      (r - (1 : ℚ) / n).den ∣ j.lcmUpto ∧
      (1 : ℚ) / n ≤ (((j + 1).minFac : ℚ) - 1) / (j + 1).lcmUpto := by
  let p := (j + 1).minFac
  let K := j.lcmUpto
  have hp : 0 < p := Nat.minFac_pos _
  have hK : 0 < K := Nat.lcmUpto_pos _
  have hjump : (j + 1).lcmUpto = K * p := by simp [K, p, lcmUpto_succ_ratio j, hq]
  rw [hjump] at hr ⊢
  obtain ⟨a, u, ha, hap, heq⟩ := numerator_residue r hK hp hr hprev
  have hle : p ≤ j + 1 := Nat.minFac_le (Nat.succ_pos j)
  have haK : a ∣ K := Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨ha, by omega⟩)
  have had : a ∣ K * p := haK.trans (Nat.dvd_mul_right ..)
  let n := K * p / a
  have hprod : n * a = K * p := Nat.div_mul_cancel had
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦
    (Nat.mul_pos hK hp).ne' (by simpa [h] using hprod.symm)
  have hunit : (1 : ℚ) / n = a / ((K : ℚ) * p) := by
    have he : (n : ℚ) * a = K * p := by exact_mod_cast hprod
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    linarith only [he]
  refine ⟨n, hn, Nat.div_dvd_of_dvd had, ?_, ?_, ?_⟩
  · rintro ⟨v, hv⟩
    change K = n * v at hv
    have he : a = v * p := Nat.mul_left_cancel hn (by rw [hprod, hv]; ring)
    have hd : p ∣ a := ⟨v, by rw [he, mul_comm]⟩
    exact (not_le_of_gt hap) (Nat.le_of_dvd ha hd)
  · apply (den_dvd_iff_repr hK).mpr
    exact ⟨u, by rw [heq, hunit, add_sub_cancel_right]⟩
  · rw [hunit, Nat.cast_mul]
    apply div_le_div_of_nonneg_right _ (by positivity)
    change (a : ℚ) ≤ (p : ℚ) - 1
    apply (le_sub_iff_add_le).mpr
    exact_mod_cast (show a + 1 ≤ p by omega)

end MathlibExt.NumberTheory.DenseEgyptian
