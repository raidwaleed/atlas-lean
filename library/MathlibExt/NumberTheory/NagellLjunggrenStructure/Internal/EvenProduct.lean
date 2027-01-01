/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Real.Basic
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenCassels
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenConsecutive
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenLower
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.EvenRunge
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private theorem interchange {a b : ℝ} {r l : ℕ} (ha : 0 ≤ a) (hab : a ≤ b) (hr : r ≤ l) :
    a ^ l * b ^ r ≤ a ^ r * b ^ l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add, pow_add, mul_assoc, mul_comm (a ^ d)]
  have hb := ha.trans hab
  gcongr

-- The product of the two integer powers differs from the model by shifting
-- each of k+1 factors w by just one. The other l-k-1 factors need no shift.
private theorem sandwich {t M w y : ℝ} {k l : ℕ} (ht : 0 ≤ t) (hM : 0 < M) (hw : 1 ≤ w)
    (hy : 0 < y) (hk : k + 1 ≤ l)
    (he : t ^ l * y = (w - 1) * (w + 1) ^ k) (hm : M ^ l * y = w ^ (k + 1)) :
    |t - M| * w ≤ M := by
  have hw0 : 0 ≤ w := by linarith
  have hw1 : 0 ≤ w - 1 := by linarith
  have hl : l ≠ 0 := by omega
  have ht' : (t * w) ^ l * y = (w - 1) * (w + 1) ^ k * w ^ l := by
    rw [mul_pow, mul_right_comm, he]
  have hm' (a : ℝ) : (M * a) ^ l * y = w ^ (k + 1) * a ^ l := by
    rw [mul_pow, mul_right_comm, hm]
  have hlo : M * (w - 1) ≤ t * w := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hl).mp
    apply le_of_mul_le_mul_right _ hy
    rw [ht', hm', mul_comm (w ^ (k + 1))]
    refine (interchange hw1 (by linarith : w - 1 ≤ w) hk).trans ?_
    rw [pow_succ' (w - 1)]
    gcongr; linarith
  have hhi : t * w ≤ M * (w + 1) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hl).mp
    apply le_of_mul_le_mul_right _ hy
    rw [ht', hm', mul_comm _ (w ^ l)]
    refine le_trans ?_ (interchange hw0 (by linarith : w ≤ w + 1) hk)
    rw [pow_succ' (w + 1)]
    gcongr; linarith
  rw [← abs_of_nonneg hw0, ← abs_mul, abs_le]
  constructor <;> linarith

private theorem model_size {M x y : ℝ} {n p l : ℕ} (hM : 0 < M) (hy : 0 < y) (hx : 1 ≤ x)
    (hyx : y ≤ x) (hl : 0 < l) (hn : n < p) (hm : M ^ l * y = x ^ (l * n + 1)) :
    M * y ≤ x ^ p := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hl.ne').mp
  calc
    _ = M ^ l * y * y ^ (l - 1) := by
      rw [mul_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hl]
    _ = x ^ (l * n + 1) * y ^ (l - 1) := by rw [hm]
    _ ≤ x ^ (l * n + 1) * x ^ (l - 1) := by gcongr
    _ = x ^ (l * (n + 1)) := by
      rw [← pow_add, Nat.mul_succ, show l * n + 1 + (l - 1) = l * n + l by omega]
    _ ≤ x ^ (l * p) := pow_le_pow_right₀ hx (Nat.mul_le_mul_left _ hn)
    _ = _ := pow_mul' x l p

-- If p(k + 1) = l·n + 1, then the power product u v^k has exactly one
-- geometric-sum denominator and is within 1/(X-1) of the model. When k = 0
-- we can use this with just the geometric sum assumed to be a power.
public theorem product_close {X u v p l k n : ℕ} {M : ℝ} (hx : 2 ≤ X) (hM : 0 < M)
    (hk : k + 1 ≤ l) (hn : n < p) (hj : p * (k + 1) = l * n + 1)
    (hu : (X ^ p - 1) / (X - 1) = u ^ l) (hv : (X ^ p + 1) ^ k = (v ^ l) ^ k)
    (hm : M ^ l * (X - 1 : ℕ) = (((X - 1 : ℕ) : ℝ) + 1) ^ (p * (k + 1))) :
    |((u * v ^ k : ℕ) : ℝ) - M| * (X - 1 : ℕ) ≤ 1 := by
  have hx1 : 1 ≤ X := by omega
  have hx' : 1 ≤ (X : ℝ) := by exact_mod_cast hx1
  have hy : 0 < ((X - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X - 1)
  have hyx : ((X - 1 : ℕ) : ℝ) + 1 = X := by exact_mod_cast Nat.sub_add_cancel hx1
  rw [hyx] at hm
  have hu' : u ^ l * (X - 1) = X ^ p - 1 := by
    rw [← hu, ← Nat.geomSum_eq hx, geom_sum_mul_of_one_le hx1]
  have ht : ((u * v ^ k : ℕ) : ℝ) ^ l * (X - 1 : ℕ) =
      ((X : ℝ) ^ p - 1) * ((X : ℝ) ^ p + 1) ^ k := by
    have ht' : (u * v ^ k) ^ l * (X - 1) = (X ^ p - 1) * (X ^ p + 1) ^ k := by
      rw [mul_pow, mul_right_comm, hu', pow_right_comm v, hv]
    rw [← Nat.cast_pow, ← Nat.cast_mul, ht', Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow p X hx1)]
    push_cast
    rfl
  have hbound := sandwich (by positivity) hM (one_le_pow₀ hx') hy hk ht
    (hm.trans (pow_mul _ _ _))
  have hsize := model_size hM hy hx' (by linarith) (by omega : 0 < l) hn (hj ▸ hm)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (X : ℝ) ^ p)
  rw [one_mul, mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hbound hy.le).trans hsize

-- Take the inverse of p modulo l and use its least positive representative.
private theorem product_indices {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hne : p ≠ l) :
    ∃ k n : ℕ, k + 1 < l ∧ 0 < n ∧ n < p ∧ p * (k + 1) = l * n + 1 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  let d := ((p : ZMod l)⁻¹).val
  have hd : d < l := ZMod.val_lt _
  have hg : p * d ≡ 1 [MOD l] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
    exact ZMod.mul_val_inv ((Nat.coprime_primes hp hl).mpr hne)
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, mul_zero] at hg
    exact hl.not_dvd_one ((hg.dvd_iff dvd_rfl).mp (dvd_zero _))
  have hgt : 1 < p * d := hp.one_lt.trans_le (Nat.le_mul_of_pos_right p (by omega))
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hgt.le).mp hg.symm
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hn; omega)
  have hlt := Nat.mul_lt_mul_of_pos_left hd hp.pos
  rw [mul_comm p l] at hlt
  have hnp : n < p := Nat.lt_of_mul_lt_mul_left (by omega : l * n < l * p)
  exact ⟨d - 1, n, by omega, hn0, hnp, by rw [Nat.sub_add_cancel (by omega)]; omega⟩

public theorem even_prime_exclusion {X u v p l : ℕ} (hx : 2 ≤ X) (hv : 2 ≤ v)
    (hp : p.Prime) (hp7 : 7 ≤ p) (hl : l.Prime) (hl5 : 5 ≤ l)
    (hu : (X ^ p - 1) / (X - 1) = u ^ l) (he : X ^ p + 1 = v ^ l) : False := by
  have hne : p ≠ l := by
    rintro rfl
    have hd := consecutive_small_dvd hv hp le_rfl he
    have ho := hp.odd_of_ne_two (by omega)
    have hd' := consecutive_prime_dvd hx hv hp ho hp ho he
    have hsum : p ∣ X ^ p + 1 := he.symm ▸ dvd_pow hd' hp.ne_zero
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hd hp.ne_zero)).mpr hsum)
  obtain ⟨k, n, hk, hn, hnp, hj⟩ := product_indices hp hl hne
  have hY := even_lower hx hv hp hp7 hl hl5 hne hu he hnp
  obtain ⟨M, hM, hm, hdist⟩ := even_runge_gap hl hn hj hY
  exact (hdist _).not_ge (product_close hx hM hk.le hnp hj hu (congrArg (· ^ k) he) hm)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
