/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.DiagonalThue
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.GeneralSplitIdeal
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FermatCheck

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal.Small

private lemma small_parameters {r : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23]) :
    r.Prime ∧ 7 ≤ r ∧ r ≤ 23 ∧ ∀ q : Fin 16, q.val.Prime → ¬r ∣ q.val - 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma geom_bounds {X r : ℕ} (hx : 2 ≤ X) (hr : 0 < r) :
    X ^ (r - 1) ≤ (X ^ r - 1) / (X - 1) ∧ (X ^ r - 1) / (X - 1) ≤ 2 * X ^ (r - 1) := by
  have hd : 0 < X - 1 := by omega
  have he : X ^ r = X ^ (r - 1) * (X - 1) + X ^ (r - 1) := by
    rw [← Nat.mul_succ, show (X - 1).succ = X by omega, ← pow_succ, Nat.sub_add_cancel hr]
  have hpos := Nat.one_le_pow (r - 1) X (by omega)
  have htail := Nat.le_mul_of_pos_right (X ^ (r - 1)) hd
  constructor
  · rw [Nat.le_div_iff_mul_le hd, he]
    omega
  · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, mul_assoc, he]
    omega

public theorem size_bounds {r X W c l : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23]) (hx : 2 ≤ X)
    (hc : c = 1 ∨ c = r) (hl : l.Prime) (_hl5 : 5 ≤ l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) :
    16 ≤ W ∧ X ^ (r - 1) ≤ c * W ^ l ∧ c * W ^ l ≤ 2 * X ^ (r - 1) := by
  obtain ⟨hp, hr7, hr23, htest⟩ := small_parameters hr
  have hb := geom_bounds hx hp.pos
  rw [he] at hb
  refine ⟨?_, hb⟩
  have hW : 1 < W := by
    have h64 : 2 ^ 6 ≤ X ^ (r - 1) := (Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    by_contra! hle
    have ht := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hle l)
    rw [one_pow, mul_one] at ht
    have := h64.trans (hb.1.trans ht)
    omega
  have hq := Nat.minFac_prime hW.ne'
  have hd := Nat.minFac_dvd W
  have hg : W.minFac ∣ (X ^ r - 1) / (X - 1) := by
    rw [he]
    exact dvd_mul_of_dvd_right (dvd_pow hd hl.ne_zero) _
  rw [← Nat.geomSum_eq hx] at he
  have hcop := GeneralSplit.exponent_coprime hp (by omega) hl he
  have hne : W.minFac ≠ r := fun e => (hp.coprime_iff_not_dvd.mp hcop.symm) (e ▸ hd)
  have hdiv := ((geom_prime hx hp hq hg).resolve_left hne).1
  by_contra! hlt
  have hsmall := (Nat.minFac_le (by omega : 0 < W)).trans_lt hlt
  exact htest ⟨W.minFac, hsmall⟩ hq hdiv

-- The auxiliary primes are shared by all six lengths. For each exponent
-- keep enough primes to exclude the two candidate quotients at every base.
private def moduli : ℕ → List ℕ
  | 5 => [11, 31, 41, 61, 71, 101, 131]
  | 7 => [29, 43, 71, 113, 127, 197, 211]
  | 11 => [23, 67, 89, 199, 331]
  | 13 => [53, 79, 131, 157, 313]
  | 17 => [103, 137, 239]
  | 19 => [191, 229, 419, 457]
  | 23 => [47, 139, 277, 461, 599]
  | 29 => [59, 233, 349]
  | 31 => [311, 373, 683]
  | 37 => [149, 223]
  | 41 => [83, 739, 821]
  | 43 => [173, 431]
  | _ => []

private def checked (r : ℕ) : Bool :=
  (List.range (2 * (r - 1) + 1)).all fun l =>
    !(decide (5 ≤ l ∧ l.Prime)) ||
    (((moduli l).all fun t => decide (2 ≤ t ∧ t.minFac = t ∧ l ∣ t - 1)) &&
      (List.range 254).all fun i =>
        FermatCheck.check r l 1 (i + 2) (moduli l) && FermatCheck.check r l r (i + 2) (moduli l))

private lemma checked_lengths {r : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23]) : checked r = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

public theorem small_base {r X W c l : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23])
    (hx : 2 ≤ X) (hx' : X < 256) (hc : c = 1 ∨ c = r) (hl : l.Prime) (hl5 : 5 ≤ l)
    (he : (X ^ r - 1) / (X - 1) = c * W ^ l) : False := by
  obtain ⟨hw, _, hup⟩ := size_bounds hr hx hc hl hl5 he
  obtain ⟨hp, hr7, hr23, _⟩ := small_parameters hr
  have hpow : 2 ^ (4 * l) ≤ 2 ^ (1 + 8 * (r - 1)) := by
    rw [pow_mul, pow_add, pow_one, pow_mul 2 8, show (2 : ℕ) ^ 4 = 16 by decide,
      show (2 : ℕ) ^ 8 = 256 by decide]
    exact (Nat.pow_le_pow_left hw _).trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < c)).trans
      (hup.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx'.le _))))
  have hle : l ≤ 2 * (r - 1) := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  have hch := List.all_eq_true.mp (checked_lengths hr) l (List.mem_range.mpr (by omega))
  simp only [hl5, hl, and_self, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, List.mem_range] at hch
  have haux (t) (ht : t ∈ moduli l) : t.Prime ∧ l ∣ t - 1 := by
    obtain ⟨ht2, hmin, hdiv⟩ := hch.1 t ht
    exact ⟨Nat.prime_def_minFac.mpr ⟨ht2, hmin⟩, hdiv⟩
  have htest := hch.2 (X - 2) (by omega)
  rw [Nat.sub_add_cancel hx] at htest
  apply FermatCheck.not_checked (by omega : 0 < c) (moduli l) haux he
  rcases hc with rfl | rfl
  · exact htest.1
  · exact htest.2

end MetaMathlibExt.NagellLjunggrenStructure.Internal.Small
