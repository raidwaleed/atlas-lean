/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.DiagonalReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.CubeReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PowerGap
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PrimeSplit
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private def LargeThue (l : ℕ) : Prop :=
  ∃ b U V : ℕ, l ^ 2 ≤ b ∧ b ≤ U ∧ b * U ^ l = (b - 1) * V ^ l + 1

private lemma thue_of_geom {b t U V l : ℕ} (hl : l.Prime) (hb : l ^ 2 ≤ b) (ht : l < t)
    (hU : b ^ (t - 1) = U ^ l) (hV : (b ^ t - 1) / (b - 1) = V ^ l) : LargeThue l := by
  have hb1 : 1 < b := (Nat.one_lt_pow (by decide) hl.one_lt).trans_le hb
  refine ⟨b, U, V, hb, ?_, ?_⟩
  · apply (Nat.pow_le_pow_iff_left hl.ne_zero).mp
    rw [← hU]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  · rw [← hV, Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one b t), ← hU, ← pow_succ',
      Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (Nat.one_le_pow t b (by omega))]

private lemma large_base {x l k : ℕ} (hx : 2 ≤ x) (hl : 29 ≤ l) (hk : l ≤ k) :
    l ^ 2 ≤ x ^ k := by
  suffices h : l ^ 2 ≤ 2 ^ l from
    h.trans ((Nat.pow_le_pow_left hx l).trans (Nat.pow_le_pow_right (by omega) hk))
  clear hk
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ 2]
    nlinarith

public lemma geom_prime {x l r : ℕ} (hx : 2 ≤ x) (hl : l.Prime) (hr : r.Prime)
    (hd : r ∣ (x ^ l - 1) / (x - 1)) : r = l ∨ l ∣ r - 1 ∧ ¬r ∣ x - 1 := by
  by_cases hrx : r ∣ x - 1
  · rw [← Nat.geomSum_eq hx, geom_dvd_iff_length hx hrx] at hd
    exact .inl ((Nat.prime_dvd_prime_iff_eq hr hl).mp hd)
  refine .inr ⟨?_, hrx⟩
  have hrd := hd.trans (Nat.div_dvd_of_dvd (Nat.sub_one_dvd_pow_sub_one x l))
  have hcop : x.Coprime r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro he
    have hg := Nat.dvd_sub (dvd_pow he hl.ne_zero) hrd
    rw [Nat.sub_sub_self (Nat.one_le_pow l x (by omega))] at hg
    exact hr.not_dvd_one hg
  have hg := Nat.dvd_gcd hrd (Nat.ModEq.pow_card_sub_one_eq_one hr hcop).symm.dvd'
  by_contra hnd
  rw [Nat.pow_sub_one_gcd_pow_sub_one, (hl.coprime_iff_not_dvd.mpr hnd).gcd_eq_one,
    pow_one] at hg
  exact hrx hg

private lemma geom_le_succ_pow (x n : ℕ) : ∑ i ∈ Finset.range (n + 1), x ^ i ≤ (x + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ (x + 1), mul_add, mul_one, add_comm _ ((x + 1) ^ n),
      pow_succ x]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))

-- After removing one factor r from u there remains a nontrivial integer,
-- since otherwise the geometric sum would be an (l - 1)-st power.
private lemma ramified_thue_base {x l r u : ℕ} (hx : 2 ≤ x) (hl : l.Prime) (hl29 : 29 ≤ l)
    (hr : r.Prime) (hlr : l < r) (hu : r * ((x ^ l - 1) / (x - 1)) = u ^ l) :
    l ^ 2 ≤ x := by
  have hdiv : r ∣ u := hr.dvd_of_dvd_pow (n := l) (by rw [← hu]; exact dvd_mul_right _ _)
  obtain ⟨w, rfl⟩ := hdiv
  have hw : 1 < w := by
    by_contra! ht
    apply power_gap_of_dvd (r := l) (l := l - 1) (W := r * w) hx hl.two_le (by omega)
      (dvd_refl _) (by omega)
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    rw [hu]
    rcases (show w = 0 ∨ w = 1 by omega) with h0 | h1
    · rw [h0, mul_zero, zero_pow hl.ne_zero, zero_pow (by omega), mul_zero]
    · rw [h1, mul_one, ← pow_succ', Nat.sub_add_cancel hl.pos]
  have hlow : l ≤ w := by
    have hq := Nat.minFac_prime hw.ne'
    have hdu : w.minFac ∣ (r * w) ^ l := dvd_pow
      ((Nat.minFac_dvd w).trans (dvd_mul_left _ _)) hl.ne_zero
    rw [← hu] at hdu
    refine le_trans ?_ (Nat.minFac_le (by omega : 0 < w))
    rcases hq.dvd_mul.mp hdu with hd | hd
    · exact hlr.le.trans_eq ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd).symm
    rcases geom_prime hx hl hq hd with he | ⟨hd', _⟩
    · exact he.ge
    · exact (Nat.le_of_dvd (by have := hq.two_le; omega) hd').trans (Nat.sub_le _ _)
  have hhigh : r * w ≤ x + 1 := by
    apply (Nat.pow_le_pow_iff_left (by omega : l - 1 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_left _ hr.pos
    calc
      r * (r * w) ^ (l - 1) ≤ (r * w) * (r * w) ^ (l - 1) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ = r * ((x ^ l - 1) / (x - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hl.pos, hu]
      _ ≤ r * (x + 1) ^ (l - 1) := by
        have hsum := geom_le_succ_pow x (l - 1)
        rw [Nat.sub_add_cancel hl.pos, Nat.geomSum_eq hx] at hsum
        exact Nat.mul_le_mul_left _ hsum
  have hlt : l ^ 2 < r * w := by
    rw [sq]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlr hl.pos) (Nat.mul_le_mul_left _ hlow)
  omega

private lemma thue_of_shared_prime {x y l k v r : ℕ} (hx : 2 ≤ x) (hl : l.Prime)
    (hl29 : 29 ≤ l) (hk : 1 < k) (hm : l < k.minFac)
    (h : (x ^ (l * k) - 1) / (x - 1) = y ^ l) (hv : (x ^ k - 1) / (x - 1) = v ^ l)
    (hr : r.Prime) (hrx : r ∣ (x ^ l - 1) / (x - 1)) (hrk : r ∣ k) : LargeThue l := by
  have hlr := hm.trans_le (Nat.minFac_le_of_dvd hr.two_le hrk)
  obtain ⟨hd, hne⟩ := (geom_prime hx hl hr hrx).resolve_left hlr.ne'
  have hrp := hrx.trans (Nat.div_dvd_of_dvd (Nat.sub_one_dvd_pow_sub_one x l))
  obtain ⟨a, ha⟩ := hrk
  rw [mul_comm] at ha
  have hak : a ∣ k := ⟨r, ha⟩
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at ha; omega
  have hla : l.Coprime a := hl.coprime_iff_not_dvd.mpr fun hd' =>
    hm.not_ge (Nat.minFac_le_of_dvd hl.two_le (hd'.trans hak))
  have hcop : Nat.Coprime ((x ^ a - 1) / (x - 1)) r := by
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro hda
    have hg := Nat.dvd_gcd hrp (hda.trans (Nat.div_dvd_of_dvd (Nat.sub_one_dvd_pow_sub_one x a)))
    rw [Nat.pow_sub_one_gcd_pow_sub_one, hla.gcd_eq_one, pow_one] at hg
    exact hne hg
  rw [ha] at hv
  obtain ⟨_, V, _, hV⟩ := geom_split_pow hx hv hcop
  have hb : l ^ 2 ≤ x ^ a := by
    by_cases ha1 : a = 1
    · rw [ha1, one_mul] at ha
      rw [ha] at h
      obtain ⟨c, u, _, _, hc, hu, _⟩ := prime_split_pair hx hl.pos hr (by omega) h
      rw [hc hrp] at hu
      rw [ha1, pow_one]
      exact ramified_thue_base hx hl hl29 hr hlr hu
    exact large_base hx hl29 (hm.le.trans (Nat.minFac_le_of_dvd (by omega) hak))
  obtain ⟨m, hm'⟩ := hd
  refine thue_of_geom (U := (x ^ a) ^ m) hl hb hlr ?_ hV
  rw [hm', Nat.pow_mul']

public theorem diagonal_thue {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (h : (x ^ n - 1) / (x - 1) = y ^ l) (hm : 29 ≤ n.minFac)
    (hΩ : ArithmeticFunction.cardFactors n ≤ 4) (hd : l ∣ n) :
    n = l ∨ ∃ b U V : ℕ, l ^ 2 ≤ b ∧ b ≤ U ∧ b * U ^ l = (b - 1) * V ^ l + 1 := by
  rcases diagonal_reduction hx hy hn hl h hm hΩ hd with he | ⟨k, _, hnk, hk, hmk, _, _⟩
  · exact Or.inl he
  right
  change LargeThue l
  have hl29 := hm.trans (Nat.minFac_le_of_dvd hl.two_le hd)
  have hlk := hmk.trans_le (Nat.minFac_le (by omega))
  rw [hnk, mul_comm k] at h
  by_cases hc : Nat.Coprime ((x ^ l - 1) / (x - 1)) k
  · obtain ⟨_, V, _, hV⟩ := geom_split_pow hx h hc
    exact thue_of_geom (U := x ^ (k - 1)) hl (large_base hx hl29 le_rfl) hlk
      (pow_right_comm _ _ _) hV
  obtain ⟨r, hr, hrx, hrk⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hcop : Nat.Coprime ((x ^ k - 1) / (x - 1)) l := by
    apply Nat.Coprime.symm
    apply hl.coprime_iff_not_dvd.mpr
    by_cases hxl : l ∣ x - 1
    · rw [← Nat.geomSum_eq hx, geom_dvd_iff_length hx hxl]
      exact fun hdk => hmk.not_ge (Nat.minFac_le_of_dvd hl.two_le hdk)
    exact minFac_not_dvd_geom hx hl hk hmk.le hxl
  have h' := h
  rw [mul_comm l] at h'
  obtain ⟨v, _, hv, _⟩ := geom_split_pow hx h' hcop
  exact thue_of_shared_prime hx hl hl29 hk hmk h hv hr hrx hrk

end MetaMathlibExt.NagellLjunggrenStructure.Internal
