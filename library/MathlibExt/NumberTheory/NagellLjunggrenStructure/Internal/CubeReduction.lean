/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import MathlibExt.NumberTheory.NagellLjunggrenSolutions

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- If the base is one modulo d then the geometric sum reduces to its length.
public theorem geom_modEq_length {x d : ℕ} (hx : 2 ≤ x) (hd : d ∣ x - 1) (a : ℕ) :
    (x ^ a - 1) / (x - 1) ≡ a [MOD d] := by
  have hx1 : x ≡ 1 [MOD d] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ x)).mpr hd).symm
  rw [← Nat.geomSum_eq hx]
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    rw [Finset.sum_range_succ]
    simpa only [one_pow] using ih.add (hx1.pow a)

-- At a split, the second factor reduces to its length modulo the first factor.
public theorem geom_pair_coprime {x a b : ℕ} (hx : 2 ≤ x) (ha : a ≠ 0)
    (hc : Nat.Coprime ((x ^ a - 1) / (x - 1)) b) :
    Nat.Coprime (((x ^ a) ^ b - 1) / (x ^ a - 1)) ((x ^ a - 1) / (x - 1)) := by
  have hxa := hx.trans (Nat.le_self_pow ha x)
  have hd := Nat.div_dvd_of_dvd (Nat.sub_one_dvd_pow_sub_one x a)
  exact (geom_modEq_length hxa hd b).gcd_eq.trans hc.symm.gcd_eq_one

-- Splitting at a yields two powers if the first factor is prime to the second length.
public theorem geom_split_pow {x y a b l : ℕ} (hx : 2 ≤ x)
    (h : (x ^ (a * b) - 1) / (x - 1) = y ^ l) (hc : Nat.Coprime ((x ^ a - 1) / (x - 1)) b) :
    ∃ u v : ℕ, (x ^ a - 1) / (x - 1) = u ^ l ∧ ((x ^ a) ^ b - 1) / (x ^ a - 1) = v ^ l := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, pow_zero, Nat.sub_self, Nat.zero_div] at h
    exact ⟨y, y, by simp [← h], by simp [← h]⟩
  let A := (x ^ a - 1) / (x - 1)
  let B := ((x ^ a) ^ b - 1) / (x ^ a - 1)
  have hd := Nat.sub_one_dvd_pow_sub_one x a
  have hba : B * A = y ^ l := by
    rw [pow_mul] at h
    exact (Nat.div_mul_div (Nat.sub_one_dvd_pow_sub_one (x ^ a) b) hd).trans h
  have cop : B.Coprime A := geom_pair_coprime hx ha hc
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.gcd_eq_one) hba
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr cop.symm.gcd_eq_one)
    ((mul_comm A B).trans hba)
  exact ⟨u, v, hu, hv⟩

-- The possible order of x modulo p divides both a and p − 1, hence must be one.
public theorem minFac_not_dvd_geom {x a p : ℕ} (hx : 2 ≤ x) (hp : p.Prime) (ha : 1 < a)
    (hm : p ≤ a.minFac) (h : ¬p ∣ x - 1) : ¬p ∣ (x ^ a - 1) / (x - 1) := by
  intro hd
  have hda := hd.trans (Nat.div_dvd_of_dvd (Nat.sub_one_dvd_pow_sub_one x a))
  have hx1 : 1 ≡ x ^ a [MOD p] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow a x (by omega))).mpr hda
  have hcop : x.Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr fun hpx ↦ hp.not_dvd_one ?_).symm
    exact (hx1.dvd_iff (dvd_refl p)).mpr (dvd_pow hpx (by omega))
  have hpa := (Nat.ModEq.pow_card_sub_one_eq_one hp hcop).symm.dvd'
  have hg := Nat.dvd_gcd hda hpa
  have hp2 := hp.two_le
  have hac : a.Coprime (p - 1) := Nat.coprime_of_lt_minFac (by omega) (by omega)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, hac.gcd_eq_one, pow_one] at hg
  exact h hg

private theorem cube_mod {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 6 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ 3) : n % 6 = 5 := by
  by_contra h6
  have he := nagell_ljunggren_solutions x y n 3 hx hy (by omega) (by decide) h
    (Or.inr (Or.inr (Or.inr ⟨rfl, h6⟩)))
  simp only [Prod.mk.injEq] at he
  omega

-- A geometric sum of length at least two cannot be a power of zero or one.
public theorem geom_root_ge {x y n l : ℕ} (hx : 2 ≤ x) (hn : 1 < n)
    (h : (x ^ n - 1) / (x - 1) = y ^ l) : 2 ≤ y := by
  have h2 : 2 ≤ y ^ l := by
    rw [← h, ← Nat.geomSum_eq hx]
    have h1 : 2 ≤ x ^ 1 := by simpa using hx
    exact h1.trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn))
  by_contra! hlt
  have hle := Nat.pow_le_pow_left (show y ≤ 1 by omega) l
  rw [one_pow] at hle
  omega

private theorem no_cube_split {x y n a b : ℕ} (hx : 2 ≤ x)
    (h : (x ^ n - 1) / (x - 1) = y ^ 3) (hm : 7 ≤ n.minFac) (h6 : n % 6 = 5)
    (hab : n = a * b) (ha : 1 < a) (hb : 1 < b) : ¬Nat.Coprime ((x ^ a - 1) / (x - 1)) b := by
  intro hc
  have ha' : 7 ≤ a := hm.trans (Nat.minFac_le_of_dvd ha (by rw [hab]; exact dvd_mul_right _ _))
  have hb' : 7 ≤ b := hm.trans (Nat.minFac_le_of_dvd hb (by rw [hab]; exact dvd_mul_left _ _))
  have hxa := hx.trans (Nat.le_self_pow (by omega : a ≠ 0) x)
  rw [hab] at h h6
  obtain ⟨u, v, hu, hv⟩ := geom_split_pow hx h hc
  have hua := cube_mod hx (geom_root_ge hx ha hu) (by omega) hu
  have hvb := cube_mod hxa (geom_root_ge hxa hb hv) (by omega) hv
  rw [Nat.mul_mod, hua, hvb] at h6
  exact absurd h6 (by decide)

private theorem odd_exponent {p n e : ℕ} (he : n = p ^ e) (h6 : n % 6 = 5) : Odd e := by
  by_contra h
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp h
  rw [he, hk, ← two_mul, Nat.pow_mul', Nat.pow_mod] at h6
  have hlt := Nat.mod_lt (p ^ k) (by decide : 0 < 6)
  generalize (p ^ k) % 6 = r at h6 hlt
  interval_cases r <;> contradiction

-- A composite length must be an odd power of its least prime, which divides x − 1.
private theorem cube_prime_power_aux {x y n M : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ 3) (hM : 7 ≤ M) (hm : M ≤ n.minFac) :
    n.Prime ∨ ∃ p e : ℕ, p.Prime ∧ M ≤ p ∧ p ∣ x - 1 ∧ n = p ^ e ∧ Odd e := by
  by_cases hnp : n.Prime
  · exact Or.inl hnp
  have hn' := hm.trans (Nat.minFac_le (by omega))
  have h6 := cube_mod hx hy (by omega) h
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ n := Nat.minFac_dvd n
  have hpx : p ∣ x - 1 := by
    obtain ⟨a, ha⟩ := hd
    rw [mul_comm] at ha
    have ha' : 1 < a := by
      have hne : a ≠ 1 := by rintro rfl; simp only [one_mul] at ha; exact hnp (ha ▸ hp)
      have hpos : a ≠ 0 := by rintro rfl; simp at ha; omega
      omega
    have hma : p ≤ a.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime ha'.ne').two_le
      ((Nat.minFac_dvd a).trans (by rw [ha]; exact dvd_mul_right _ _))
    by_contra hnd
    exact no_cube_split hx h (hM.trans hm) h6 ha ha' hp.one_lt
      (hp.coprime_iff_not_dvd.mpr (minFac_not_dvd_geom hx hp ha' hma hnd)).symm
  obtain ⟨e, k, hk, hnk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  rw [mul_comm] at hnk
  have hk1 : k = 1 := by
    have hk0 : k ≠ 0 := by rintro rfl; simp at hnk; omega
    have he : e ≠ 0 := by
      rintro rfl
      rw [pow_zero, mul_one] at hnk
      exact hk (hnk ▸ hd)
    by_contra hne
    have hnd := mt ((geom_modEq_length hx hpx k).dvd_iff (dvd_refl p)).mp hk
    exact no_cube_split hx h (hM.trans hm) h6 hnk (by omega)
      (hp.one_lt.trans_le (Nat.le_self_pow he p)) (hp.coprime_pow_of_not_dvd hnd)
  rw [hk1, one_mul] at hnk
  exact Or.inr ⟨p, e, hp, hm, hpx, hnk, odd_exponent hnk h6⟩

public theorem cube_prime_power {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ 3) (hm : 29 ≤ n.minFac) :
    n.Prime ∨ ∃ p e : ℕ, p.Prime ∧ 29 ≤ p ∧ p ∣ x - 1 ∧ n = p ^ e ∧ Odd e :=
  cube_prime_power_aux hx hy hn h (by decide) hm

public theorem cube_minFac_mod {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ 3) (hm : 7 ≤ n.minFac) : n.minFac % 6 = 5 := by
  have h6 := cube_mod hx hy ((by decide : 6 ≤ 7).trans (hm.trans (Nat.minFac_le (by omega)))) h
  rcases cube_prime_power_aux hx hy hn h (by decide) hm with hp | ⟨p, e, hp, -, -, he, heo⟩
  · rwa [hp.minFac_eq]
  rw [he, Nat.pow_minFac heo.pos.ne', hp.minFac_eq]
  have hp2 : ¬2 ∣ p := by
    intro hd
    have hd' := dvd_pow hd heo.pos.ne'
    rw [he] at h6
    omega
  have hp3 : ¬3 ∣ p := by
    intro hd
    have hd' := dvd_pow hd heo.pos.ne'
    rw [he] at h6
    omega
  suffices p % 6 ≠ 1 by omega
  intro h1
  have hm1 : p ≡ 1 [MOD 6] := h1
  have := hm1.pow e
  rw [one_pow] at this
  rw [he] at h6
  exact absurd ((show p ^ e % 6 = 1 from this).symm.trans h6) (by decide)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
