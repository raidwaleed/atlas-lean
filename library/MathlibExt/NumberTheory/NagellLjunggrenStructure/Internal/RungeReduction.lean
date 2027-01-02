/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RungeSize
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.CubeReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.DiagonalReduction
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.PowerGap
import Mathlib.Algebra.Field.ZMod

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private lemma runge_weight {l d e : ℕ} (hl : l.Prime) (hd : ¬l ∣ d) (he : ¬l ∣ e) :
    ∃ a m : ℕ, 0 < a ∧ a < l ∧ d * a + e = m * l := by
  have : Fact l.Prime := ⟨hl⟩
  have hd' : (d : ZMod l) ≠ 0 := (ZMod.natCast_eq_zero_iff d l).not.mpr hd
  have he' : (e : ZMod l) ≠ 0 := (ZMod.natCast_eq_zero_iff e l).not.mpr he
  let α := -(e : ZMod l) / d
  have hα : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr he') hd'
  have hdvd : l ∣ d * α.val + e := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold α
    rw [mul_div_cancel₀ _ hd', neg_add_cancel]
  obtain ⟨m, hm⟩ := hdvd
  exact ⟨α.val, m, ZMod.val_pos.mpr hα, α.val_lt, hm.trans (mul_comm _ _)⟩

-- A single geometric sum is the case where the second length is one.
private lemma runge_data {X u v s r l : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s) (hs : s.Prime)
    (hl : l.Prime) (hu : (X ^ s - 1) / (X - 1) = u ^ l)
    (hv : ((X ^ s) ^ r - 1) / (X ^ s - 1) = v ^ l)
    (hsize : ∀ m : ℕ, m * l ≤ s * l + s * r → (2 * (m + 3) ^ 4 * l ^ (2 * m + 2)) ^ 2 < X) :
    ∃ Z i j a m Y : ℕ, 2 ≤ Z ∧ 2 * l ≤ Z ∧ 2 ≤ i ∧ 1 ≤ j ∧ 0 < a ∧ a < l ∧
      (i - 1) * a + i * (j - 1) = m * l ∧ (2 * (m + 3) ^ 4 * l ^ (2 * m + 2)) ^ 2 < Z ∧
      ((Z ^ i - 1) / (Z - 1)) ^ a * (((Z ^ i) ^ j - 1) / (Z ^ i - 1)) = Y ^ l := by
  have hl2 := hl.two_le
  have hlX : 2 * l ≤ X := by
    calc
      2 * l ≤ 2 * (0 + 3) ^ 4 * l ^ (2 * 0 + 2) :=
        Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _)
      _ ≤ _ := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hsize 0 (by simp)).le
  have hX : 2 ≤ X := by omega
  by_contra hnone
  have single {Z t w : ℕ} (hZ : X ≤ Z) (ht : 2 ≤ t) (hts : t ≤ s)
      (hw : (Z ^ t - 1) / (Z - 1) = w ^ l) : ¬l ∣ t - 1 := by
    rintro ⟨m, hm⟩
    rw [mul_comm] at hm
    have hml : m * l ≤ s * l + s * r := by
      have := Nat.le_mul_of_pos_right s hl.pos
      omega
    apply hnone
    refine ⟨Z, t, 1, 1, m, w, hX.trans hZ, hlX.trans hZ, ht, le_rfl, by decide,
      hl.one_lt, ?_, (hsize m hml).trans_le hZ, ?_⟩
    · simpa using hm
    · have hzt := Nat.one_lt_pow (show t ≠ 0 by omega) (show 1 < Z by omega)
      rw [pow_one, pow_one, Nat.div_self (by omega), mul_one, hw]
  have hds := single le_rfl hs.two_le le_rfl hu
  have hdr := single (Nat.le_self_pow hs.ne_zero X) hr hrs hv
  have hde : ¬l ∣ s * (r - 1) := by
    intro hdiv
    have hls := (Nat.prime_dvd_prime_iff_eq hl hs).mp ((hl.dvd_mul.mp hdiv).resolve_right hdr)
    subst l
    exact power_gap hX hr hrs hv
  obtain ⟨a, m, ha, hal, hm⟩ := runge_weight hl hds hde
  have hml : m * l ≤ s * l + s * r := by
    rw [← hm]
    exact Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le _ _) hal.le)
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  apply hnone
  refine ⟨X, s, r, a, m, u ^ a * v, hX, hlX, hs.two_le, by omega, ha, hal, hm,
    hsize m hml, ?_⟩
  rw [hu, hv, mul_pow, pow_right_comm u]

public theorem runge_reduction {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (hl3 : 3 ≤ l) (h : (x ^ n - 1) / (x - 1) = y ^ l)
    (hm : 29 ≤ n.minFac) (hΩ : 5 ≤ ArithmeticFunction.cardFactors n)
    (hub : l ≤ (2 * n.minFac) ^ n.minFac) :
    (∃ p : ℕ, p.Prime ∧ 29 ≤ p ∧ p ^ l ∣ n ∧ p ∣ x - 1) ∨
    ∃ X s r a m Y : ℕ, 2 ≤ X ∧ 2 * l ≤ X ∧ 2 ≤ s ∧ 1 ≤ r ∧ 0 < a ∧ a < l ∧
      (s - 1) * a + s * (r - 1) = m * l ∧ (2 * (m + 3) ^ 4 * l ^ (2 * m + 2)) ^ 2 < X ∧
      ((X ^ s - 1) / (X - 1)) ^ a * (((X ^ s) ^ r - 1) / (X ^ s - 1)) = Y ^ l := by
  refine or_iff_not_imp_left.mpr ?_
  intro hnone
  have unram {p : ℕ} (hp : p.Prime) (hp29 : 29 ≤ p) (hd : p ∣ n) : ¬p ∣ x - 1 := by
    intro hpx
    have hv := ramified_dvd_factorization hx (by omega) (by omega) hp
      (hp.odd_of_ne_two (by omega)) hpx h
    have hle := Nat.le_of_dvd (hp.factorization_pos_of_dvd (by omega) hd) hv
    exact hnone ⟨p, hp, hp29, (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle, hpx⟩
  obtain ⟨r, s, k, hrn, hsn, he, hr, hs, hr29, hrs, hsk, hk⟩ := runge_decomposition hm hΩ
  have hn' : n = k * s * r := he.trans (by ac_rfl)
  have hd : k * s ∣ n := ⟨r, hn'⟩
  have hxr := unram hr hr29 (hrn.symm ▸ Nat.minFac_dvd n)
  have hxs := unram hs (hr29.trans hrs) ((Nat.dvd_mul_left s k).trans hd)
  have hk1 : 1 < k := hs.one_lt.trans_le ((Nat.le_self_pow (by decide : 3 ≠ 0) s).trans hk)
  have hks : 1 < k * s := hk1.trans_le (Nat.le_mul_of_pos_right _ hs.pos)
  rw [hn', Nat.mul_div_cancel _ hr.pos] at hsn
  have hcop := hr.coprime_iff_not_dvd.mpr (minFac_not_dvd_geom hx hr hks (hrs.trans_eq hsn) hxr)
  rw [hn'] at h
  obtain ⟨w, v, hw, hv⟩ := geom_split_pow hx h hcop.symm
  obtain ⟨u, _, hu⟩ := pure_last_factor hx hs hk1 hsk hxs hw
  rw [pow_mul x k s] at hv
  rw [← hrn] at hub
  exact runge_data hr.two_le hrs hs hl hu hv (fun _ => runge_size_sq hr29 hrs hk hx hl3 hub)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
