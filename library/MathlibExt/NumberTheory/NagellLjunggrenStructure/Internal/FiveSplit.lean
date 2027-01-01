/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDefs
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField ComplexConjugate
open NumberField IsCyclotomicExtension

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

private instance splitCyclo : IsCyclotomicExtension {5} ℚ K :=
  CyclotomicField.isCyclotomicExtension 5 ℚ

private instance splitPID : IsPrincipalIdealRing R := Rat.five_pid K

private def sgn (c : ℕ) : R := if c = 1 then 1 else -1

private def others (F : Frame) (a : R) : R :=
  F.σ a * (F.σ (F.σ a) * F.σ (F.σ (F.σ a)))

private lemma norm_one_of_conj {x y : ℂ} (hy : y ≠ 0) (h : conj y = y * x) : ‖x‖ = 1 := by
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hy)
  rw [← norm_mul, ← h, Complex.norm_conj, mul_one]

private lemma norm_pow_sub_one {x : ℂ} (hx : ‖x‖ = 1) : ‖x ^ 5 - 1‖ ^ 2 ≤ 4 := by
  have h := norm_sub_le (x ^ 5) 1
  rw [norm_pow, hx, one_pow, norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)

-- A unit quotient of absolute value one at both places is a fifth root if it is
-- congruent to one modulo z - 1: the norm of t⁵ - 1 is at most 16, but divisible by 25.
private lemma fifth_root (F : Frame) {t : R} (ht : F.z - 1 ∣ t - 1)
    (h₁ : ‖F.f t‖ = 1) (h₂ : ‖F.f (F.σ t)‖ = 1) : t ^ 5 = 1 := by
  have hd : (F.z - 1) ^ 2 ∣ t ^ 5 - 1 := by
    rw [pow_two, show t ^ 5 - 1 =
      (t - 1) * ((t - 1) * (t ^ 3 + 2 * t ^ 2 + 3 * t + 4) + 5) by ring]
    have h5 : F.z - 1 ∣ (5 : R) := by simpa using F.root.sub_one_dvd_natCast (by decide)
    exact mul_dvd_mul ht (dvd_add (ht.mul_right _) h5)
  have hdiv := Int.natAbs_dvd_natAbs.mpr (map_dvd (Algebra.norm ℤ) hd)
  rw [map_pow, Int.natAbs_pow, F.ram] at hdiv
  by_contra h
  have hne := (Algebra.norm_ne_zero_iff (R := ℤ)).mpr (sub_ne_zero.mpr h)
  have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv
  have hhi : ((Algebra.norm ℤ (t ^ 5 - 1)).natAbs : ℝ) ≤ 4 * 4 := by
    rw [F.prod]
    simp only [map_sub, map_one, map_pow]
    exact mul_le_mul (norm_pow_sub_one h₁) (norm_pow_sub_one h₂) (sq_nonneg _) (by norm_num)
  have h25 : (25 : ℝ) ≤ (Algebra.norm ℤ (t ^ 5 - 1)).natAbs := by exact_mod_cast hlo
  linarith

private lemma unit_phase (F : Frame) (u : Rˣ) :
    ∃ k : ℕ, F.σ (F.σ (u : R)) = F.z ^ k * u := by
  obtain ⟨t, ht⟩ := u.isUnit.dvd (a := F.σ (F.σ (u : R)))
  have hd : F.z - 1 ∣ t - 1 := by
    apply u.isUnit.dvd_mul_left.mp
    rw [mul_sub, mul_one, ← ht]
    exact dvd_sub_comm.mp (F.diff u)
  have h₁ : ‖F.f t‖ = 1 := by
    apply norm_one_of_conj (u.isUnit.map F.f).ne_zero
    rw [← F.cj, ht, map_mul]
  have h₂ : ‖F.f (F.σ t)‖ = 1 := by
    apply norm_one_of_conj ((u.isUnit.map F.σ).map F.f).ne_zero
    rw [← F.cj, ht, map_mul, map_mul]
  obtain ⟨k, _, hk⟩ := F.root.eq_pow_of_pow_eq_one (fifth_root F hd h₁ h₂)
  exact ⟨k, by rw [ht, hk, mul_comm]⟩

private lemma bar_z (F : Frame) : F.σ (F.σ F.z) = F.z ^ 4 := by
  rw [F.sq, map_pow, F.sq, ← pow_mul]

private lemma third_z (F : Frame) : F.σ (F.σ (F.σ F.z)) = F.z ^ 3 := by
  rw [bar_z, map_pow, F.sq, ← pow_mul]
  exact pow_eq_pow_of_modEq (by decide) F.root.pow_eq_one

private lemma pair_product {z : R} (hz : IsPrimitiveRoot z 5) (x : R) :
    (x - z) * ((x - z ^ 2) * ((x - z ^ 4) * (x - z ^ 3))) = x ^ 4 + x ^ 3 + x ^ 2 + x + 1 := by
  have hsum : (z + z ^ 4) + (z ^ 2 + z ^ 3) = -1 := by
    have h := hz.geom_sum_eq_zero (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linear_combination h
  have hprod : (z + z ^ 4) * (z ^ 2 + z ^ 3) = -1 := by
    linear_combination hsum + (z + z ^ 2) * hz.pow_eq_one
  calc
    _ = (x ^ 2 - (z + z ^ 4) * x + 1) * (x ^ 2 - (z ^ 2 + z ^ 3) * x + 1) := by
      rw [show x ^ 2 - (z + z ^ 4) * x + 1 = (x - z) * (x - z ^ 4) by
        linear_combination -hz.pow_eq_one,
        show x ^ 2 - (z ^ 2 + z ^ 3) * x + 1 = (x - z ^ 2) * (x - z ^ 3) by
        linear_combination -hz.pow_eq_one]
      ring
    _ = _ := by linear_combination -(x ^ 3 + x) * hsum + x ^ 2 * hprod

private lemma full_product (F : Frame) (X : ℕ) :
    ((X : R) - F.z) * others F ((X : R) - F.z) =
      ((X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℕ) : R) := by
  simp only [others, map_sub, map_natCast]
  rw [third_z, bar_z, F.sq, pair_product F.root]
  push_cast
  rfl

-- Modulo five the quartic is (X - 1)⁴.
private lemma mod_five {X : ℕ} (hd : 5 ∣ X ^ 4 + X ^ 3 + X ^ 2 + X + 1) :
    (5 : ℤ) ∣ (X : ℤ) - 1 := by
  have hp : Prime (5 : ℤ) := by norm_num; decide
  apply hp.dvd_of_dvd_pow (n := 4)
  obtain ⟨k, hk⟩ := hd
  have he : (X : ℤ) ^ 4 + X ^ 3 + X ^ 2 + X + 1 = 5 * k := by exact_mod_cast hk
  refine ⟨(k : ℤ) - X ^ 3 + X ^ 2 - X, ?_⟩
  linear_combination he

-- At X = 1 modulo five, the quartic is five modulo 25.
private lemma prime_to_five {X W c l : ℕ} (hl5 : 5 ≤ l)
    (he : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = c * W ^ l) : W.Coprime 5 := by
  apply Nat.Coprime.symm
  rw [(show Nat.Prime 5 by decide).coprime_iff_not_dvd]
  intro hd
  have h25 : 5 ^ 2 ∣ X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
    rw [he]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow W (by omega))) _
  obtain ⟨k, hk⟩ := mod_five ((dvd_pow_self 5 (by decide : 2 ≠ 0)).trans h25)
  obtain ⟨n, hn⟩ := h25
  have h : (X : ℤ) ^ 4 + X ^ 3 + X ^ 2 + X + 1 = 5 ^ 2 * n := by exact_mod_cast hn
  rw [show (X : ℤ) = 5 * k + 1 by omega] at h
  have hbad : (5 : ℤ) ∣ 1 := by
    refine ⟨(n : ℤ) - (25 * k ^ 4 + 25 * k ^ 3 + 10 * k ^ 2 + 2 * k), ?_⟩
    apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
    linear_combination h
  norm_num at hbad

-- Two unscaled factors differ by a divisor of 5. After division, it suffices
-- to know that a itself is prime to 5.
private lemma coprime_orbit (F : Frame) {a : R} {X : ℕ} (ha : a ∣ (X : R) - F.z)
    (h5 : IsCoprime a 5) : IsCoprime a (others F a) := by
  have aux (b : R) (i : ℕ) (hi : i.Coprime 5) (hb : b ∣ (X : R) - F.z ^ (1 + i)) :
      IsCoprime a b := by
    have hdiff : F.z ^ (1 + i) - F.z ∣ (5 : R) := by
      have hass := F.root.associated_pow_add_sub_sub_one (by decide) 1 hi
      rw [pow_one] at hass
      simpa using hass.dvd'.trans (F.root.sub_one_dvd_natCast (by decide))
    apply IsRelPrime.isCoprime
    intro d hda hdb
    refine h5.isUnit_of_dvd' hda (dvd_trans ?_ hdiff)
    simpa only [sub_sub_sub_cancel_left] using dvd_sub (hda.trans ha) (hdb.trans hb)
  have h₁ := map_dvd F.σ ha
  have h₂ := map_dvd F.σ h₁
  have h₃ := map_dvd F.σ h₂
  simp only [map_sub, map_natCast] at h₁ h₂ h₃
  rw [F.sq] at h₁
  rw [bar_z] at h₂
  rw [third_z] at h₃
  exact (aux _ 1 (by decide) h₁).mul_right
    ((aux _ 3 (by decide) h₂).mul_right (aux _ 2 (by decide) h₃))

private lemma ramified_factor (F : Frame) {X c : ℕ} (hc : c = 1 ∨ c = 5)
    (hd : c ∣ X ^ 4 + X ^ 3 + X ^ 2 + X + 1) :
    ∃ (g : R) (j : ℕ), g ∣ (X : R) - F.z ∧ F.σ (F.σ g) = sgn c * F.z ^ j * g ∧
      g * others F g = c := by
  rcases hc with rfl | rfl
  · exact ⟨1, 0, one_dvd _, by simp [sgn], by simp [others]⟩
  refine ⟨1 - F.z, 4, ?_, ?_, ?_⟩
  · have hx : (5 : R) ∣ (X : R) - 1 := by
      simpa using map_dvd (Int.castRingHom R) (mod_five hd)
    have h5 : F.z - 1 ∣ (5 : R) := by simpa using F.root.sub_one_dvd_natCast (by decide)
    rw [← neg_sub F.z 1, neg_dvd]
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (h5.trans hx) (dvd_refl (F.z - 1))
  · simp only [map_sub, map_one, bar_z, sgn, ite_eq_right (by decide : 5 ≠ 1)]
    linear_combination -F.root.pow_eq_one
  · simpa using full_product F 1

private lemma remove_ramification (F : Frame) {X W c l : ℕ} (hc : c = 1 ∨ c = 5)
    (hl5 : 5 ≤ l) (he : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = c * W ^ l) :
    ∃ (a g : R) (j : ℕ), (X : R) - F.z = g * a ∧ F.σ (F.σ g) = sgn c * F.z ^ j * g ∧
      a * others F a = (W : R) ^ l ∧ IsCoprime a (others F a) := by
  obtain ⟨g, j, ⟨a, ha⟩, hσ, hg⟩ := ramified_factor F hc (he ▸ dvd_mul_right c (W ^ l))
  have hc0 : (c : R) ≠ 0 := by rw [Nat.cast_ne_zero]; omega
  have hprod : a * others F a = (W : R) ^ l := by
    apply mul_left_cancel₀ hc0
    calc
      _ = (g * a) * others F (g * a) := by
        rw [← hg]
        simp only [others, map_mul]
        ring
      _ = _ := by rw [← ha, full_product, he, Nat.cast_mul, Nat.cast_pow]
  have hw : IsCoprime ((W : R) ^ l) 5 := by
    simpa only [Nat.cast_ofNat] using (prime_to_five hl5 he).cast.pow_left (R := R) (m := l)
  rw [← hprod] at hw
  exact ⟨a, g, j, ha, hσ, hprod, coprime_orbit F (ha ▸ dvd_mul_left _ _) hw.of_mul_left_left⟩

private lemma split_of_power (F : Frame) {a b : R} {W l : ℕ} (hl : l ≠ 0)
    (ha : a * others F a = (W : R) ^ l) (hcop : IsCoprime a (others F a))
    (hb : Associated (b ^ l) a) (hna : a ≠ 0) : Split F W b := by
  have hdiv := (dvd_pow_self b hl).trans hb.dvd
  have h₁ := map_dvd F.σ hdiv
  have h₂ := map_dvd F.σ h₁
  obtain ⟨hp, hq, hr⟩ := (show IsCoprime a (F.σ a) ∧ IsCoprime a (F.σ (F.σ a)) ∧
      IsCoprime a (F.σ (F.σ (F.σ a))) by simpa only [others, IsCoprime.mul_right_iff] using hcop)
  refine ⟨?_, ?_, hp.mono hdiv h₁, hq.mono hdiv h₂, hr.mono hdiv (map_dvd F.σ h₂)⟩
  · exact ne_zero_of_dvd_ne_zero hna hdiv
  have hnorm : (Algebra.norm ℤ a).natAbs = W ^ l := by
    have he := congrArg (fun x : R => ‖F.f x‖) ha
    simp only [others, map_mul, F.cj, norm_mul, Complex.norm_conj, map_pow, map_natCast,
      norm_pow, Complex.norm_natCast] at he
    apply Nat.cast_injective (R := ℝ)
    rw [F.prod, Nat.cast_pow, ← he]
    ring
  obtain ⟨u, hu⟩ := hb
  have hunit := Int.isUnit_iff_natAbs_eq.mp (u.isUnit.map (Algebra.norm ℤ))
  rw [← hu, map_mul, map_pow, Int.natAbs_mul, Int.natAbs_pow, hunit, mul_one] at hnorm
  exact Nat.pow_left_injective hl hnorm

-- For l prime to 5 take the l-th root of z^(2m) in the group of fifth roots.
private lemma phase_root (F : Frame) {l : ℕ} (hl : l.Coprime 5) (m : ℕ) :
    ∃ r : R, IsUnit r ∧ F.z ^ m * r ^ l = F.σ (F.σ r) ^ l := by
  let r := (F.z ^ (2 * m)) ^ (l ^ 3)
  have hr : r ^ l = F.z ^ (2 * m) := by
    have he : l ^ 3 * l ≡ 1 [MOD 5] := by
      simpa only [Nat.totient_prime (by decide : Nat.Prime 5), show 5 - 1 = 3 + 1 by rfl,
        pow_succ l 3] using Nat.ModEq.pow_totient hl
    have hz : (F.z ^ (2 * m)) ^ 5 = 1 := by rw [pow_right_comm, F.root.pow_eq_one, one_pow]
    exact (pow_mul _ _ _).symm.trans ((pow_eq_pow_of_modEq he hz).trans (pow_one _))
  refine ⟨r, ((F.root.isUnit (by decide)).pow _).pow _, ?_⟩
  rw [← map_pow, ← map_pow, hr, map_pow, map_pow, bar_z, ← pow_mul, ← pow_add]
  exact pow_eq_pow_of_modEq (by unfold Nat.ModEq; omega) F.root.pow_eq_one

private lemma adjust_phase (F : Frame) {a g : R} {c j l : ℕ} (hl : l.Prime) (hl5 : 5 ≤ l)
    (hg : F.σ (F.σ g) = sgn c * F.z ^ j * g) (hpow : ∃ b, Associated (b ^ l) a) :
    ∃ (b : R) (m : ℕ), Associated (b ^ l) a ∧ (l = 5 ∨ m = 0) ∧
      F.σ (F.σ (g * a)) * (sgn c * b) ^ l = F.z ^ m * (g * a) * F.σ (F.σ b) ^ l := by
  obtain ⟨b, hb⟩ := hpow
  have hraw : ∃ m : ℕ, F.σ (F.σ (g * a)) * (sgn c * b) ^ l =
      F.z ^ m * (g * a) * F.σ (F.σ b) ^ l := by
    obtain ⟨u, hu⟩ := hb
    obtain ⟨k, hk⟩ := unit_phase F u
    have hs : sgn c * sgn c ^ l = 1 := by
      unfold sgn
      split
      · simp
      · rw [(hl.odd_of_ne_two (by omega)).neg_pow]; simp
    refine ⟨j + k, ?_⟩
    rw [← hu, pow_add, mul_pow]
    simp only [map_mul, map_pow, hg, hk]
    linear_combination F.z ^ j * F.z ^ k * g * b ^ l * u * F.σ (F.σ b) ^ l * hs
  obtain ⟨m, hm⟩ := hraw
  by_cases h5 : l = 5
  · exact ⟨b, m, hb, .inl h5, hm⟩
  obtain ⟨r, hr, hfix⟩ := phase_root F ((Nat.coprime_primes hl (by decide)).mpr h5) m
  refine ⟨b * r, 0, ?_, .inr rfl, ?_⟩
  · rw [mul_pow]
    exact (associated_mul_unit_left _ _ (hr.pow l)).trans hb
  · rw [← mul_assoc (sgn c), mul_pow, ← mul_assoc, hm, pow_zero, one_mul,
      map_mul, map_mul, mul_pow, ← hfix]
    ring

private lemma ratio_norm (c : ℕ) {w : ℂ} (hw : w ≠ 0) : ‖ratio c w‖ = 1 := by
  unfold ratio
  split <;> simp [div_self, hw]

private lemma ratio_pow (F : Frame) {b : R} {X c l m : ℕ} (hx : 2 ≤ X) (hb : b ≠ 0)
    (he : F.σ (F.σ ((X : R) - F.z)) * (sgn c * b) ^ l =
      F.z ^ m * ((X : R) - F.z) * F.σ (F.σ b) ^ l)
    (e : R →+* ℂ) (hi : Function.Injective e) (hcj : ∀ t, e (F.σ (F.σ t)) = conj (e t)) :
    ratio c (e b) ^ l = e F.z ^ m * (((X : ℂ) - e F.z) / ((X : ℂ) - conj (e F.z))) := by
  have hn : (X : ℂ) - conj (e F.z) ≠ 0 := by
    intro h
    have hnorm := congrArg norm (sub_eq_zero.mp h)
    rw [Complex.norm_natCast, Complex.norm_conj,
      (F.root.map_of_injective hi).norm'_eq_one (by decide)] at hnorm
    have : X = 1 := by exact_mod_cast hnorm
    omega
  have hnb := (map_ne_zero_iff e hi).mpr hb
  have hs : e (sgn c * b) = if c = 1 then e b else -e b := by
    by_cases h : c = 1 <;> simp [sgn, h]
  have h := congrArg e he
  rw [map_mul, hcj, map_pow, hs] at h
  simp only [map_sub, map_natCast, map_mul, map_pow, hcj] at h
  rw [ratio, div_pow, ← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (by simpa using hnb)) hn,
    mul_comm]
  exact h

private lemma to_angles (F : Frame) {b : R} {X c l m : ℕ} (hx : 2 ≤ X) (hb : b ≠ 0)
    (hm : l = 5 ∨ m = 0)
    (he : F.σ (F.σ ((X : R) - F.z)) * (sgn c * b) ^ l =
      F.z ^ m * ((X : R) - F.z) * F.σ (F.σ b) ^ l) :
    Angles X l (F.f F.z) (ratio c (F.f b)) (ratio c (F.f (F.σ b))) := by
  have hs := (map_ne_zero_iff F.σ F.σ.injective).mpr hb
  refine ⟨F.root.map_of_injective F.inj, ratio_norm c ((map_ne_zero_iff F.f F.inj).mpr hb),
    ratio_norm c ((map_ne_zero_iff F.f F.inj).mpr hs), m, hm,
    ratio_pow F hx hb he F.f F.inj F.cj, ?_⟩
  rw [← map_pow F.f, ← F.sq]
  exact ratio_pow F hx hb he (F.f.comp F.σ.toRingHom) (F.inj.comp F.σ.injective)
    (fun t => F.cj (F.σ t))

-- Extract one member of the four pairwise coprime factors, up to units and ramification.
public theorem five_split (F : Frame) {X W c l : ℕ} (hx : 2 ≤ X) (hc : c = 1 ∨ c = 5)
    (hl : l.Prime) (hl5 : 5 ≤ l) (he : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = c * W ^ l) :
    ∃ b : R, Split F W b ∧ Angles X l (F.f F.z) (ratio c (F.f b)) (ratio c (F.f (F.σ b))) := by
  obtain ⟨a, g, j, heq, hg, ha, hcop⟩ := remove_ramification F hc hl5 he
  obtain ⟨b, m, hb, hm, hphase⟩ := adjust_phase F hl hl5 hg
    (exists_associated_pow_of_mul_eq_pow' hcop ha)
  have hna : a ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul, eq_comm, pow_eq_zero_iff hl.ne_zero, Nat.cast_eq_zero] at ha
    rw [ha, zero_pow hl.ne_zero, mul_zero] at he
    omega
  have hsplit := split_of_power F hl.ne_zero ha hcop hb hna
  exact ⟨b, hsplit, to_angles F hx hsplit.nb hm (by rw [heq]; exact hphase)⟩

end MetaMathlibExt.NagellLjunggrenStructure.Internal
