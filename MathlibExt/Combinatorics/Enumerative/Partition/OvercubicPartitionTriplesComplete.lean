/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.OvercubicPartitionTriples
public import MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientThreeDissection
import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPendCountTwentySevenMulAddNineteen
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductCongruence
import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProductFourthTwoDissection
import MathlibExt.Combinatorics.Enumerative.Partition.SignedEulerProduct

/-!
# Congruences for overcubic partition triples

Proves the 2-dissection of $f_1^2$, the 3-dissection of $f_1^3$, and all remaining congruence
families for overcubic partition triples $\mathrm{bt}(n)$ from S. Shivaprasada Nayaka,
B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility Properties for Overcubic Partition Triples*,
INTEGERS 24 (2024), Article A80.
-/

open PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

namespace OvercubicPartitionTriplesComplete

local notation "𝔣" => qEulerProduct

private lemma isUnit_qEulerProduct (k : ℕ) (hk : 1 ≤ k) : IsUnit (𝔣 k) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qEulerProduct hk]
  exact isUnit_one

private lemma rescale_neg_one_qEulerProduct_even (k : ℕ) (hk : 0 < k) :
    rescale (-1 : ℤ) (𝔣 (2 * k)) = 𝔣 (2 * k) := by
  have h2k : 2 * k ≠ 0 := by omega
  rw [qEulerProduct_eq_expand (2 * k) h2k]
  ext n
  by_cases h : 2 * k ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_rescale, coeff_expand_mul, show (-1 : ℤ) ^ (2 * k * m) = 1 by
      rw [show 2 * k * m = 2 * (k * m) by ring, pow_mul]; norm_num, one_mul]
  · rw [coeff_rescale, coeff_expand_of_not_dvd _ _ _ h, mul_zero]

/-! ### Power series slicing -/

/-- Extract coefficients along the arithmetic progression `d * n + r`. -/
private noncomputable def slice {R : Type*} [CommRing R] (d r : ℕ) (F : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => coeff (d * n + r) F

@[simp]
private lemma coeff_slice {R : Type*} [CommRing R] (d r n : ℕ) (F : R⟦X⟧) :
    coeff n (slice d r F) = coeff (d * n + r) F :=
  coeff_mk n _

private lemma slice_zero {R : Type*} [CommRing R] (d r : ℕ) :
    slice d r (0 : R⟦X⟧) = 0 := by
  ext n; simp

private lemma slice_add {R : Type*} [CommRing R] (d r : ℕ) (F G : R⟦X⟧) :
    slice d r (F + G) = slice d r F + slice d r G := by
  ext n; simp

private lemma slice_sub {R : Type*} [CommRing R] (d r : ℕ) (F G : R⟦X⟧) :
    slice d r (F - G) = slice d r F - slice d r G := by
  ext n; simp

private lemma slice_neg {R : Type*} [CommRing R] (d r : ℕ) (F : R⟦X⟧) :
    slice d r (-F) = -slice d r F := by
  ext n; simp

private lemma slice_C_mul {R : Type*} [CommRing R] (d r : ℕ) (c : R) (F : R⟦X⟧) :
    slice d r (C c * F) = C c * slice d r F := by
  ext n; simp

private lemma slice_natCast_mul {R : Type*} [CommRing R] (d r c : ℕ) (F : R⟦X⟧) :
    slice d r ((c : R⟦X⟧) * F) = (c : R⟦X⟧) * slice d r F := by
  simpa only [map_natCast] using slice_C_mul d r (c : R) F

private lemma slice_ofNat_mul {R : Type*} [CommRing R] (d r c : ℕ) [c.AtLeastTwo] (F : R⟦X⟧) :
    slice d r ((OfNat.ofNat c : R⟦X⟧) * F) = (OfNat.ofNat c : R⟦X⟧) * slice d r F := by
  ext n; simp

private lemma slice_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (d r : ℕ)
    (F : R⟦X⟧) : slice d r (map φ F) = map φ (slice d r F) := by
  ext n; simp

private lemma slice_slice {R : Type*} [CommRing R] (d₁ r₁ d₂ r₂ : ℕ) (F : R⟦X⟧) :
    slice d₁ r₁ (slice d₂ r₂ F) = slice (d₂ * d₁) (d₂ * r₁ + r₂) F := by
  ext n
  simp only [coeff_slice]
  exact congrArg (fun k => coeff k F) (by ring)

private lemma slice_expand_mul {R : Type*} [CommRing R] {d r : ℕ} (hd : d ≠ 0) (hr : r < d)
    (A B : R⟦X⟧) : slice d r (expand d hd A * B) = A * slice d r B := by
  ext n
  rw [coeff_slice, coeff_mul, coeff_mul]
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (d * p.1, d * p.2 + r)
  have hsum : ∀ a b : ℕ, d * a + b = d * n + r → a ≤ n ∧ b = d * (n - a) + r := by
    intro a b hab
    have han : a ≤ n := by
      by_contra h
      have hlt : n < a := Nat.lt_of_not_le h
      have : d * (n + 1) ≤ d * a := Nat.mul_le_mul_left d hlt
      nlinarith
    refine ⟨han, ?_⟩
    have hmul : d * a + d * (n - a) = d * n := by rw [← Nat.mul_add, Nat.add_sub_of_le han]
    omega
  have hfilt :
      ∑ p ∈ Finset.antidiagonal (d * n + r), coeff p.1 (expand d hd A) * coeff p.2 B =
        ∑ p ∈ (Finset.antidiagonal (d * n + r)).filter (fun p => d ∣ p.1),
          coeff p.1 (expand d hd A) * coeff p.2 B := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hdiv : d ∣ p.1
    · simp [hdiv]
    · simp [hdiv, coeff_expand_of_not_dvd _ _ _ hdiv]
  rw [hfilt]
  symm
  refine Finset.sum_nbij' f (fun p => (p.1 / d, p.2 / d)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
    refine ⟨?_, dvd_mul_right d p.1⟩
    dsimp [f]
    calc
      d * p.1 + (d * p.2 + r) = d * (p.1 + p.2) + r := by ring
      _ = d * n + r := by rw [hp]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp ⊢
    obtain ⟨a, ha⟩ := hp.2
    have ⟨han, hp2⟩ := hsum a p.2 (ha ▸ hp.1)
    have h1 : p.1 / d = a := by rw [ha, Nat.mul_div_cancel_left _ hdpos]
    have h2 : p.2 / d = n - a := by
      rw [hp2, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hr, add_zero]
    rw [h1, h2]
    omega
  · intro p _
    dsimp [f]
    rw [Nat.mul_div_cancel_left _ hdpos, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hr, add_zero]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    obtain ⟨a, ha⟩ := hp.2
    have ⟨_, hp2⟩ := hsum a p.2 (ha ▸ hp.1)
    have h1 : p.1 / d = a := by rw [ha, Nat.mul_div_cancel_left _ hdpos]
    have h2 : p.2 / d = n - a := by
      rw [hp2, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hr, add_zero]
    dsimp [f]
    rw [h1, h2]
    exact Prod.ext ha.symm hp2.symm
  · intro p _
    dsimp [f]
    rw [coeff_expand_mul, coeff_slice]

private lemma slice_expand_one {R : Type*} [CommRing R] {d r : ℕ} (hd : d ≠ 0) (hr : r < d)
    (A : R⟦X⟧) : slice d r (expand d hd A) = if r = 0 then A else 0 := by
  have h := slice_expand_mul hd hr A (1 : R⟦X⟧)
  rw [mul_one] at h
  rw [h]
  split_ifs with h0
  · subst h0
    have h1 : slice d 0 (1 : R⟦X⟧) = 1 := by
      ext n
      rw [coeff_slice, coeff_one, coeff_one]
      simp [hd]
    rw [h1, mul_one]
  · have h1 : slice d r (1 : R⟦X⟧) = 0 := by
      ext n
      rw [coeff_slice, coeff_one, map_zero]
      simp [h0]
    rw [h1, mul_zero]

private lemma slice_X_mul_expand {R : Type*} [CommRing R] {d r : ℕ} (hd : d ≠ 0) (hr : r < d)
    (h1 : 1 < d) (A : R⟦X⟧) :
    slice d r (X * expand d hd A) = if r = 1 then A else 0 := by
  rw [mul_comm, slice_expand_mul hd hr A X]
  split_ifs with hr1
  · subst hr1
    have hX : slice d 1 (X : R⟦X⟧) = 1 := by
      ext n
      rw [coeff_slice, coeff_X, coeff_one]
      simp [hd]
    rw [hX, mul_one]
  · have hX : slice d r (X : R⟦X⟧) = 0 := by
      ext n
      rw [coeff_slice, coeff_X, map_zero]
      have hne : d * n + r ≠ 1 := by
        rcases n with _ | n
        · omega
        · nlinarith
      simp [hne]
    rw [hX, mul_zero]

private lemma slice_X_sq_mul_expand_three {R : Type*} [CommRing R] (r : ℕ) (hr : r < 3)
    (A : R⟦X⟧) : slice 3 r (X ^ 2 * expand 3 (by decide) A) = if r = 2 then A else 0 := by
  rw [mul_comm, slice_expand_mul (by decide) hr A (X ^ 2)]
  split_ifs with hr2
  · subst hr2
    have hX : slice 3 2 (X ^ 2 : R⟦X⟧) = 1 := by
      ext n
      rw [coeff_slice, coeff_X_pow, coeff_one]
      simp
    rw [hX, mul_one]
  · have hX : slice 3 r (X ^ 2 : R⟦X⟧) = 0 := by
      ext n
      rw [coeff_slice, coeff_X_pow, map_zero]
      have hne : 3 * n + r ≠ 2 := by omega
      simp [hne]
    rw [hX, mul_zero]

private lemma slice_X_cube_mul_expand_three {R : Type*} [CommRing R] (r : ℕ) (hr : r < 3)
    (A : R⟦X⟧) : slice 3 r (X ^ 3 * expand 3 (by decide) A) = if r = 0 then X * A else 0 := by
  have hX3 : (X : R⟦X⟧) ^ 3 = expand 3 (by decide) X := by simp [expand_X]
  rw [hX3, ← map_mul, slice_expand_one (by decide) hr]

/-! ### Euler products and their inverses over `ℤ` and `ZMod m` -/

private noncomputable def invF (k : ℕ) : ℤ⟦X⟧ :=
  invOfUnit (𝔣 k) 1

private lemma qEulerProduct_mul_invF (k : ℕ) (hk : 1 ≤ k) : 𝔣 k * invF k = 1 :=
  mul_invOfUnit (𝔣 k) 1 (by simpa using constantCoeff_qEulerProduct hk)

private lemma invF_mul_qEulerProduct (k : ℕ) (hk : 1 ≤ k) : invF k * 𝔣 k = 1 := by
  rw [mul_comm, qEulerProduct_mul_invF k hk]

private lemma expand_qEulerProduct (d k : ℕ) (hd : d ≠ 0) (hk : 1 ≤ k) :
    expand d hd (𝔣 k) = 𝔣 (d * k) := by
  rw [qEulerProduct_eq_expand (d * k) (mul_ne_zero hd (by omega)),
    qEulerProduct_eq_expand k (by omega), expand_mul]

private lemma expand_invF (d k : ℕ) (hd : d ≠ 0) (hk : 1 ≤ k) :
    expand d hd (invF k) = invF (d * k) := by
  have hdk : 1 ≤ d * k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd (by omega))
  have hmul : 𝔣 (d * k) * expand d hd (invF k) = 1 := by
    rw [← expand_qEulerProduct d k hd hk, ← map_mul, qEulerProduct_mul_invF k hk, map_one]
  calc
    expand d hd (invF k)
        = (invF (d * k) * 𝔣 (d * k)) * expand d hd (invF k) := by
            rw [invF_mul_qEulerProduct _ hdk, one_mul]
    _ = invF (d * k) * (𝔣 (d * k) * expand d hd (invF k)) := by ring
    _ = invF (d * k) := by rw [hmul, mul_one]

/-- Reduction of an integer power series to `(ZMod m)⟦X⟧`. -/
private noncomputable def red (m : ℕ) : ℤ⟦X⟧ →+* (ZMod m)⟦X⟧ :=
  map (Int.castRingHom (ZMod m))

private lemma map_expand_comm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {d : ℕ} (hd : d ≠ 0) (F : R⟦X⟧) :
    map φ (expand d hd F) = expand d hd (map φ F) := by
  ext n
  by_cases h : d ∣ n
  · obtain ⟨k, rfl⟩ := h
    simp [coeff_expand_mul]
  · simp [coeff_expand_of_not_dvd _ _ _ h]

private lemma red_expand (m d : ℕ) (hd : d ≠ 0) (F : ℤ⟦X⟧) :
    red m (expand d hd F) = expand d hd (red m F) :=
  map_expand_comm _ hd F

private lemma slice_red (m d r : ℕ) (F : ℤ⟦X⟧) :
    slice d r (red m F) = red m (slice d r F) :=
  slice_map _ d r F

private lemma red_ofNat_mul (m c : ℕ) [c.AtLeastTwo] (F : ℤ⟦X⟧) :
    red m ((OfNat.ofNat c : ℤ⟦X⟧) * F) = (OfNat.ofNat c : (ZMod m)⟦X⟧) * red m F := by
  rw [map_mul, map_ofNat]

private lemma red_X (m : ℕ) : red m X = X := map_X _

private lemma red_X_mul (m : ℕ) (F : ℤ⟦X⟧) : red m (X * F) = X * red m F := by
  rw [map_mul, red_X]

private lemma coeff_red (m n : ℕ) (F : ℤ⟦X⟧) :
    coeff n (red m F) = ((coeff n F : ℤ) : ZMod m) := by
  simp [red]

private lemma red_castHom {d m : ℕ} (hd : d ∣ m) (F : ℤ⟦X⟧) :
    map (ZMod.castHom hd (ZMod d)) (red m F) = red d F := by
  ext n; simp [red]

private lemma map_castHom_ofNat_mul {d m : ℕ} (hd : d ∣ m) (c : ℕ) [c.AtLeastTwo]
    (F : (ZMod m)⟦X⟧) :
    map (ZMod.castHom hd (ZMod d)) ((OfNat.ofNat c : (ZMod m)⟦X⟧) * F) =
      (OfNat.ofNat c : (ZMod d)⟦X⟧) * map (ZMod.castHom hd (ZMod d)) F := by
  rw [map_mul, map_ofNat]

private lemma red_expand_qEulerProduct_pow (m d k e : ℕ) (hd : d ≠ 0) (hk : 1 ≤ k) :
    expand d hd (red m (𝔣 k ^ e)) = red m (𝔣 (d * k) ^ e) := by
  rw [← red_expand, map_pow, expand_qEulerProduct d k hd hk]

private lemma red_qEulerProduct_mul_invF (m k : ℕ) (hk : 1 ≤ k) :
    red m (𝔣 k) * red m (invF k) = 1 := by
  rw [← map_mul, qEulerProduct_mul_invF k hk, map_one]

private lemma red_qEulerProduct_pow_two_mod_two (k : ℕ) (hk : 1 ≤ k) :
    red 2 (𝔣 k) ^ 2 = red 2 (𝔣 (2 * k)) := by
  ext n
  rw [← map_pow, red, coeff_map, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff]
  have h := qEulerProduct_iterated_primePower_congruence 2 1 k 1 1 Nat.prime_two hk
    one_pos one_pos le_rfl n
  simpa [mul_comm k 2] using h

private lemma red_qEulerProduct_pow_four_mod_four (k : ℕ) (hk : 1 ≤ k) :
    red 4 (𝔣 k) ^ 4 = red 4 (𝔣 (2 * k)) ^ 2 := by
  ext n
  rw [← map_pow, ← map_pow, red, coeff_map, coeff_map, Int.coe_castRingHom,
    ZMod.intCast_eq_intCast_iff]
  have h := qEulerProduct_iterated_primePower_congruence 2 2 k 1 1 Nat.prime_two hk
    one_pos one_pos (by decide) n
  simpa [mul_comm k 2] using h

private lemma red_qEulerProduct_pow_eight_mod_eight (k : ℕ) (hk : 1 ≤ k) :
    red 8 (𝔣 k) ^ 8 = red 8 (𝔣 (2 * k)) ^ 4 := by
  ext n
  rw [← map_pow, ← map_pow, red, coeff_map, coeff_map, Int.coe_castRingHom,
    ZMod.intCast_eq_intCast_iff]
  have h := qEulerProduct_iterated_primePower_congruence 2 3 k 1 1 Nat.prime_two hk
    one_pos one_pos (by decide) n
  simpa [mul_comm k 2] using h

private lemma red_qEulerProduct_pow_sixteen_mod_sixteen (k : ℕ) (hk : 1 ≤ k) :
    red 16 (𝔣 k) ^ 16 = red 16 (𝔣 (2 * k)) ^ 8 := by
  ext n
  rw [← map_pow, ← map_pow, red, coeff_map, coeff_map, Int.coe_castRingHom,
    ZMod.intCast_eq_intCast_iff]
  have h := qEulerProduct_iterated_primePower_congruence 2 4 k 1 1 Nat.prime_two hk
    one_pos one_pos (by decide) n
  simpa [mul_comm k 2] using h

private lemma red_invF_pow_eq {m k a b : ℕ} (hk : 1 ≤ k) (h2k : 1 ≤ 2 * k)
    (h : red m (𝔣 k) ^ a = red m (𝔣 (2 * k)) ^ b) :
    red m (invF k) ^ a = red m (invF (2 * k)) ^ b := by
  have h1 : red m (𝔣 k) ^ a * red m (invF k) ^ a = 1 := by
    rw [← mul_pow, red_qEulerProduct_mul_invF m k hk, one_pow]
  have h2 : red m (𝔣 (2 * k)) ^ b * red m (invF (2 * k)) ^ b = 1 := by
    rw [← mul_pow, red_qEulerProduct_mul_invF m (2 * k) h2k, one_pow]
  calc
    red m (invF k) ^ a
        = red m (invF k) ^ a * (red m (𝔣 (2 * k)) ^ b * red m (invF (2 * k)) ^ b) := by
            rw [h2, mul_one]
    _ = (red m (𝔣 k) ^ a * red m (invF k) ^ a) * red m (invF (2 * k)) ^ b := by
            rw [← h]; ring
    _ = red m (invF (2 * k)) ^ b := by rw [h1, one_mul]

private lemma red_invF_pow_two_mod_two (k : ℕ) (hk : 1 ≤ k) :
    red 2 (invF k) ^ 2 = red 2 (invF (2 * k)) := by
  have h := red_invF_pow_eq (a := 2) (b := 1) hk (by omega)
    (by simpa using red_qEulerProduct_pow_two_mod_two k hk)
  simpa using h

private lemma mul_red_eq_of_red_eq {c d : ℕ} {F G : ℤ⟦X⟧}
    (h : red d F = red d G) :
    (c : (ZMod (c * d))⟦X⟧) * red (c * d) F = (c : (ZMod (c * d))⟦X⟧) * red (c * d) G := by
  ext n
  have hn := congrArg (coeff n) h
  simp only [red, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff] at hn
  have hmul : (c : ℤ) * coeff n F ≡ (c : ℤ) * coeff n G [ZMOD ((c * d : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hn ⊢
    push_cast
    rw [← mul_sub]
    exact mul_dvd_mul_left (c : ℤ) hn
  have hcast := (ZMod.intCast_eq_intCast_iff _ _ (c * d)).mpr hmul
  simpa [red, coeff_natCast_mul] using hcast

private lemma red_eq_of_red_mul_eq {d m : ℕ} (hd : d ∣ m) {F G : ℤ⟦X⟧}
    (h : red m F = red m G) : red d F = red d G := by
  ext n
  have hn := congrArg (coeff n) h
  simp only [red, coeff_map, Int.coe_castRingHom, ZMod.intCast_eq_intCast_iff] at hn ⊢
  exact hn.of_dvd (Int.ofNat_dvd.mpr hd)

private lemma modEq_of_red_coeff_eq {m : ℕ} {F G : ℤ⟦X⟧} {n₁ n₂ : ℕ}
    (h : coeff n₁ (red m F) = coeff n₂ (red m G)) :
    coeff n₁ F ≡ coeff n₂ G [ZMOD (m : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa [red] using h

private lemma modEq_zero_of_red_coeff_zero {m : ℕ} {F : ℤ⟦X⟧} {n : ℕ}
    (h : coeff n (red m F) = 0) :
    coeff n F ≡ 0 [ZMOD (m : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simpa [red] using h

/-! ### Exact 2-dissections of `invF 1 ^ 2`, `invF 1 ^ 4`, `invF 1 ^ 6`, and `bt` -/

private lemma invF_one_sq_dissection :
    invF 1 ^ 2 =
      expand 2 two_ne_zero (𝔣 4 ^ 5 * invF 1 ^ 5 * invF 8 ^ 2) +
        2 * X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) := by
  have hu : IsUnit (𝔣 1 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 16 ^ 2) :=
    ((((isUnit_qEulerProduct 1 le_rfl).pow 2).mul ((isUnit_qEulerProduct 2 (by decide)).pow 5)).mul
      (isUnit_qEulerProduct 8 (by decide))).mul ((isUnit_qEulerProduct 16 (by decide)).pow 2)
  apply hu.mul_left_cancel
  have h1 := qEulerProduct_mul_invF 1 le_rfl
  have h2 := qEulerProduct_mul_invF 2 (by decide)
  have h8 := qEulerProduct_mul_invF 8 (by decide)
  have h16 := qEulerProduct_mul_invF 16 (by decide)
  have hexp1 : expand 2 two_ne_zero (𝔣 4 ^ 5 * invF 1 ^ 5 * invF 8 ^ 2) =
      𝔣 8 ^ 5 * invF 2 ^ 5 * invF 16 ^ 2 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_invF 2 1 two_ne_zero (by decide),
      expand_invF 2 8 two_ne_zero (by decide)]
  have hexp2 : expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) =
      𝔣 4 ^ 2 * 𝔣 16 ^ 2 * invF 2 ^ 5 * invF 8 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 2 2 two_ne_zero (by decide),
      expand_qEulerProduct 2 8 two_ne_zero (by decide),
      expand_invF 2 1 two_ne_zero (by decide),
      expand_invF 2 4 two_ne_zero (by decide)]
  rw [hexp1, hexp2]
  have hL : 𝔣 1 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 16 ^ 2 * invF 1 ^ 2 =
      𝔣 2 ^ 5 * 𝔣 8 * 𝔣 16 ^ 2 := by
    calc
      _ = (𝔣 1 * invF 1) ^ 2 * (𝔣 2 ^ 5 * 𝔣 8 * 𝔣 16 ^ 2) := by ring
      _ = 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 16 ^ 2 := by rw [h1, one_pow, one_mul]
  have hR1 : 𝔣 1 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 16 ^ 2 * (𝔣 8 ^ 5 * invF 2 ^ 5 * invF 16 ^ 2) =
      𝔣 1 ^ 2 * 𝔣 8 ^ 6 := by
    calc
      _ = (𝔣 2 * invF 2) ^ 5 * (𝔣 16 * invF 16) ^ 2 * (𝔣 1 ^ 2 * 𝔣 8 ^ 6) := by ring
      _ = 𝔣 1 ^ 2 * 𝔣 8 ^ 6 := by rw [h2, h16, one_pow, one_pow, one_mul, one_mul]
  have hR2 : 𝔣 1 ^ 2 * 𝔣 2 ^ 5 * 𝔣 8 * 𝔣 16 ^ 2 *
        (2 * X * (𝔣 4 ^ 2 * 𝔣 16 ^ 2 * invF 2 ^ 5 * invF 8)) =
      2 * X * 𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4 := by
    calc
      _ = (𝔣 2 * invF 2) ^ 5 * (𝔣 8 * invF 8) * (2 * X * 𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) := by ring
      _ = 2 * X * 𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4 := by rw [h2, h8, one_pow, one_mul, one_mul]
  rw [mul_add, hL, hR1, hR2]
  exact one_div_f1_sq_two_dissection

private lemma invF_one_pow_four_dissection :
    invF 1 ^ 4 =
      expand 2 two_ne_zero (𝔣 2 ^ 14 * invF 1 ^ 14 * invF 4 ^ 4) +
        4 * X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 4 ^ 4 * invF 1 ^ 10) := by
  have hu : IsUnit (𝔣 1 ^ 4 * 𝔣 2 ^ 14 * 𝔣 8 ^ 4) :=
    (((isUnit_qEulerProduct 1 le_rfl).pow 4).mul ((isUnit_qEulerProduct 2 (by decide)).pow 14)).mul
      ((isUnit_qEulerProduct 8 (by decide)).pow 4)
  apply hu.mul_left_cancel
  have h1 := qEulerProduct_mul_invF 1 le_rfl
  have h2 := qEulerProduct_mul_invF 2 (by decide)
  have h8 := qEulerProduct_mul_invF 8 (by decide)
  have hexp1 : expand 2 two_ne_zero (𝔣 2 ^ 14 * invF 1 ^ 14 * invF 4 ^ 4) =
      𝔣 4 ^ 14 * invF 2 ^ 14 * invF 8 ^ 4 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 2 2 two_ne_zero (by decide),
      expand_invF 2 1 two_ne_zero (by decide),
      expand_invF 2 4 two_ne_zero (by decide)]
  have hexp2 : expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 4 ^ 4 * invF 1 ^ 10) =
      𝔣 4 ^ 2 * 𝔣 8 ^ 4 * invF 2 ^ 10 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 2 2 two_ne_zero (by decide),
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_invF 2 1 two_ne_zero (by decide)]
  rw [hexp1, hexp2]
  have hL : 𝔣 1 ^ 4 * 𝔣 2 ^ 14 * 𝔣 8 ^ 4 * invF 1 ^ 4 = 𝔣 2 ^ 14 * 𝔣 8 ^ 4 := by
    calc
      _ = (𝔣 1 * invF 1) ^ 4 * (𝔣 2 ^ 14 * 𝔣 8 ^ 4) := by ring
      _ = 𝔣 2 ^ 14 * 𝔣 8 ^ 4 := by rw [h1, one_pow, one_mul]
  have hR1 : 𝔣 1 ^ 4 * 𝔣 2 ^ 14 * 𝔣 8 ^ 4 * (𝔣 4 ^ 14 * invF 2 ^ 14 * invF 8 ^ 4) =
      𝔣 1 ^ 4 * 𝔣 4 ^ 14 := by
    calc
      _ = (𝔣 2 * invF 2) ^ 14 * (𝔣 8 * invF 8) ^ 4 * (𝔣 1 ^ 4 * 𝔣 4 ^ 14) := by ring
      _ = 𝔣 1 ^ 4 * 𝔣 4 ^ 14 := by rw [h2, h8, one_pow, one_pow, one_mul, one_mul]
  have hR2 : 𝔣 1 ^ 4 * 𝔣 2 ^ 14 * 𝔣 8 ^ 4 * (4 * X * (𝔣 4 ^ 2 * 𝔣 8 ^ 4 * invF 2 ^ 10)) =
      4 * X * 𝔣 1 ^ 4 * 𝔣 2 ^ 4 * 𝔣 4 ^ 2 * 𝔣 8 ^ 8 := by
    calc
      _ = (𝔣 2 * invF 2) ^ 10 * (4 * X * 𝔣 1 ^ 4 * 𝔣 2 ^ 4 * 𝔣 4 ^ 2 * 𝔣 8 ^ 8) := by ring
      _ = 4 * X * 𝔣 1 ^ 4 * 𝔣 2 ^ 4 * 𝔣 4 ^ 2 * 𝔣 8 ^ 8 := by rw [h2, one_pow, one_mul]
  rw [mul_add, hL, hR1, hR2]
  exact one_div_f1_pow_four_eight_twelve_two_dissection.1

private lemma invF_one_pow_six_dissection :
    invF 1 ^ 6 =
      expand 2 two_ne_zero
          (𝔣 2 ^ 14 * 𝔣 4 * invF 1 ^ 19 * invF 8 ^ 2 +
            8 * X * 𝔣 2 ^ 4 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 1 ^ 15) +
        X * expand 2 two_ne_zero
          (2 * 𝔣 2 ^ 16 * 𝔣 8 ^ 2 * invF 1 ^ 19 * invF 4 ^ 5 +
            4 * 𝔣 2 ^ 2 * 𝔣 4 ^ 9 * invF 1 ^ 15 * invF 8 ^ 2) := by
  have h6 : invF 1 ^ 6 = invF 1 ^ 2 * invF 1 ^ 4 := by ring
  rw [h6, invF_one_sq_dissection, invF_one_pow_four_dissection]
  have h4 := qEulerProduct_mul_invF 4 (by decide)
  have h4_mul : 𝔣 4 ^ 5 * invF 4 ^ 4 = 𝔣 4 := by
    calc 𝔣 4 ^ 5 * invF 4 ^ 4 = (𝔣 4 * invF 4) ^ 4 * 𝔣 4 := by ring
    _ = 𝔣 4 := by rw [h4, one_pow, one_mul]
  have h4_mul2 : 𝔣 4 ^ 4 * invF 4 = 𝔣 4 ^ 3 := by
    calc 𝔣 4 ^ 4 * invF 4 = (𝔣 4 * invF 4) * 𝔣 4 ^ 3 := by ring
    _ = 𝔣 4 ^ 3 := by rw [h4, one_mul]
  have hX2 : (X : ℤ⟦X⟧) ^ 2 = expand 2 two_ne_zero X := by simp [expand_X]
  have hprod1 :
      (𝔣 4 ^ 5 * invF 1 ^ 5 * invF 8 ^ 2) * (𝔣 2 ^ 14 * invF 1 ^ 14 * invF 4 ^ 4) =
        𝔣 2 ^ 14 * 𝔣 4 * invF 1 ^ 19 * invF 8 ^ 2 := by
    calc
      _ = (𝔣 4 ^ 5 * invF 4 ^ 4) * (𝔣 2 ^ 14 * invF 1 ^ 19 * invF 8 ^ 2) := by ring
      _ = _ := by rw [h4_mul]; ring
  have hprod2 :
      (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) * (𝔣 2 ^ 2 * 𝔣 4 ^ 4 * invF 1 ^ 10) =
        𝔣 2 ^ 4 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 1 ^ 15 := by
    calc
      _ = (𝔣 4 ^ 4 * invF 4) * (𝔣 2 ^ 4 * 𝔣 8 ^ 2 * invF 1 ^ 15) := by ring
      _ = _ := by rw [h4_mul2]; ring
  have hprod3 :
      (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) * (𝔣 2 ^ 14 * invF 1 ^ 14 * invF 4 ^ 4) =
        𝔣 2 ^ 16 * 𝔣 8 ^ 2 * invF 1 ^ 19 * invF 4 ^ 5 := by ring
  have hprod4 :
      (𝔣 4 ^ 5 * invF 1 ^ 5 * invF 8 ^ 2) * (𝔣 2 ^ 2 * 𝔣 4 ^ 4 * invF 1 ^ 10) =
        𝔣 2 ^ 2 * 𝔣 4 ^ 9 * invF 1 ^ 15 * invF 8 ^ 2 := by ring
  set A2 := 𝔣 4 ^ 5 * invF 1 ^ 5 * invF 8 ^ 2
  set B2 := 𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4
  set A4 := 𝔣 2 ^ 14 * invF 1 ^ 14 * invF 4 ^ 4
  set B4 := 𝔣 2 ^ 2 * 𝔣 4 ^ 4 * invF 1 ^ 10
  calc
    (expand 2 two_ne_zero A2 + 2 * X * expand 2 two_ne_zero B2) *
        (expand 2 two_ne_zero A4 + 4 * X * expand 2 two_ne_zero B4)
        = (expand 2 two_ne_zero (A2 * A4) + 8 * X ^ 2 * expand 2 two_ne_zero (B2 * B4)) +
            X * (2 * expand 2 two_ne_zero (B2 * A4) + 4 * expand 2 two_ne_zero (A2 * B4)) := by
            simp only [map_mul]; ring
    _ = expand 2 two_ne_zero (A2 * A4 + 8 * X * (B2 * B4)) +
          X * expand 2 two_ne_zero (2 * (B2 * A4) + 4 * (A2 * B4)) := by
          rw [hX2]
          simp only [map_add, map_mul, map_ofNat]
    _ = _ := by rw [hprod1, hprod2, hprod3, hprod4]; simp only [mul_assoc]

private lemma overcubicTripleSeries_eq_expand_mul :
    overcubicTripleSeries = expand 2 two_ne_zero (𝔣 2 ^ 3 * invF 1 ^ 3) * invF 1 ^ 6 := by
  have hu : IsUnit (𝔣 1 ^ 6 * 𝔣 2 ^ 3) :=
    ((isUnit_qEulerProduct 1 le_rfl).pow 6).mul ((isUnit_qEulerProduct 2 (by decide)).pow 3)
  have h1 : expand 2 two_ne_zero (𝔣 2 ^ 3 * invF 1 ^ 3) = 𝔣 4 ^ 3 * invF 2 ^ 3 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 2 2 two_ne_zero (by decide),
      expand_invF 2 1 two_ne_zero (by decide)]
  rw [h1]
  apply hu.mul_left_cancel
  have hmk : PowerSeries.mk overcubicTripleCount = overcubicTripleSeries := by
    ext n; simp [overcubicTripleCount]
  have hg := overcubicTripleCount_generatingFunction
  rw [hmk] at hg
  rw [hg]
  have h1' := qEulerProduct_mul_invF 1 le_rfl
  have h2' := qEulerProduct_mul_invF 2 (by decide)
  calc
    𝔣 4 ^ 3 = 𝔣 4 ^ 3 * (𝔣 1 * invF 1) ^ 6 * (𝔣 2 * invF 2) ^ 3 := by
      rw [h1', h2', one_pow, one_pow, mul_one, mul_one]
    _ = 𝔣 1 ^ 6 * 𝔣 2 ^ 3 * (𝔣 4 ^ 3 * invF 2 ^ 3 * invF 1 ^ 6) := by ring

private lemma slice_two_one_overcubicTripleSeries :
    slice 2 1 overcubicTripleSeries =
      2 * 𝔣 2 ^ 19 * 𝔣 8 ^ 2 * invF 1 ^ 22 * invF 4 ^ 5 +
        4 * 𝔣 2 ^ 5 * 𝔣 4 ^ 9 * invF 1 ^ 18 * invF 8 ^ 2 := by
  rw [overcubicTripleSeries_eq_expand_mul, slice_expand_mul two_ne_zero (by decide),
    invF_one_pow_six_dissection, slice_add, slice_expand_one two_ne_zero (by decide),
    slice_X_mul_expand two_ne_zero (by decide) (by decide)]
  simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]
  ring

private lemma slice_two_zero_overcubicTripleSeries :
    slice 2 0 overcubicTripleSeries =
      𝔣 2 ^ 17 * 𝔣 4 * invF 1 ^ 22 * invF 8 ^ 2 +
        8 * X * 𝔣 2 ^ 7 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 1 ^ 18 := by
  rw [overcubicTripleSeries_eq_expand_mul, slice_expand_mul two_ne_zero (by decide),
    invF_one_pow_six_dissection, slice_add, slice_expand_one two_ne_zero (by decide),
    slice_X_mul_expand two_ne_zero (by decide) (by decide)]
  simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, add_zero]
  ring

end OvercubicPartitionTriplesComplete

open OvercubicPartitionTriplesComplete

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **The 2-dissection of $f_1^2$.** For $k \ge 1$ let $f_k = \prod_{m \ge 1} (1 - q^{km})$, an
integer power series in $q$. Then
$$f_1^2 f_4^2 f_8 f_{16}^2 = f_2 f_8^6 - 2 q f_2 f_4^2 f_{16}^4.$$
Dividing by $f_4^2 f_8 f_{16}^2$ gives
$f_1^2 = \frac{f_2 f_8^5}{f_4^2 f_{16}^2} - 2q \frac{f_2 f_{16}^2}{f_8}$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Lemma 1, eq. (39)
(`integers-2024-A80-lem-1`). -/
public theorem f1_sq_two_dissection :
    𝔣 1 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2 =
      𝔣 2 * 𝔣 8 ^ 6 - 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4 := by
  have hres := congrArg (rescale (-1 : ℤ)) one_div_f1_sq_two_dissection
  simp only [map_add, map_mul, map_pow, map_ofNat, rescale_neg_one_X] at hres
  rw [show (2 : ℕ) = 2 * 1 by rfl, show (4 : ℕ) = 2 * 2 by rfl,
    show (8 : ℕ) = 2 * 4 by rfl, show (16 : ℕ) = 2 * 8 by rfl] at hres
  rw [rescale_neg_one_qEulerProduct_even 1 one_pos,
    rescale_neg_one_qEulerProduct_even 2 (by decide),
    rescale_neg_one_qEulerProduct_even 4 (by decide),
    rescale_neg_one_qEulerProduct_even 8 (by decide)] at hres
  norm_num1 at hres
  have hsign := rescale_neg_one_qEulerProduct_identity
  have hu : IsUnit (𝔣 2 ^ 5) := (isUnit_qEulerProduct 2 (by decide)).pow 5
  apply hu.mul_left_cancel
  linear_combination
    (𝔣 1 ^ 2 * 𝔣 4 ^ 2) * hres +
    (𝔣 8 ^ 6 - 2 * X * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) *
      (rescale (-1 : ℤ) (𝔣 1) * 𝔣 1 * 𝔣 4 + 𝔣 2 ^ 3) * hsign

/-- **The 3-dissection of $f_1^3$.** For $k \ge 1$ let $f_k = \prod_{m \ge 1} (1 - q^{km})$, an
integer power series in $q$. Then
$$
f_1^3 f_3 f_6^2 f_9^3 f_{18}^3 = f_6^3 f_9^9 + 4 q^3 f_3^3 f_{18}^9 - 3 q f_3 f_6^2 f_9^6 f_{18}^3.
$$
Dividing by $f_3 f_6^2 f_9^3 f_{18}^3$ gives
$f_1^3 = \frac{f_6 f_9^6}{f_3 f_{18}^3} + 4q^3 \frac{f_3^2 f_{18}^6}{f_6^2 f_9^3} - 3q f_9^3$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Lemma 2, eq. (41)
(merged into the record `integers-2024-A80-lem-1`). -/
public theorem f1_cube_three_dissection :
    𝔣 1 ^ 3 * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3 =
      𝔣 6 ^ 3 * 𝔣 9 ^ 9 + 4 * X ^ 3 * 𝔣 3 ^ 3 * 𝔣 18 ^ 9
        - 3 * X * 𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 6 * 𝔣 18 ^ 3 := by
  have h1 := qEulerProduct_sq_div_three_dissection
  have h2 := f1_f2_dissection
  have hu : IsUnit (𝔣 2) := isUnit_qEulerProduct 2 (by decide)
  apply hu.mul_left_cancel
  linear_combination
    (𝔣 1 * 𝔣 2 * 𝔣 3 * 𝔣 6 * 𝔣 9 ^ 2 * 𝔣 18 ^ 2) * h1 +
    (𝔣 2 * 𝔣 6 * 𝔣 9 ^ 3 - 2 * X * 𝔣 2 * 𝔣 3 * 𝔣 18 ^ 3) * h2

end

namespace OvercubicPartitionTriplesComplete

local notation "𝔣" => qEulerProduct

/-! ### Exact 2-dissections of `𝔣 1 ^ 2`, `𝔣 1 ^ 4`, `𝔣 1 ^ 6`, and 3-dissection of `𝔣 1 * 𝔣 2` -/

private lemma f1_sq_dissection_expand :
    𝔣 1 ^ 2 =
      expand 2 two_ne_zero (𝔣 1 * 𝔣 4 ^ 5 * invF 2 ^ 2 * invF 8 ^ 2) -
        2 * X * expand 2 two_ne_zero (𝔣 1 * 𝔣 8 ^ 2 * invF 4) := by
  have hu : IsUnit (𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2) :=
    (((isUnit_qEulerProduct 4 (by decide)).pow 2).mul (isUnit_qEulerProduct 8 (by decide))).mul
      ((isUnit_qEulerProduct 16 (by decide)).pow 2)
  apply hu.mul_left_cancel
  have h4 := qEulerProduct_mul_invF 4 (by decide)
  have h8 := qEulerProduct_mul_invF 8 (by decide)
  have h16 := qEulerProduct_mul_invF 16 (by decide)
  have hexp1 : expand 2 two_ne_zero (𝔣 1 * 𝔣 4 ^ 5 * invF 2 ^ 2 * invF 8 ^ 2) =
      𝔣 2 * 𝔣 8 ^ 5 * invF 4 ^ 2 * invF 16 ^ 2 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 2 1 two_ne_zero le_rfl,
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_invF 2 2 two_ne_zero (by decide),
      expand_invF 2 8 two_ne_zero (by decide)]
  have hexp2 : expand 2 two_ne_zero (𝔣 1 * 𝔣 8 ^ 2 * invF 4) =
      𝔣 2 * 𝔣 16 ^ 2 * invF 8 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 2 1 two_ne_zero le_rfl,
      expand_qEulerProduct 2 8 two_ne_zero (by decide),
      expand_invF 2 4 two_ne_zero (by decide)]
  rw [hexp1, hexp2, mul_sub]
  have hR1 : 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2 * (𝔣 2 * 𝔣 8 ^ 5 * invF 4 ^ 2 * invF 16 ^ 2) =
      𝔣 2 * 𝔣 8 ^ 6 := by
    calc
      _ = (𝔣 4 * invF 4) ^ 2 * (𝔣 16 * invF 16) ^ 2 * (𝔣 2 * 𝔣 8 ^ 6) := by ring
      _ = 𝔣 2 * 𝔣 8 ^ 6 := by rw [h4, h16]; ring
  have hR2 : 𝔣 4 ^ 2 * 𝔣 8 * 𝔣 16 ^ 2 * (2 * X * (𝔣 2 * 𝔣 16 ^ 2 * invF 8)) =
      2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4 := by
    calc
      _ = (𝔣 8 * invF 8) * (2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4) := by ring
      _ = 2 * X * 𝔣 2 * 𝔣 4 ^ 2 * 𝔣 16 ^ 4 := by rw [h8, one_mul]
  rw [hR1, hR2]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using f1_sq_two_dissection

private lemma f1_pow_four_dissection_expand :
    𝔣 1 ^ 4 =
      expand 2 two_ne_zero (𝔣 2 ^ 10 * invF 1 ^ 2 * invF 4 ^ 4) -
        4 * X * expand 2 two_ne_zero (𝔣 1 ^ 2 * 𝔣 4 ^ 4 * invF 2 ^ 2) := by
  have hu : IsUnit (𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 ^ 4) :=
    (((isUnit_qEulerProduct 2 (by decide)).pow 2).mul
      ((isUnit_qEulerProduct 4 (by decide)).pow 2)).mul
      ((isUnit_qEulerProduct 8 (by decide)).pow 4)
  apply hu.mul_left_cancel
  have h2 := qEulerProduct_mul_invF 2 (by decide)
  have h4 := qEulerProduct_mul_invF 4 (by decide)
  have h8 := qEulerProduct_mul_invF 8 (by decide)
  have hexp1 : expand 2 two_ne_zero (𝔣 2 ^ 10 * invF 1 ^ 2 * invF 4 ^ 4) =
      𝔣 4 ^ 10 * invF 2 ^ 2 * invF 8 ^ 4 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 2 2 two_ne_zero (by decide),
      expand_invF 2 1 two_ne_zero le_rfl,
      expand_invF 2 4 two_ne_zero (by decide)]
  have hexp2 : expand 2 two_ne_zero (𝔣 1 ^ 2 * 𝔣 4 ^ 4 * invF 2 ^ 2) =
      𝔣 2 ^ 2 * 𝔣 8 ^ 4 * invF 4 ^ 2 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 2 1 two_ne_zero le_rfl,
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_invF 2 2 two_ne_zero (by decide)]
  rw [hexp1, hexp2, mul_sub]
  have hR1 : 𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 ^ 4 * (𝔣 4 ^ 10 * invF 2 ^ 2 * invF 8 ^ 4) = 𝔣 4 ^ 12 := by
    calc
      _ = (𝔣 2 * invF 2) ^ 2 * (𝔣 8 * invF 8) ^ 4 * 𝔣 4 ^ 12 := by ring
      _ = 𝔣 4 ^ 12 := by rw [h2, h8, one_pow, one_pow, one_mul, one_mul]
  have hR2 : 𝔣 2 ^ 2 * 𝔣 4 ^ 2 * 𝔣 8 ^ 4 * (4 * X * (𝔣 2 ^ 2 * 𝔣 8 ^ 4 * invF 4 ^ 2)) =
      4 * X * 𝔣 2 ^ 4 * 𝔣 8 ^ 8 := by
    calc
      _ = (𝔣 4 * invF 4) ^ 2 * (4 * X * 𝔣 2 ^ 4 * 𝔣 8 ^ 8) := by ring
      _ = 4 * X * 𝔣 2 ^ 4 * 𝔣 8 ^ 8 := by rw [h4, one_pow, one_mul]
  rw [hR1, hR2]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using qEulerProduct_fourth_two_dissection

private lemma f1_pow_six_dissection :
    𝔣 1 ^ 6 =
      expand 2 two_ne_zero
          (𝔣 2 ^ 8 * 𝔣 4 * invF 1 * invF 8 ^ 2 +
            8 * X * 𝔣 1 ^ 3 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 2 ^ 2) -
        X * expand 2 two_ne_zero
          (2 * 𝔣 2 ^ 10 * 𝔣 8 ^ 2 * invF 1 * invF 4 ^ 5 +
            4 * 𝔣 1 ^ 3 * 𝔣 4 ^ 9 * invF 2 ^ 4 * invF 8 ^ 2) := by
  have h6 : 𝔣 1 ^ 6 = 𝔣 1 ^ 2 * 𝔣 1 ^ 4 := by ring
  rw [h6, f1_sq_dissection_expand, f1_pow_four_dissection_expand]
  have h1 := qEulerProduct_mul_invF 1 le_rfl
  have h2 := qEulerProduct_mul_invF 2 (by decide)
  have h4 := qEulerProduct_mul_invF 4 (by decide)
  have hX2 : (X : ℤ⟦X⟧) ^ 2 = expand 2 two_ne_zero X := by simp [expand_X]
  have hprod1 :
      (𝔣 1 * 𝔣 4 ^ 5 * invF 2 ^ 2 * invF 8 ^ 2) * (𝔣 2 ^ 10 * invF 1 ^ 2 * invF 4 ^ 4) =
        𝔣 2 ^ 8 * 𝔣 4 * invF 1 * invF 8 ^ 2 := by
    calc
      _ = (𝔣 1 * invF 1) * (𝔣 2 * invF 2) ^ 2 * (𝔣 4 * invF 4) ^ 4 *
            (𝔣 2 ^ 8 * 𝔣 4 * invF 1 * invF 8 ^ 2) := by ring
      _ = _ := by rw [h1, h2, h4]; ring
  have hprod2 :
      (𝔣 1 * 𝔣 8 ^ 2 * invF 4) * (𝔣 1 ^ 2 * 𝔣 4 ^ 4 * invF 2 ^ 2) =
        𝔣 1 ^ 3 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 2 ^ 2 := by
    calc
      _ = (𝔣 4 * invF 4) * (𝔣 1 ^ 3 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 2 ^ 2) := by ring
      _ = _ := by rw [h4, one_mul]
  have hprod3 :
      (𝔣 1 * 𝔣 8 ^ 2 * invF 4) * (𝔣 2 ^ 10 * invF 1 ^ 2 * invF 4 ^ 4) =
        𝔣 2 ^ 10 * 𝔣 8 ^ 2 * invF 1 * invF 4 ^ 5 := by
    calc
      _ = (𝔣 1 * invF 1) * (𝔣 2 ^ 10 * 𝔣 8 ^ 2 * invF 1 * invF 4 ^ 5) := by ring
      _ = _ := by rw [h1, one_mul]
  have hprod4 :
      (𝔣 1 * 𝔣 4 ^ 5 * invF 2 ^ 2 * invF 8 ^ 2) * (𝔣 1 ^ 2 * 𝔣 4 ^ 4 * invF 2 ^ 2) =
        𝔣 1 ^ 3 * 𝔣 4 ^ 9 * invF 2 ^ 4 * invF 8 ^ 2 := by ring
  set A2 := 𝔣 1 * 𝔣 4 ^ 5 * invF 2 ^ 2 * invF 8 ^ 2
  set B2 := 𝔣 1 * 𝔣 8 ^ 2 * invF 4
  set A4 := 𝔣 2 ^ 10 * invF 1 ^ 2 * invF 4 ^ 4
  set B4 := 𝔣 1 ^ 2 * 𝔣 4 ^ 4 * invF 2 ^ 2
  calc
    (expand 2 two_ne_zero A2 - 2 * X * expand 2 two_ne_zero B2) *
        (expand 2 two_ne_zero A4 - 4 * X * expand 2 two_ne_zero B4)
        = (expand 2 two_ne_zero (A2 * A4) + 8 * X ^ 2 * expand 2 two_ne_zero (B2 * B4)) -
            X * (2 * expand 2 two_ne_zero (B2 * A4) + 4 * expand 2 two_ne_zero (A2 * B4)) := by
            simp only [map_mul]; ring
    _ = expand 2 two_ne_zero (A2 * A4 + 8 * X * (B2 * B4)) -
          X * expand 2 two_ne_zero (2 * (B2 * A4) + 4 * (A2 * B4)) := by
          rw [hX2]
          simp only [map_add, map_mul, map_ofNat]
    _ = _ := by rw [hprod1, hprod2, hprod3, hprod4]; simp only [mul_assoc]

private lemma f1_f2_three_dissection_expand :
    𝔣 1 * 𝔣 2 =
      expand 3 (by decide) (𝔣 2 * 𝔣 3 ^ 4 * invF 1 * invF 6 ^ 2) -
        X * expand 3 (by decide) (𝔣 3 * 𝔣 6) -
        2 * X ^ 2 * expand 3 (by decide) (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2) := by
  have hu : IsUnit (𝔣 3 * 𝔣 6 * 𝔣 9 ^ 2 * 𝔣 18 ^ 2) :=
    (((isUnit_qEulerProduct 3 (by decide)).mul (isUnit_qEulerProduct 6 (by decide))).mul
      ((isUnit_qEulerProduct 9 (by decide)).pow 2)).mul
      ((isUnit_qEulerProduct 18 (by decide)).pow 2)
  apply hu.mul_left_cancel
  have h3 := qEulerProduct_mul_invF 3 (by decide)
  have h6 := qEulerProduct_mul_invF 6 (by decide)
  have h9 := qEulerProduct_mul_invF 9 (by decide)
  have h18 := qEulerProduct_mul_invF 18 (by decide)
  have hexp1 : expand 3 (by decide) (𝔣 2 * 𝔣 3 ^ 4 * invF 1 * invF 6 ^ 2) =
      𝔣 6 * 𝔣 9 ^ 4 * invF 3 * invF 18 ^ 2 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 3 2 (by decide) (by decide),
      expand_qEulerProduct 3 3 (by decide) (by decide),
      expand_invF 3 1 (by decide) le_rfl,
      expand_invF 3 6 (by decide) (by decide)]
  have hexp2 : expand 3 (by decide) (𝔣 3 * 𝔣 6) = 𝔣 9 * 𝔣 18 := by
    simp only [map_mul,
      expand_qEulerProduct 3 3 (by decide) (by decide),
      expand_qEulerProduct 3 6 (by decide) (by decide)]
  have hexp3 : expand 3 (by decide) (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2) =
      𝔣 3 * 𝔣 18 ^ 4 * invF 6 * invF 9 ^ 2 := by
    simp only [map_mul, map_pow,
      expand_qEulerProduct 3 1 (by decide) le_rfl,
      expand_qEulerProduct 3 6 (by decide) (by decide),
      expand_invF 3 2 (by decide) (by decide),
      expand_invF 3 3 (by decide) (by decide)]
  rw [hexp1, hexp2, hexp3, mul_sub, mul_sub]
  have hR1 : 𝔣 3 * 𝔣 6 * 𝔣 9 ^ 2 * 𝔣 18 ^ 2 * (𝔣 6 * 𝔣 9 ^ 4 * invF 3 * invF 18 ^ 2) =
      𝔣 6 ^ 2 * 𝔣 9 ^ 6 := by
    calc
      _ = (𝔣 3 * invF 3) * (𝔣 18 * invF 18) ^ 2 * (𝔣 6 ^ 2 * 𝔣 9 ^ 6) := by ring
      _ = 𝔣 6 ^ 2 * 𝔣 9 ^ 6 := by rw [h3, h18, one_pow, one_mul, one_mul]
  have hR2 : 𝔣 3 * 𝔣 6 * 𝔣 9 ^ 2 * 𝔣 18 ^ 2 * (X * (𝔣 9 * 𝔣 18)) =
      X * 𝔣 3 * 𝔣 6 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3 := by ring
  have hR3 : 𝔣 3 * 𝔣 6 * 𝔣 9 ^ 2 * 𝔣 18 ^ 2 * (2 * X ^ 2 * (𝔣 3 * 𝔣 18 ^ 4 * invF 6 * invF 9 ^ 2)) =
      2 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 18 ^ 6 := by
    calc
      _ = (𝔣 6 * invF 6) * (𝔣 9 * invF 9) ^ 2 * (2 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 18 ^ 6) := by ring
      _ = 2 * X ^ 2 * 𝔣 3 ^ 2 * 𝔣 18 ^ 6 := by rw [h6, h9, one_pow, one_mul, one_mul]
  rw [hR1, hR2, hR3]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using f1_f2_dissection

private lemma slice_three_one_f1_f2 :
    slice 3 1 (𝔣 1 * 𝔣 2) = -(𝔣 3 * 𝔣 6) := by
  rw [f1_f2_three_dissection_expand, slice_sub, slice_sub,
    slice_expand_one (by decide) (by decide),
    slice_X_mul_expand (by decide) (by decide) (by decide),
    show 2 * X ^ 2 * expand 3 (by decide) (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2) =
      (2 : ℤ⟦X⟧) * (X ^ 2 * expand 3 (by decide) (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2)) by ring,
    slice_ofNat_mul, slice_X_sq_mul_expand_three 1 (by decide)]
  simp

private lemma slice_three_two_f1_f2 :
    slice 3 2 (𝔣 1 * 𝔣 2) = -2 * (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2) := by
  rw [f1_f2_three_dissection_expand, slice_sub, slice_sub,
    slice_expand_one (by decide) (by decide),
    slice_X_mul_expand (by decide) (by decide) (by decide),
    show 2 * X ^ 2 * expand 3 (by decide) (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2) =
      (2 : ℤ⟦X⟧) * (X ^ 2 * expand 3 (by decide) (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2)) by ring,
    slice_ofNat_mul, slice_X_sq_mul_expand_three 2 (by decide)]
  simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
  ring

private lemma slice_nine_one_f1_f2 :
    slice 9 1 (𝔣 1 * 𝔣 2) = -(𝔣 1 * 𝔣 2) := by
  have h : slice 9 1 (𝔣 1 * 𝔣 2) = slice 3 0 (slice 3 1 (𝔣 1 * 𝔣 2)) := by
    rw [slice_slice]
  rw [h, slice_three_one_f1_f2, slice_neg,
    show 𝔣 3 * 𝔣 6 = expand 3 (by decide) (𝔣 1 * 𝔣 2) by
      simp only [map_mul, expand_qEulerProduct 3 1 (by decide) le_rfl,
        expand_qEulerProduct 3 2 (by decide) (by decide)],
    slice_expand_one (by decide) (by decide)]
  simp

private lemma slice_nine_four_f1_f2 :
    slice 9 4 (𝔣 1 * 𝔣 2) = 0 := by
  have h : slice 9 4 (𝔣 1 * 𝔣 2) = slice 3 1 (slice 3 1 (𝔣 1 * 𝔣 2)) := by
    rw [slice_slice]
  rw [h, slice_three_one_f1_f2, slice_neg,
    show 𝔣 3 * 𝔣 6 = expand 3 (by decide) (𝔣 1 * 𝔣 2) by
      simp only [map_mul, expand_qEulerProduct 3 1 (by decide) le_rfl,
        expand_qEulerProduct 3 2 (by decide) (by decide)],
    slice_expand_one (by decide) (by decide)]
  simp

private lemma slice_nine_seven_f1_f2 :
    slice 9 7 (𝔣 1 * 𝔣 2) = 0 := by
  have h : slice 9 7 (𝔣 1 * 𝔣 2) = slice 3 2 (slice 3 1 (𝔣 1 * 𝔣 2)) := by
    rw [slice_slice]
  rw [h, slice_three_one_f1_f2, slice_neg,
    show 𝔣 3 * 𝔣 6 = expand 3 (by decide) (𝔣 1 * 𝔣 2) by
      simp only [map_mul, expand_qEulerProduct 3 1 (by decide) le_rfl,
        expand_qEulerProduct 3 2 (by decide) (by decide)],
    slice_expand_one (by decide) (by decide)]
  simp

private lemma f1_f2_family_iter {S : (ZMod 8)⟦X⟧} {b : ℕ} {c : ZMod 8}
    (h : ∀ n, coeff (8 * b * n + b) S = c * coeff n (red 8 (𝔣 1 * 𝔣 2))) :
    ∀ α n, coeff (8 * b * 9 ^ α * n + b * 9 ^ α) S =
      (-1) ^ α * c * coeff n (red 8 (𝔣 1 * 𝔣 2)) := by
  intro α
  induction α with
  | zero =>
      intro n
      simpa using h n
  | succ α ih =>
      intro n
      have hidx : 8 * b * 9 ^ (α + 1) * n + b * 9 ^ (α + 1) =
          8 * b * 9 ^ α * (9 * n + 1) + b * 9 ^ α := by ring
      rw [hidx, ih (9 * n + 1)]
      have h9 : coeff (9 * n + 1) (red 8 (𝔣 1 * 𝔣 2)) = -coeff n (red 8 (𝔣 1 * 𝔣 2)) := by
        have hs := congrArg (coeff n) (congrArg (red 8) slice_nine_one_f1_f2)
        rw [← slice_red, coeff_slice, map_neg, map_neg] at hs
        exact hs
      rw [h9]
      ring

private lemma f1_f2_family_zero_four {S : (ZMod 8)⟦X⟧} {b : ℕ} {c : ZMod 8}
    (h : ∀ n, coeff (8 * b * n + b) S = c * coeff n (red 8 (𝔣 1 * 𝔣 2))) (α n : ℕ) :
    coeff (8 * b * 9 ^ (α + 1) * n + 33 * b * 9 ^ α) S = 0 := by
  have hidx : 8 * b * 9 ^ (α + 1) * n + 33 * b * 9 ^ α =
      8 * b * 9 ^ α * (9 * n + 4) + b * 9 ^ α := by ring
  rw [hidx, f1_f2_family_iter h α (9 * n + 4)]
  have h9 : coeff (9 * n + 4) (red 8 (𝔣 1 * 𝔣 2)) = 0 := by
    have hs := congrArg (coeff n) (congrArg (red 8) slice_nine_four_f1_f2)
    rw [← slice_red, coeff_slice, map_zero, map_zero] at hs
    exact hs
  rw [h9, mul_zero]

private lemma f1_f2_family_zero_seven {S : (ZMod 8)⟦X⟧} {b : ℕ} {c : ZMod 8}
    (h : ∀ n, coeff (8 * b * n + b) S = c * coeff n (red 8 (𝔣 1 * 𝔣 2))) (α n : ℕ) :
    coeff (8 * b * 9 ^ (α + 1) * n + 57 * b * 9 ^ α) S = 0 := by
  have hidx : 8 * b * 9 ^ (α + 1) * n + 57 * b * 9 ^ α =
      8 * b * 9 ^ α * (9 * n + 7) + b * 9 ^ α := by ring
  rw [hidx, f1_f2_family_iter h α (9 * n + 7)]
  have h9 : coeff (9 * n + 7) (red 8 (𝔣 1 * 𝔣 2)) = 0 := by
    have hs := congrArg (coeff n) (congrArg (red 8) slice_nine_seven_f1_f2)
    rw [← slice_red, coeff_slice, map_zero, map_zero] at hs
    exact hs
  rw [h9, mul_zero]

/-! ### Odd-argument congruences (Theorem 1) -/

private lemma slice_two_one_bt_mod_thirtyTwo :
    slice 2 1 (red 32 overcubicTripleSeries) =
      2 * red 32 (𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 6 * invF 4 ^ 5) +
        4 * red 32 (𝔣 4 ^ 9 * invF 1 ^ 2 * invF 2 ^ 3 * invF 8 ^ 2) := by
  rw [slice_red, slice_two_one_overcubicTripleSeries, map_add,
    show 2 * 𝔣 2 ^ 19 * 𝔣 8 ^ 2 * invF 1 ^ 22 * invF 4 ^ 5 =
      2 * (𝔣 2 ^ 19 * 𝔣 8 ^ 2 * invF 1 ^ 22 * invF 4 ^ 5) by ring,
    show 4 * 𝔣 2 ^ 5 * 𝔣 4 ^ 9 * invF 1 ^ 18 * invF 8 ^ 2 =
      4 * (𝔣 2 ^ 5 * 𝔣 4 ^ 9 * invF 1 ^ 18 * invF 8 ^ 2) by ring,
    red_ofNat_mul, red_ofNat_mul]
  have hinv16 : red 16 (invF 1) ^ 16 = red 16 (invF 2) ^ 8 :=
    red_invF_pow_eq le_rfl (by decide) (red_qEulerProduct_pow_sixteen_mod_sixteen 1 le_rfl)
  have hterm1 : red 16 (𝔣 2 ^ 19 * 𝔣 8 ^ 2 * invF 1 ^ 22 * invF 4 ^ 5) =
      red 16 (𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 6 * invF 4 ^ 5) := by
    simp only [map_mul, map_pow]
    have h2 := red_qEulerProduct_mul_invF 16 2 (by decide)
    calc
      red 16 (𝔣 2) ^ 19 * red 16 (𝔣 8) ^ 2 * red 16 (invF 1) ^ 22 * red 16 (invF 4) ^ 5
          = red 16 (invF 1) ^ 16 *
              (red 16 (𝔣 2) ^ 19 * red 16 (𝔣 8) ^ 2 * red 16 (invF 1) ^ 6 * red 16 (invF 4) ^ 5) :=
            by ring
      _ = (red 16 (𝔣 2) * red 16 (invF 2)) ^ 8 *
            (red 16 (𝔣 2) ^ 11 * red 16 (𝔣 8) ^ 2 * red 16 (invF 1) ^ 6 * red 16 (invF 4) ^ 5) := by
            rw [hinv16]; ring
      _ = _ := by rw [h2, one_pow, one_mul]
  have hinv8 : red 8 (invF 1) ^ 16 = red 8 (invF 2) ^ 8 := by
    have h := red_invF_pow_eq le_rfl (by decide) (red_qEulerProduct_pow_eight_mod_eight 1 le_rfl)
    calc
      red 8 (invF 1) ^ 16 = (red 8 (invF 1) ^ 8) ^ 2 := by ring
      _ = (red 8 (invF 2) ^ 4) ^ 2 := by rw [h]
      _ = red 8 (invF 2) ^ 8 := by ring
  have hterm2 : red 8 (𝔣 2 ^ 5 * 𝔣 4 ^ 9 * invF 1 ^ 18 * invF 8 ^ 2) =
      red 8 (𝔣 4 ^ 9 * invF 1 ^ 2 * invF 2 ^ 3 * invF 8 ^ 2) := by
    simp only [map_mul, map_pow]
    have h2 := red_qEulerProduct_mul_invF 8 2 (by decide)
    calc
      red 8 (𝔣 2) ^ 5 * red 8 (𝔣 4) ^ 9 * red 8 (invF 1) ^ 18 * red 8 (invF 8) ^ 2
          = red 8 (invF 1) ^ 16 *
              (red 8 (𝔣 2) ^ 5 * red 8 (𝔣 4) ^ 9 * red 8 (invF 1) ^ 2 * red 8 (invF 8) ^ 2) := by
            ring
      _ = (red 8 (𝔣 2) * red 8 (invF 2)) ^ 5 *
            (red 8 (𝔣 4) ^ 9 * red 8 (invF 1) ^ 2 * red 8 (invF 2) ^ 3 * red 8 (invF 8) ^ 2) := by
            rw [hinv8]; ring
      _ = _ := by rw [h2, one_pow, one_mul]
  have h1 := mul_red_eq_of_red_eq (c := 2) (d := 16) hterm1
  have h2 := mul_red_eq_of_red_eq (c := 4) (d := 8) hterm2
  simpa using congrArg₂ (· + ·) h1 h2

private lemma slice_eight_seven_bt_mod_thirtyTwo :
    slice 8 7 (red 32 overcubicTripleSeries) = 0 := by
  have h43 : slice 4 3 (red 32 overcubicTripleSeries) =
      slice 2 1 (slice 2 1 (red 32 overcubicTripleSeries)) := by
    rw [slice_slice]
  have hstep : slice 4 3 (red 32 overcubicTripleSeries) =
      12 * red 32 (𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 8 * invF 4 ^ 3) +
        8 * red 32 (𝔣 4 ^ 11 * invF 1 ^ 4 * invF 2 ^ 3 * invF 8 ^ 2) := by
    rw [h43, slice_two_one_bt_mod_thirtyTwo, slice_add, slice_ofNat_mul, slice_ofNat_mul]
    have ht1 : slice 2 1 (red 32 (𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 6 * invF 4 ^ 5)) =
        red 32 (2 * 𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 8 * invF 4 ^ 3 +
          4 * 𝔣 4 ^ 11 * invF 1 ^ 4 * invF 2 ^ 3 * invF 8 ^ 2) := by
      rw [slice_red]
      apply congrArg (red 32)
      have hexp : 𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 6 * invF 4 ^ 5 =
          expand 2 two_ne_zero (𝔣 1 ^ 11 * 𝔣 4 ^ 2 * invF 2 ^ 5) * invF 1 ^ 6 := by
        simp only [map_mul, map_pow,
          expand_qEulerProduct 2 1 two_ne_zero le_rfl,
          expand_qEulerProduct 2 4 two_ne_zero (by decide),
          expand_invF 2 2 two_ne_zero (by decide)]
        ring
      rw [hexp, slice_expand_mul two_ne_zero (by decide), invF_one_pow_six_dissection,
        slice_add, slice_expand_one two_ne_zero (by decide),
        slice_X_mul_expand two_ne_zero (by decide) (by decide)]
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]
      have h1 := qEulerProduct_mul_invF 1 le_rfl
      have h2 := qEulerProduct_mul_invF 2 (by decide)
      have h4 := qEulerProduct_mul_invF 4 (by decide)
      rw [mul_add]
      apply congrArg₂ (· + ·)
      · calc
          _ = (𝔣 1 * invF 1) ^ 11 * (𝔣 2 * invF 2) ^ 5 * (𝔣 4 * invF 4) ^ 2 *
                (2 * 𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 8 * invF 4 ^ 3) := by ring
          _ = _ := by rw [h1, h2, h4]; ring
      · calc
          _ = (𝔣 1 * invF 1) ^ 11 * (𝔣 2 * invF 2) ^ 2 *
                (4 * 𝔣 4 ^ 11 * invF 1 ^ 4 * invF 2 ^ 3 * invF 8 ^ 2) := by ring
          _ = _ := by rw [h1, h2]; ring
    have ht2 : slice 2 1 (red 32 (𝔣 4 ^ 9 * invF 1 ^ 2 * invF 2 ^ 3 * invF 8 ^ 2)) =
        red 32 (2 * 𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 8 * invF 4 ^ 3) := by
      rw [slice_red]
      apply congrArg (red 32)
      have hexp : 𝔣 4 ^ 9 * invF 1 ^ 2 * invF 2 ^ 3 * invF 8 ^ 2 =
          expand 2 two_ne_zero (𝔣 2 ^ 9 * invF 1 ^ 3 * invF 4 ^ 2) * invF 1 ^ 2 := by
        simp only [map_mul, map_pow,
          expand_qEulerProduct 2 2 two_ne_zero (by decide),
          expand_invF 2 1 two_ne_zero le_rfl,
          expand_invF 2 4 two_ne_zero (by decide)]
        ring
      rw [hexp, slice_expand_mul two_ne_zero (by decide), invF_one_sq_dissection,
        slice_add, slice_expand_one two_ne_zero (by decide),
        show 2 * X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) =
          (2 : ℤ⟦X⟧) * (X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4)) by
          ring,
        slice_ofNat_mul, slice_X_mul_expand two_ne_zero (by decide) (by decide)]
      simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]
      ring
    rw [ht1, ht2, map_add]
    simp only [show 2 * 𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 8 * invF 4 ^ 3 =
        2 * (𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 8 * invF 4 ^ 3) by ring,
      show 4 * 𝔣 4 ^ 11 * invF 1 ^ 4 * invF 2 ^ 3 * invF 8 ^ 2 =
        4 * (𝔣 4 ^ 11 * invF 1 ^ 4 * invF 2 ^ 3 * invF 8 ^ 2) by ring,
      map_mul, map_ofNat]
    ring
  have hred1 : red 8 (𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 8 * invF 4 ^ 3) =
      red 8 (𝔣 2 ^ 7 * 𝔣 8 ^ 2 * invF 4 ^ 3) := by
    have hinv8 := red_invF_pow_eq le_rfl (by decide)
      (red_qEulerProduct_pow_eight_mod_eight 1 le_rfl)
    have h2 := red_qEulerProduct_mul_invF 8 2 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 8 (𝔣 2) ^ 11 * red 8 (𝔣 8) ^ 2 * red 8 (invF 1) ^ 8 * red 8 (invF 4) ^ 3
          = (red 8 (𝔣 2) * red 8 (invF 2)) ^ 4 *
              (red 8 (𝔣 2) ^ 7 * red 8 (𝔣 8) ^ 2 * red 8 (invF 4) ^ 3) := by rw [hinv8]; ring
      _ = _ := by rw [h2, one_pow, one_mul]
  have hred2 : red 4 (𝔣 4 ^ 11 * invF 1 ^ 4 * invF 2 ^ 3 * invF 8 ^ 2) =
      red 4 (𝔣 4 ^ 11 * invF 2 ^ 5 * invF 8 ^ 2) := by
    have hinv4 := red_invF_pow_eq le_rfl (by decide)
      (red_qEulerProduct_pow_four_mod_four 1 le_rfl)
    simp only [map_mul, map_pow]
    rw [hinv4]; ring
  have hm1 := congrArg (3 * ·) (mul_red_eq_of_red_eq (c := 4) (d := 8) hred1)
  have hm2 := mul_red_eq_of_red_eq (c := 8) (d := 4) hred2
  have h43_even : slice 4 3 (red 32 overcubicTripleSeries) =
      expand 2 two_ne_zero (red 32 (12 * 𝔣 1 ^ 7 * 𝔣 4 ^ 2 * invF 2 ^ 3 +
        8 * 𝔣 2 ^ 11 * invF 1 ^ 5 * invF 4 ^ 2)) := by
    rw [hstep]
    have h12 : (12 : (ZMod 32)⟦X⟧) * red 32 (𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 8 * invF 4 ^ 3) =
        12 * red 32 (𝔣 2 ^ 7 * 𝔣 8 ^ 2 * invF 4 ^ 3) := by
      simp only [Nat.reduceMul, Nat.cast_ofNat] at hm1
      calc
        _ = 3 * (4 * red 32 (𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 8 * invF 4 ^ 3)) := by ring
        _ = 3 * (4 * red 32 (𝔣 2 ^ 7 * 𝔣 8 ^ 2 * invF 4 ^ 3)) := hm1
        _ = _ := by ring
    have h8' : (8 : (ZMod 32)⟦X⟧) * red 32 (𝔣 4 ^ 11 * invF 1 ^ 4 * invF 2 ^ 3 * invF 8 ^ 2) =
        8 * red 32 (𝔣 4 ^ 11 * invF 2 ^ 5 * invF 8 ^ 2) := by
      simpa using hm2
    rw [h12, h8', ← red_expand]
    simp only [map_add, map_mul, map_pow, map_ofNat,
      expand_qEulerProduct 2 1 two_ne_zero le_rfl,
      expand_qEulerProduct 2 2 two_ne_zero (by decide),
      expand_qEulerProduct 2 4 two_ne_zero (by decide),
      expand_invF 2 1 two_ne_zero le_rfl,
      expand_invF 2 2 two_ne_zero (by decide),
      expand_invF 2 4 two_ne_zero (by decide)]
    ring
  have h87 : slice 8 7 (red 32 overcubicTripleSeries) =
      slice 2 1 (slice 4 3 (red 32 overcubicTripleSeries)) := by
    rw [slice_slice]
  rw [h87, h43_even, slice_expand_one two_ne_zero (by decide)]
  simp

private lemma slice_four_one_bt_mod_eight :
    slice 4 1 (red 8 overcubicTripleSeries) =
      expand 2 two_ne_zero (6 * red 8 (𝔣 1 * 𝔣 2)) := by
  have h21 : slice 2 1 (red 8 overcubicTripleSeries) =
      2 * red 8 (𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2) + 4 * red 8 (𝔣 4 ^ 3) := by
    have h32 := congrArg (map (ZMod.castHom (by decide : 8 ∣ 32) (ZMod 8)))
      slice_two_one_bt_mod_thirtyTwo
    simp only [← slice_map, map_add, map_mul, map_ofNat, red_castHom] at h32
    rw [h32]
    have h4_1 : red 4 (𝔣 2 ^ 11 * 𝔣 8 ^ 2 * invF 1 ^ 6 * invF 4 ^ 5) =
        red 4 (𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2) := by
      have hf1 := red_invF_pow_eq le_rfl (by decide)
        (red_qEulerProduct_pow_four_mod_four 1 le_rfl)
      have hf2 := red_qEulerProduct_pow_four_mod_four 2 (by decide)
      have hf4 := red_qEulerProduct_pow_four_mod_four 4 (by decide)
      have h2 := red_qEulerProduct_mul_invF 4 2 (by decide)
      have h4 := red_qEulerProduct_mul_invF 4 4 (by decide)
      simp only [map_mul, map_pow]
      calc
        red 4 (𝔣 2) ^ 11 * red 4 (𝔣 8) ^ 2 * red 4 (invF 1) ^ 6 * red 4 (invF 4) ^ 5
            = (red 4 (𝔣 2) ^ 4) ^ 2 * red 4 (𝔣 2) ^ 3 * (red 4 (𝔣 8) ^ 2) *
                (red 4 (invF 1) ^ 4) * red 4 (invF 1) ^ 2 * red 4 (invF 4) ^ 5 := by ring
        _ = (red 4 (𝔣 4) ^ 2) ^ 2 * red 4 (𝔣 2) ^ 3 * (red 4 (𝔣 4) ^ 4) *
              (red 4 (invF 2) ^ 2) * red 4 (invF 1) ^ 2 * red 4 (invF 4) ^ 5 := by
              rw [hf2, ← hf4, hf1]
        _ = (red 4 (𝔣 2) * red 4 (invF 2)) ^ 2 * (red 4 (𝔣 4) * red 4 (invF 4)) ^ 5 *
              (red 4 (𝔣 2) * red 4 (𝔣 4) ^ 3 * red 4 (invF 1) ^ 2) := by ring
        _ = _ := by rw [h2, h4]; ring
    have h2_1 : red 2 (𝔣 4 ^ 9 * invF 1 ^ 2 * invF 2 ^ 3 * invF 8 ^ 2) = red 2 (𝔣 4 ^ 3) := by
      have hf1 := red_invF_pow_two_mod_two 1 le_rfl
      have hf2 := red_invF_pow_two_mod_two 2 (by decide)
      have hf4 := red_qEulerProduct_pow_two_mod_two 4 (by decide)
      have h4 := red_qEulerProduct_mul_invF 2 4 (by decide)
      have h8 := red_qEulerProduct_mul_invF 2 8 (by decide)
      simp only [map_mul, map_pow]
      calc
        red 2 (𝔣 4) ^ 9 * red 2 (invF 1) ^ 2 * red 2 (invF 2) ^ 3 * red 2 (invF 8) ^ 2
            = red 2 (𝔣 4) ^ 9 * (red 2 (invF 2) ^ 2) ^ 2 * red 2 (invF 8) ^ 2 := by
              rw [hf1]; ring
        _ = red 2 (𝔣 4) ^ 9 * (red 2 (invF 4) ^ 2) * red 2 (invF 8) ^ 2 := by rw [hf2]
        _ = (red 2 (𝔣 4) * red 2 (invF 4)) ^ 2 * (red 2 (𝔣 4) ^ 2) ^ 2 * red 2 (𝔣 4) ^ 3 *
              red 2 (invF 8) ^ 2 := by ring
        _ = (red 2 (𝔣 8) * red 2 (invF 8)) ^ 2 * red 2 (𝔣 4) ^ 3 := by rw [h4, hf4]; ring
        _ = _ := by rw [h8]; ring
    have hm1 := mul_red_eq_of_red_eq (c := 2) (d := 4) h4_1
    have hm2 := mul_red_eq_of_red_eq (c := 4) (d := 2) h2_1
    simpa using congrArg₂ (· + ·) hm1 hm2
  have h41 : slice 4 1 (red 8 overcubicTripleSeries) =
      slice 2 0 (slice 2 1 (red 8 overcubicTripleSeries)) := by
    rw [slice_slice]
  rw [h41, h21, slice_add, slice_ofNat_mul, slice_ofNat_mul]
  have hs1 : slice 2 0 (red 8 (𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2)) =
      red 8 (𝔣 2 ^ 3 * 𝔣 4 ^ 5 * invF 1 ^ 4 * invF 8 ^ 2) := by
    rw [slice_red]
    apply congrArg (red 8)
    have hexp : 𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2 =
        expand 2 two_ne_zero (𝔣 1 * 𝔣 2 ^ 3) * invF 1 ^ 2 := by
      simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_qEulerProduct 2 2 two_ne_zero (by decide)]
    rw [hexp, slice_expand_mul two_ne_zero (by decide), invF_one_sq_dissection,
      slice_add, slice_expand_one two_ne_zero (by decide),
      show 2 * X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) =
        (2 : ℤ⟦X⟧) * (X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4)) by ring,
      slice_ofNat_mul, slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, mul_zero, add_zero]
    have h1 := qEulerProduct_mul_invF 1 le_rfl
    calc
      _ = (𝔣 1 * invF 1) * (𝔣 2 ^ 3 * 𝔣 4 ^ 5 * invF 1 ^ 4 * invF 8 ^ 2) := by ring
      _ = _ := by rw [h1, one_mul]
  have hs2 : slice 2 0 (red 8 (𝔣 4 ^ 3)) = red 8 (𝔣 2 ^ 3) := by
    rw [slice_red]
    apply congrArg (red 8)
    rw [show 𝔣 4 ^ 3 = expand 2 two_ne_zero (𝔣 2 ^ 3) by
      simp only [map_pow, expand_qEulerProduct 2 2 two_ne_zero (by decide)],
      slice_expand_one two_ne_zero (by decide)]
    simp
  rw [hs1, hs2]
  have hr1 : red 4 (𝔣 2 ^ 3 * 𝔣 4 ^ 5 * invF 1 ^ 4 * invF 8 ^ 2) = red 4 (𝔣 2 * 𝔣 4) := by
    have hf1 := red_invF_pow_eq le_rfl (by decide) (red_qEulerProduct_pow_four_mod_four 1 le_rfl)
    have hf4 := red_invF_pow_eq (by decide) (by decide)
      (red_qEulerProduct_pow_four_mod_four 4 (by decide))
    have h2 := red_qEulerProduct_mul_invF 4 2 (by decide)
    have h4 := red_qEulerProduct_mul_invF 4 4 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 4 (𝔣 2) ^ 3 * red 4 (𝔣 4) ^ 5 * red 4 (invF 1) ^ 4 * red 4 (invF 8) ^ 2
          = red 4 (𝔣 2) ^ 3 * red 4 (𝔣 4) ^ 5 * red 4 (invF 2) ^ 2 * red 4 (invF 4) ^ 4 := by
            rw [hf1, ← hf4]
      _ = (red 4 (𝔣 2) * red 4 (invF 2)) ^ 2 * (red 4 (𝔣 4) * red 4 (invF 4)) ^ 4 *
            (red 4 (𝔣 2) * red 4 (𝔣 4)) := by ring
      _ = _ := by rw [h2, h4]; ring
  have hr2 : red 2 (𝔣 2 ^ 3) = red 2 (𝔣 2 * 𝔣 4) := by
    have hf2 := red_qEulerProduct_pow_two_mod_two 2 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 2 (𝔣 2) ^ 3 = red 2 (𝔣 2) * red 2 (𝔣 2) ^ 2 := by ring
      _ = red 2 (𝔣 2) * red 2 (𝔣 4) := by rw [hf2]
  have hm1 := mul_red_eq_of_red_eq (c := 2) (d := 4) hr1
  have hm2 := mul_red_eq_of_red_eq (c := 4) (d := 2) hr2
  have hsum : (2 : (ZMod 8)⟦X⟧) * red 8 (𝔣 2 ^ 3 * 𝔣 4 ^ 5 * invF 1 ^ 4 * invF 8 ^ 2) +
      4 * red 8 (𝔣 2 ^ 3) = 6 * red 8 (𝔣 2 * 𝔣 4) := by
    have hadd := congrArg₂ (· + ·) hm1 hm2
    simp only [Nat.reduceMul, Nat.cast_ofNat] at hadd
    rw [hadd]; ring
  rw [hsum, show 𝔣 2 * 𝔣 4 = expand 2 two_ne_zero (𝔣 1 * 𝔣 2) by
      simp only [map_mul, expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_qEulerProduct 2 2 two_ne_zero (by decide)],
    red_expand]
  rw [map_mul (expand 2 two_ne_zero), map_ofNat]

private lemma coeff_eight_mul_add_one_bt_mod_eight (n : ℕ) :
    coeff (8 * n + 1) (red 8 overcubicTripleSeries) = 6 * coeff n (red 8 (𝔣 1 * 𝔣 2)) := by
  have h : slice 8 1 (red 8 overcubicTripleSeries) = 6 * red 8 (𝔣 1 * 𝔣 2) := by
    have hs : slice 8 1 (red 8 overcubicTripleSeries) =
        slice 2 0 (slice 4 1 (red 8 overcubicTripleSeries)) := by
      rw [slice_slice]
    rw [hs, slice_four_one_bt_mod_eight, slice_expand_one two_ne_zero (by decide)]
    simp
  have hn := congrArg (coeff n) h
  simpa using hn

/-! ### Even-argument dissections modulo 16 and 8 (Theorems 4, 5, 6, 8) -/

private lemma slice_two_zero_bt_mod_sixteen :
    slice 2 0 (red 16 overcubicTripleSeries) =
      red 16 (𝔣 2 ^ 9 * 𝔣 4 * invF 1 ^ 6 * invF 8 ^ 2) + 8 * X * red 16 (𝔣 8 ^ 3) := by
  rw [slice_red, slice_two_zero_overcubicTripleSeries, map_add,
    show 8 * X * 𝔣 2 ^ 7 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 1 ^ 18 =
      8 * (X * (𝔣 2 ^ 7 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 1 ^ 18)) by ring,
    red_ofNat_mul]
  have ht1 : red 16 (𝔣 2 ^ 17 * 𝔣 4 * invF 1 ^ 22 * invF 8 ^ 2) =
      red 16 (𝔣 2 ^ 9 * 𝔣 4 * invF 1 ^ 6 * invF 8 ^ 2) := by
    have hinv16 := red_invF_pow_eq le_rfl (by decide)
      (red_qEulerProduct_pow_sixteen_mod_sixteen 1 le_rfl)
    have h2 := red_qEulerProduct_mul_invF 16 2 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 16 (𝔣 2) ^ 17 * red 16 (𝔣 4) * red 16 (invF 1) ^ 22 * red 16 (invF 8) ^ 2
          = red 16 (invF 1) ^ 16 *
              (red 16 (𝔣 2) ^ 17 * red 16 (𝔣 4) * red 16 (invF 1) ^ 6 * red 16 (invF 8) ^ 2) := by
            ring
      _ = (red 16 (𝔣 2) * red 16 (invF 2)) ^ 8 *
            (red 16 (𝔣 2) ^ 9 * red 16 (𝔣 4) * red 16 (invF 1) ^ 6 * red 16 (invF 8) ^ 2) := by
            rw [hinv16]; ring
      _ = _ := by rw [h2, one_pow, one_mul]
  have ht2 : red 2 (X * (𝔣 2 ^ 7 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 1 ^ 18)) = red 2 (X * 𝔣 8 ^ 3) := by
    have hf1 := red_invF_pow_two_mod_two 1 le_rfl
    have hf2 := red_invF_pow_two_mod_two 2 (by decide)
    have hf4 := red_qEulerProduct_pow_two_mod_two 4 (by decide)
    have h2 := red_qEulerProduct_mul_invF 2 2 (by decide)
    have h4 := red_qEulerProduct_mul_invF 2 4 (by decide)
    simp only [map_mul, map_pow]
    congr 1
    calc
      red 2 (𝔣 2) ^ 7 * red 2 (𝔣 4) ^ 3 * red 2 (𝔣 8) ^ 2 * red 2 (invF 1) ^ 18
          = red 2 (𝔣 2) ^ 7 * red 2 (𝔣 4) ^ 3 * red 2 (𝔣 8) ^ 2 * (red 2 (invF 1) ^ 2) ^ 9 := by
            ring
      _ = (red 2 (𝔣 2) * red 2 (invF 2)) ^ 7 * red 2 (invF 2) ^ 2 * red 2 (𝔣 4) ^ 3 *
            red 2 (𝔣 8) ^ 2 := by rw [hf1]; ring
      _ = (red 2 (𝔣 4) * red 2 (invF 4)) * (red 2 (𝔣 4) ^ 2) * red 2 (𝔣 8) ^ 2 := by
            rw [h2, hf2]; ring
      _ = red 2 (𝔣 8) ^ 3 := by rw [h4, hf4]; ring
  have hm2 := mul_red_eq_of_red_eq (c := 8) (d := 2) ht2
  simp only [Nat.reduceMul, Nat.cast_ofNat] at hm2
  rw [ht1, hm2, red_X_mul]
  ring

private lemma slice_four_two_bt_mod_sixteen :
    slice 4 2 (red 16 overcubicTripleSeries) =
      2 * red 16 (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 2 * invF 4 ^ 3) +
        4 * red 16 (𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2) + 8 * red 16 (𝔣 4 ^ 3) := by
  have h42 : slice 4 2 (red 16 overcubicTripleSeries) =
      slice 2 1 (slice 2 0 (red 16 overcubicTripleSeries)) := by
    rw [slice_slice]
  rw [h42, slice_two_zero_bt_mod_sixteen, slice_add]
  have hs1 : slice 2 1 (red 16 (𝔣 2 ^ 9 * 𝔣 4 * invF 1 ^ 6 * invF 8 ^ 2)) =
      2 * red 16 (𝔣 2 ^ 17 * 𝔣 8 ^ 2 * invF 1 ^ 10 * invF 4 ^ 7) +
        4 * red 16 (𝔣 2 ^ 3 * 𝔣 4 ^ 7 * invF 1 ^ 6 * invF 8 ^ 2) := by
    rw [slice_red]
    have hexp : 𝔣 2 ^ 9 * 𝔣 4 * invF 1 ^ 6 * invF 8 ^ 2 =
        expand 2 two_ne_zero (𝔣 1 ^ 9 * 𝔣 2 * invF 4 ^ 2) * invF 1 ^ 6 := by
      simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_qEulerProduct 2 2 two_ne_zero (by decide),
        expand_invF 2 4 two_ne_zero (by decide)]
      ring
    rw [hexp, slice_expand_mul two_ne_zero (by decide)]
    nth_rw 1 [invF_one_pow_six_dissection]
    rw [slice_add, slice_expand_one two_ne_zero (by decide),
      slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]
    have h1 := qEulerProduct_mul_invF 1 le_rfl
    have h4 := qEulerProduct_mul_invF 4 (by decide)
    have hmul : (𝔣 1 ^ 9 * 𝔣 2 * invF 4 ^ 2) *
        (2 * 𝔣 2 ^ 16 * 𝔣 8 ^ 2 * invF 1 ^ 19 * invF 4 ^ 5 +
          4 * 𝔣 2 ^ 2 * 𝔣 4 ^ 9 * invF 1 ^ 15 * invF 8 ^ 2) =
        2 * (𝔣 2 ^ 17 * 𝔣 8 ^ 2 * invF 1 ^ 10 * invF 4 ^ 7) +
          4 * (𝔣 2 ^ 3 * 𝔣 4 ^ 7 * invF 1 ^ 6 * invF 8 ^ 2) := by
      rw [mul_add]
      apply congrArg₂ (· + ·)
      · calc
          _ = (𝔣 1 * invF 1) ^ 9 * (2 * (𝔣 2 ^ 17 * 𝔣 8 ^ 2 * invF 1 ^ 10 * invF 4 ^ 7)) := by
                ring
          _ = _ := by rw [h1, one_pow, one_mul]
      · calc
          _ = (𝔣 1 * invF 1) ^ 9 * (𝔣 4 * invF 4) ^ 2 *
                (4 * (𝔣 2 ^ 3 * 𝔣 4 ^ 7 * invF 1 ^ 6 * invF 8 ^ 2)) := by ring
          _ = _ := by rw [h1, h4]; ring
    rw [hmul, map_add, red_ofNat_mul, red_ofNat_mul]
  have hs2 : slice 2 1 (8 * X * red 16 (𝔣 8 ^ 3)) = 8 * red 16 (𝔣 4 ^ 3) := by
    rw [show (8 : (ZMod 16)⟦X⟧) * X * red 16 (𝔣 8 ^ 3) =
        (8 : (ZMod 16)⟦X⟧) * (X * expand 2 two_ne_zero (red 16 (𝔣 4 ^ 3))) by
      rw [red_expand_qEulerProduct_pow 16 2 4 3 two_ne_zero (by decide)]; ring,
      slice_ofNat_mul, slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp
  rw [hs1, hs2]
  have hr1 : red 8 (𝔣 2 ^ 17 * 𝔣 8 ^ 2 * invF 1 ^ 10 * invF 4 ^ 7) =
      red 8 (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 2 * invF 4 ^ 3) := by
    have hf1 := red_invF_pow_eq le_rfl (by decide)
      (red_qEulerProduct_pow_eight_mod_eight 1 le_rfl)
    have hf2 := red_qEulerProduct_pow_eight_mod_eight 2 (by decide)
    have h2 := red_qEulerProduct_mul_invF 8 2 (by decide)
    have h4 := red_qEulerProduct_mul_invF 8 4 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 8 (𝔣 2) ^ 17 * red 8 (𝔣 8) ^ 2 * red 8 (invF 1) ^ 10 * red 8 (invF 4) ^ 7
          = red 8 (𝔣 2) ^ 8 * red 8 (𝔣 2) ^ 9 * red 8 (𝔣 8) ^ 2 * red 8 (invF 1) ^ 8 *
              red 8 (invF 1) ^ 2 * red 8 (invF 4) ^ 7 := by ring
      _ = red 8 (𝔣 4) ^ 4 * red 8 (𝔣 2) ^ 9 * red 8 (𝔣 8) ^ 2 * red 8 (invF 2) ^ 4 *
            red 8 (invF 1) ^ 2 * red 8 (invF 4) ^ 7 := by rw [hf2, hf1]
      _ = (red 8 (𝔣 2) * red 8 (invF 2)) ^ 4 * (red 8 (𝔣 4) * red 8 (invF 4)) ^ 4 *
            (red 8 (𝔣 2) ^ 5 * red 8 (𝔣 8) ^ 2 * red 8 (invF 1) ^ 2 * red 8 (invF 4) ^ 3) := by
            ring
      _ = _ := by rw [h2, h4]; ring
  have hr2 : red 4 (𝔣 2 ^ 3 * 𝔣 4 ^ 7 * invF 1 ^ 6 * invF 8 ^ 2) =
      red 4 (𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2) := by
    have hf1 := red_invF_pow_eq le_rfl (by decide)
      (red_qEulerProduct_pow_four_mod_four 1 le_rfl)
    have hf4 := red_invF_pow_eq (by decide) (by decide)
      (red_qEulerProduct_pow_four_mod_four 4 (by decide))
    have h2 := red_qEulerProduct_mul_invF 4 2 (by decide)
    have h4 := red_qEulerProduct_mul_invF 4 4 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 4 (𝔣 2) ^ 3 * red 4 (𝔣 4) ^ 7 * red 4 (invF 1) ^ 6 * red 4 (invF 8) ^ 2
          = red 4 (𝔣 2) ^ 3 * red 4 (𝔣 4) ^ 7 * (red 4 (invF 1) ^ 4) * red 4 (invF 1) ^ 2 *
              red 4 (invF 8) ^ 2 := by ring
      _ = red 4 (𝔣 2) ^ 3 * red 4 (𝔣 4) ^ 7 * red 4 (invF 2) ^ 2 * red 4 (invF 1) ^ 2 *
            red 4 (invF 4) ^ 4 := by rw [hf1, ← hf4]
      _ = (red 4 (𝔣 2) * red 4 (invF 2)) ^ 2 * (red 4 (𝔣 4) * red 4 (invF 4)) ^ 4 *
            (red 4 (𝔣 2) * red 4 (𝔣 4) ^ 3 * red 4 (invF 1) ^ 2) := by ring
      _ = _ := by rw [h2, h4]; ring
  have hm1 := mul_red_eq_of_red_eq (c := 2) (d := 8) hr1
  have hm2 := mul_red_eq_of_red_eq (c := 4) (d := 4) hr2
  simp only [Nat.reduceMul, Nat.cast_ofNat] at hm1 hm2
  rw [hm1, hm2]

private lemma slice_eight_six_bt_mod_sixteen :
    slice 8 6 (red 16 overcubicTripleSeries) =
      expand 2 two_ne_zero
        (4 * red 16 (𝔣 2 * 𝔣 4 ^ 2 * invF 1) + 8 * red 16 (𝔣 1 ^ 3 * 𝔣 4 ^ 2 * invF 2)) := by
  have h86 : slice 8 6 (red 16 overcubicTripleSeries) =
      slice 2 1 (slice 4 2 (red 16 overcubicTripleSeries)) := by
    rw [slice_slice]
  rw [h86, slice_four_two_bt_mod_sixteen, slice_add, slice_add,
    slice_ofNat_mul, slice_ofNat_mul, slice_ofNat_mul]
  have hs1 : slice 2 1 (red 16 (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 2 * invF 4 ^ 3)) =
      2 * red 16 (𝔣 4 * 𝔣 8 ^ 2 * invF 2) := by
    rw [slice_red]
    have hexp : 𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 2 * invF 4 ^ 3 =
        expand 2 two_ne_zero (𝔣 1 ^ 5 * 𝔣 4 ^ 2 * invF 2 ^ 3) * invF 1 ^ 2 := by
      simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_qEulerProduct 2 4 two_ne_zero (by decide),
        expand_invF 2 2 two_ne_zero (by decide)]
      ring
    rw [hexp, slice_expand_mul two_ne_zero (by decide), invF_one_sq_dissection,
      slice_add, slice_expand_one two_ne_zero (by decide),
      show 2 * X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) =
        (2 : ℤ⟦X⟧) * (X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4)) by ring,
      slice_ofNat_mul, slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]
    have h1 := qEulerProduct_mul_invF 1 le_rfl
    have h2 := qEulerProduct_mul_invF 2 (by decide)
    have h4 := qEulerProduct_mul_invF 4 (by decide)
    have hmul : (𝔣 1 ^ 5 * 𝔣 4 ^ 2 * invF 2 ^ 3) *
        (2 * (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4)) = 2 * (𝔣 4 * 𝔣 8 ^ 2 * invF 2) := by
      calc
        _ = (𝔣 1 * invF 1) ^ 5 * (𝔣 2 * invF 2) ^ 2 * (𝔣 4 * invF 4) *
              (2 * (𝔣 4 * 𝔣 8 ^ 2 * invF 2)) := by ring
        _ = _ := by rw [h1, h2, h4]; ring
    rw [hmul, map_mul, map_ofNat]
  have hs2 : slice 2 1 (red 16 (𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2)) =
      2 * red 16 (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 4 * invF 4) := by
    rw [slice_red]
    have hexp : 𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2 =
        expand 2 two_ne_zero (𝔣 1 * 𝔣 2 ^ 3) * invF 1 ^ 2 := by
      simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_qEulerProduct 2 2 two_ne_zero (by decide)]
    rw [hexp, slice_expand_mul two_ne_zero (by decide), invF_one_sq_dissection,
      slice_add, slice_expand_one two_ne_zero (by decide),
      show 2 * X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) =
        (2 : ℤ⟦X⟧) * (X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4)) by ring,
      slice_ofNat_mul, slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]
    have h1 := qEulerProduct_mul_invF 1 le_rfl
    have hmul : (𝔣 1 * 𝔣 2 ^ 3) * (2 * (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4)) =
        2 * (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 4 * invF 4) := by
      calc
        _ = (𝔣 1 * invF 1) * (2 * (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 4 * invF 4)) := by ring
        _ = _ := by rw [h1, one_mul]
    rw [hmul, map_mul, map_ofNat]
  have hs3 : slice 2 1 (red 16 (𝔣 4 ^ 3)) = 0 := by
    rw [← red_expand_qEulerProduct_pow 16 2 2 3 two_ne_zero (by decide),
      slice_expand_one two_ne_zero (by decide)]
    simp
  rw [hs1, hs2, hs3, mul_zero, add_zero]
  have hr2 : red 2 (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 4 * invF 4) =
      red 2 (𝔣 2 ^ 3 * 𝔣 8 ^ 2 * invF 4) := by
    have hf1 := red_invF_pow_two_mod_two 1 le_rfl
    have h2 := red_qEulerProduct_mul_invF 2 2 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 2 (𝔣 2) ^ 5 * red 2 (𝔣 8) ^ 2 * red 2 (invF 1) ^ 4 * red 2 (invF 4)
          = red 2 (𝔣 2) ^ 5 * red 2 (𝔣 8) ^ 2 * (red 2 (invF 1) ^ 2) ^ 2 * red 2 (invF 4) := by
            ring
      _ = (red 2 (𝔣 2) * red 2 (invF 2)) ^ 2 *
            (red 2 (𝔣 2) ^ 3 * red 2 (𝔣 8) ^ 2 * red 2 (invF 4)) := by
            rw [hf1]; ring
      _ = _ := by rw [h2]; ring
  have hm2 := mul_red_eq_of_red_eq (c := 8) (d := 2) hr2
  simp only [Nat.reduceMul, Nat.cast_ofNat] at hm2
  rw [show (2 : (ZMod 16)⟦X⟧) * (2 * red 16 (𝔣 4 * 𝔣 8 ^ 2 * invF 2)) +
      4 * (2 * red 16 (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 4 * invF 4)) =
      4 * red 16 (𝔣 4 * 𝔣 8 ^ 2 * invF 2) +
        8 * red 16 (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 4 * invF 4) by ring, hm2]
  simp only [map_add, map_mul, map_ofNat, ← red_expand, map_pow,
    expand_qEulerProduct 2 1 two_ne_zero le_rfl,
    expand_qEulerProduct 2 2 two_ne_zero (by decide),
    expand_qEulerProduct 2 4 two_ne_zero (by decide),
    expand_invF 2 1 two_ne_zero le_rfl,
    expand_invF 2 2 two_ne_zero (by decide)]

private lemma slice_sixteen_six_bt_mod_eight :
    slice 16 6 (red 8 overcubicTripleSeries) = 4 * red 8 (𝔣 1 ^ 9) := by
  have h16 : slice 16 6 (red 16 overcubicTripleSeries) =
      slice 2 0 (slice 8 6 (red 16 overcubicTripleSeries)) := by
    rw [slice_slice]
  rw [slice_eight_six_bt_mod_sixteen, slice_expand_one two_ne_zero (by decide)] at h16
  simp only [↓reduceIte] at h16
  have h8 := congrArg (map (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8))) h16
  rw [← slice_map, red_castHom, map_add, map_castHom_ofNat_mul, map_castHom_ofNat_mul,
    red_castHom, red_castHom] at h8
  have h8z : (8 : (ZMod 8)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 8)) (show (8 : ZMod 8) = 0 by decide)
  rw [h8z, zero_mul, add_zero] at h8
  rw [h8]
  have hr2 : red 2 (𝔣 2 * 𝔣 4 ^ 2 * invF 1) = red 2 (𝔣 1 ^ 9) := by
    have hf1 := red_qEulerProduct_pow_two_mod_two 1 le_rfl
    have hf2 := red_qEulerProduct_pow_two_mod_two 2 (by decide)
    have h1 := red_qEulerProduct_mul_invF 2 1 le_rfl
    simp only [map_mul, map_pow]
    calc
      red 2 (𝔣 2) * red 2 (𝔣 4) ^ 2 * red 2 (invF 1)
          = red 2 (𝔣 1) ^ 2 * (red 2 (𝔣 1) ^ 4) ^ 2 * red 2 (invF 1) := by
            rw [← hf2, ← hf1]; ring
      _ = (red 2 (𝔣 1) * red 2 (invF 1)) * red 2 (𝔣 1) ^ 9 := by ring
      _ = _ := by rw [h1, one_mul]
  simpa using mul_red_eq_of_red_eq (c := 4) (d := 2) hr2

private lemma slice_eight_two_bt_mod_sixteen :
    slice 8 2 (red 16 overcubicTripleSeries) =
      expand 2 two_ne_zero
        (2 * red 16 (𝔣 2 ^ 7 * invF 1 ^ 3 * invF 4 ^ 2) +
          4 * red 16 (𝔣 1 * 𝔣 2 ^ 5 * invF 4 ^ 2) + 8 * red 16 (𝔣 1 ^ 3)) := by
  have h82 : slice 8 2 (red 16 overcubicTripleSeries) =
      slice 2 0 (slice 4 2 (red 16 overcubicTripleSeries)) := by
    rw [slice_slice]
  rw [h82, slice_four_two_bt_mod_sixteen, slice_add, slice_add,
    slice_ofNat_mul, slice_ofNat_mul, slice_ofNat_mul]
  have hs1 : slice 2 0 (red 16 (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 2 * invF 4 ^ 3)) =
      red 16 (𝔣 4 ^ 7 * invF 2 ^ 3 * invF 8 ^ 2) := by
    rw [slice_red]
    apply congrArg (red 16)
    have hexp : 𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 2 * invF 4 ^ 3 =
        expand 2 two_ne_zero (𝔣 1 ^ 5 * 𝔣 4 ^ 2 * invF 2 ^ 3) * invF 1 ^ 2 := by
      simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_qEulerProduct 2 4 two_ne_zero (by decide),
        expand_invF 2 2 two_ne_zero (by decide)]
      ring
    rw [hexp, slice_expand_mul two_ne_zero (by decide), invF_one_sq_dissection,
      slice_add, slice_expand_one two_ne_zero (by decide),
      show 2 * X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) =
        (2 : ℤ⟦X⟧) * (X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4)) by ring,
      slice_ofNat_mul, slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, mul_zero, add_zero]
    have h1 := qEulerProduct_mul_invF 1 le_rfl
    calc
      _ = (𝔣 1 * invF 1) ^ 5 * (𝔣 4 ^ 7 * invF 2 ^ 3 * invF 8 ^ 2) := by ring
      _ = _ := by rw [h1, one_pow, one_mul]
  have hs2 : slice 2 0 (red 16 (𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2)) =
      red 16 (𝔣 2 ^ 3 * 𝔣 4 ^ 5 * invF 1 ^ 4 * invF 8 ^ 2) := by
    rw [slice_red]
    apply congrArg (red 16)
    have hexp : 𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2 =
        expand 2 two_ne_zero (𝔣 1 * 𝔣 2 ^ 3) * invF 1 ^ 2 := by
      simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_qEulerProduct 2 2 two_ne_zero (by decide)]
    rw [hexp, slice_expand_mul two_ne_zero (by decide), invF_one_sq_dissection,
      slice_add, slice_expand_one two_ne_zero (by decide),
      show 2 * X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4) =
        (2 : ℤ⟦X⟧) * (X * expand 2 two_ne_zero (𝔣 2 ^ 2 * 𝔣 8 ^ 2 * invF 1 ^ 5 * invF 4)) by ring,
      slice_ofNat_mul, slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, mul_zero, add_zero]
    have h1 := qEulerProduct_mul_invF 1 le_rfl
    calc
      _ = (𝔣 1 * invF 1) * (𝔣 2 ^ 3 * 𝔣 4 ^ 5 * invF 1 ^ 4 * invF 8 ^ 2) := by ring
      _ = _ := by rw [h1, one_mul]
  have hs3 : slice 2 0 (red 16 (𝔣 4 ^ 3)) = red 16 (𝔣 2 ^ 3) := by
    rw [← red_expand_qEulerProduct_pow 16 2 2 3 two_ne_zero (by decide),
      slice_expand_one two_ne_zero (by decide)]
    simp
  rw [hs1, hs2, hs3]
  have hr2 : red 4 (𝔣 2 ^ 3 * 𝔣 4 ^ 5 * invF 1 ^ 4 * invF 8 ^ 2) =
      red 4 (𝔣 2 * 𝔣 4 ^ 5 * invF 8 ^ 2) := by
    have hf1 := red_invF_pow_eq le_rfl (by decide) (red_qEulerProduct_pow_four_mod_four 1 le_rfl)
    have h2 := red_qEulerProduct_mul_invF 4 2 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 4 (𝔣 2) ^ 3 * red 4 (𝔣 4) ^ 5 * red 4 (invF 1) ^ 4 * red 4 (invF 8) ^ 2
          = (red 4 (𝔣 2) * red 4 (invF 2)) ^ 2 *
              (red 4 (𝔣 2) * red 4 (𝔣 4) ^ 5 * red 4 (invF 8) ^ 2) := by rw [hf1]; ring
      _ = _ := by rw [h2]; ring
  have hm2 := mul_red_eq_of_red_eq (c := 4) (d := 4) hr2
  simp only [Nat.reduceMul, Nat.cast_ofNat] at hm2
  rw [hm2]
  simp only [map_add, map_mul, map_ofNat, ← red_expand, map_pow,
    expand_qEulerProduct 2 1 two_ne_zero le_rfl,
    expand_qEulerProduct 2 2 two_ne_zero (by decide),
    expand_invF 2 1 two_ne_zero le_rfl,
    expand_invF 2 4 two_ne_zero (by decide)]

private lemma slice_sixteen_two_bt_mod_eight :
    slice 16 2 (red 8 overcubicTripleSeries) = 6 * red 8 (𝔣 1 * 𝔣 2) := by
  have h16 : slice 16 2 (red 16 overcubicTripleSeries) =
      slice 2 0 (slice 8 2 (red 16 overcubicTripleSeries)) := by
    rw [slice_slice]
  rw [slice_eight_two_bt_mod_sixteen, slice_expand_one two_ne_zero (by decide)] at h16
  simp only [↓reduceIte] at h16
  have h8 := congrArg (map (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8))) h16
  rw [← slice_map, red_castHom, map_add, map_add, map_castHom_ofNat_mul,
    map_castHom_ofNat_mul, map_castHom_ofNat_mul, red_castHom, red_castHom, red_castHom] at h8
  have h8z : (8 : (ZMod 8)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 8)) (show (8 : ZMod 8) = 0 by decide)
  rw [h8z, zero_mul, add_zero] at h8
  rw [h8]
  have hr1 : red 4 (𝔣 2 ^ 7 * invF 1 ^ 3 * invF 4 ^ 2) = red 4 (𝔣 1 * 𝔣 2) := by
    have hf1 := red_invF_pow_eq le_rfl (by decide) (red_qEulerProduct_pow_four_mod_four 1 le_rfl)
    have hf2 := red_invF_pow_eq (by decide) (by decide)
      (red_qEulerProduct_pow_four_mod_four 2 (by decide))
    have h1 := red_qEulerProduct_mul_invF 4 1 le_rfl
    have h2 := red_qEulerProduct_mul_invF 4 2 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 4 (𝔣 2) ^ 7 * red 4 (invF 1) ^ 3 * red 4 (invF 4) ^ 2
          = (red 4 (𝔣 1) * red 4 (invF 1)) * red 4 (𝔣 2) ^ 7 * red 4 (invF 1) ^ 3 *
              red 4 (invF 4) ^ 2 := by rw [h1, one_mul]
      _ = red 4 (𝔣 1) * red 4 (𝔣 2) ^ 7 * (red 4 (invF 1) ^ 4) * (red 4 (invF 4) ^ 2) := by ring
      _ = red 4 (𝔣 1) * red 4 (𝔣 2) ^ 7 * red 4 (invF 2) ^ 2 * red 4 (invF 2) ^ 4 := by
            rw [hf1, ← hf2]
      _ = (red 4 (𝔣 2) * red 4 (invF 2)) ^ 6 * (red 4 (𝔣 1) * red 4 (𝔣 2)) := by ring
      _ = _ := by rw [h2]; ring
  have hr2 : red 2 (𝔣 1 * 𝔣 2 ^ 5 * invF 4 ^ 2) = red 2 (𝔣 1 * 𝔣 2) := by
    have hf2 := red_invF_pow_two_mod_two 2 (by decide)
    have h2 := red_qEulerProduct_mul_invF 2 2 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 2 (𝔣 1) * red 2 (𝔣 2) ^ 5 * red 2 (invF 4) ^ 2
          = red 2 (𝔣 1) * red 2 (𝔣 2) ^ 5 * (red 2 (invF 2) ^ 2) ^ 2 := by rw [← hf2]
      _ = (red 2 (𝔣 2) * red 2 (invF 2)) ^ 4 * (red 2 (𝔣 1) * red 2 (𝔣 2)) := by ring
      _ = _ := by rw [h2]; ring
  have hm1 := mul_red_eq_of_red_eq (c := 2) (d := 4) hr1
  have hm2 := mul_red_eq_of_red_eq (c := 4) (d := 2) hr2
  simp only [Nat.reduceMul, Nat.cast_ofNat] at hm1 hm2
  rw [hm1, hm2]; ring

private lemma coeff_sixteen_mul_add_two_bt_mod_eight (n : ℕ) :
    coeff (16 * n + 2) (red 8 overcubicTripleSeries) = 6 * coeff n (red 8 (𝔣 1 * 𝔣 2)) := by
  have hn := congrArg (coeff n) slice_sixteen_two_bt_mod_eight
  simpa using hn

private lemma slice_four_zero_bt_mod_sixteen :
    slice 4 0 (red 16 overcubicTripleSeries) =
      red 16 (𝔣 1 ^ 6 * 𝔣 2 ^ 7 * invF 4 * invF 8 ^ 2) + 8 * X * red 16 (𝔣 8 ^ 3) := by
  have h40 : slice 4 0 (red 16 overcubicTripleSeries) =
      slice 2 0 (slice 2 0 (red 16 overcubicTripleSeries)) := by
    rw [slice_slice]
  rw [h40, slice_two_zero_bt_mod_sixteen, slice_add]
  have hs1 : slice 2 0 (red 16 (𝔣 2 ^ 9 * 𝔣 4 * invF 1 ^ 6 * invF 8 ^ 2)) =
      red 16 (𝔣 2 ^ 15 * invF 1 ^ 10 * invF 4 * invF 8 ^ 2) +
        8 * X * red 16 (𝔣 2 ^ 5 * 𝔣 4 * 𝔣 8 ^ 2 * invF 1 ^ 6) := by
    rw [slice_red]
    have hexp : 𝔣 2 ^ 9 * 𝔣 4 * invF 1 ^ 6 * invF 8 ^ 2 =
        expand 2 two_ne_zero (𝔣 1 ^ 9 * 𝔣 2 * invF 4 ^ 2) * invF 1 ^ 6 := by
      simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_qEulerProduct 2 2 two_ne_zero (by decide),
        expand_invF 2 4 two_ne_zero (by decide)]
      ring
    rw [hexp, slice_expand_mul two_ne_zero (by decide)]
    nth_rw 1 [invF_one_pow_six_dissection]
    rw [slice_add, slice_expand_one two_ne_zero (by decide),
      slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, add_zero]
    have h1 := qEulerProduct_mul_invF 1 le_rfl
    have h4 := qEulerProduct_mul_invF 4 (by decide)
    have hmul : (𝔣 1 ^ 9 * 𝔣 2 * invF 4 ^ 2) *
        (𝔣 2 ^ 14 * 𝔣 4 * invF 1 ^ 19 * invF 8 ^ 2 +
          8 * X * 𝔣 2 ^ 4 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 1 ^ 15) =
        𝔣 2 ^ 15 * invF 1 ^ 10 * invF 4 * invF 8 ^ 2 +
          8 * X * (𝔣 2 ^ 5 * 𝔣 4 * 𝔣 8 ^ 2 * invF 1 ^ 6) := by
      rw [mul_add]
      apply congrArg₂ (· + ·)
      · calc
          _ = (𝔣 1 * invF 1) ^ 9 * (𝔣 4 * invF 4) *
                (𝔣 2 ^ 15 * invF 1 ^ 10 * invF 4 * invF 8 ^ 2) := by ring
          _ = _ := by rw [h1, h4]; ring
      · calc
          _ = (𝔣 1 * invF 1) ^ 9 * (𝔣 4 * invF 4) ^ 2 *
                (8 * X * (𝔣 2 ^ 5 * 𝔣 4 * 𝔣 8 ^ 2 * invF 1 ^ 6)) := by ring
          _ = _ := by rw [h1, h4]; ring
    rw [hmul, map_add, show 8 * X * (𝔣 2 ^ 5 * 𝔣 4 * 𝔣 8 ^ 2 * invF 1 ^ 6) =
      8 * (X * (𝔣 2 ^ 5 * 𝔣 4 * 𝔣 8 ^ 2 * invF 1 ^ 6)) by ring, red_ofNat_mul, red_X_mul]
    ring
  have hs2 : slice 2 0 (8 * X * red 16 (𝔣 8 ^ 3)) = 0 := by
    rw [show (8 : (ZMod 16)⟦X⟧) * X * red 16 (𝔣 8 ^ 3) =
        (8 : (ZMod 16)⟦X⟧) * (X * expand 2 two_ne_zero (red 16 (𝔣 4 ^ 3))) by
      rw [red_expand_qEulerProduct_pow 16 2 4 3 two_ne_zero (by decide)]; ring,
      slice_ofNat_mul, slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp
  rw [hs1, hs2, add_zero]
  have ht1 : red 16 (𝔣 2 ^ 15 * invF 1 ^ 10 * invF 4 * invF 8 ^ 2) =
      red 16 (𝔣 1 ^ 6 * 𝔣 2 ^ 7 * invF 4 * invF 8 ^ 2) := by
    have hf1 := red_invF_pow_eq le_rfl (by decide)
      (red_qEulerProduct_pow_sixteen_mod_sixteen 1 le_rfl)
    have h1 := red_qEulerProduct_mul_invF 16 1 le_rfl
    have h2 := red_qEulerProduct_mul_invF 16 2 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 16 (𝔣 2) ^ 15 * red 16 (invF 1) ^ 10 * red 16 (invF 4) * red 16 (invF 8) ^ 2
          = (red 16 (𝔣 1) * red 16 (invF 1)) ^ 6 *
              (red 16 (𝔣 2) ^ 15 * red 16 (invF 1) ^ 10 *
                red 16 (invF 4) * red 16 (invF 8) ^ 2) := by
            rw [h1, one_pow, one_mul]
      _ = red 16 (invF 1) ^ 16 *
            (red 16 (𝔣 1) ^ 6 * red 16 (𝔣 2) ^ 15 * red 16 (invF 4) * red 16 (invF 8) ^ 2) := by
            ring
      _ = (red 16 (𝔣 2) * red 16 (invF 2)) ^ 8 *
            (red 16 (𝔣 1) ^ 6 * red 16 (𝔣 2) ^ 7 * red 16 (invF 4) * red 16 (invF 8) ^ 2) := by
            rw [hf1]; ring
      _ = _ := by rw [h2]; ring
  have ht2 : red 2 (X * (𝔣 2 ^ 5 * 𝔣 4 * 𝔣 8 ^ 2 * invF 1 ^ 6)) = red 2 (X * 𝔣 8 ^ 3) := by
    have hf1 := red_invF_pow_two_mod_two 1 le_rfl
    have hf2 := red_qEulerProduct_pow_two_mod_two 2 (by decide)
    have hf4 := red_qEulerProduct_pow_two_mod_two 4 (by decide)
    have h2 := red_qEulerProduct_mul_invF 2 2 (by decide)
    simp only [map_mul, map_pow]
    congr 1
    calc
      red 2 (𝔣 2) ^ 5 * red 2 (𝔣 4) * red 2 (𝔣 8) ^ 2 * red 2 (invF 1) ^ 6
          = red 2 (𝔣 2) ^ 5 * red 2 (𝔣 4) * red 2 (𝔣 8) ^ 2 * (red 2 (invF 1) ^ 2) ^ 3 := by ring
      _ = (red 2 (𝔣 2) * red 2 (invF 2)) ^ 3 * (red 2 (𝔣 2) ^ 2) * red 2 (𝔣 4) *
            red 2 (𝔣 8) ^ 2 := by rw [hf1]; ring
      _ = red 2 (𝔣 4) ^ 2 * red 2 (𝔣 8) ^ 2 := by rw [h2, hf2]; ring
      _ = red 2 (𝔣 8) ^ 3 := by rw [hf4]; ring
  have hm2 := mul_red_eq_of_red_eq (c := 8) (d := 2) ht2
  simp only [Nat.reduceMul, Nat.cast_ofNat] at hm2
  rw [ht1, show (8 : (ZMod 16)⟦X⟧) * X * red 16 (𝔣 2 ^ 5 * 𝔣 4 * 𝔣 8 ^ 2 * invF 1 ^ 6) =
      8 * red 16 (X * (𝔣 2 ^ 5 * 𝔣 4 * 𝔣 8 ^ 2 * invF 1 ^ 6)) by
        rw [red_X_mul]; ring,
    hm2, red_X_mul]
  ring

private lemma slice_eight_four_eq_neg_slice_four_two_mod_sixteen :
    slice 8 4 (red 16 overcubicTripleSeries) = -slice 4 2 (red 16 overcubicTripleSeries) := by
  have h84 : slice 8 4 (red 16 overcubicTripleSeries) =
      slice 2 1 (slice 4 0 (red 16 overcubicTripleSeries)) := by
    rw [slice_slice]
  rw [h84, slice_four_zero_bt_mod_sixteen, slice_add]
  have hs1 : slice 2 1 (red 16 (𝔣 1 ^ 6 * 𝔣 2 ^ 7 * invF 4 * invF 8 ^ 2)) =
      -(2 * red 16 (𝔣 1 ^ 6 * 𝔣 2 ^ 9 * 𝔣 8 ^ 2 * invF 4 ^ 7) +
        4 * red 16 (𝔣 1 ^ 10 * 𝔣 4 ^ 7 * invF 2 ^ 5 * invF 8 ^ 2)) := by
    rw [slice_red]
    have hexp : 𝔣 1 ^ 6 * 𝔣 2 ^ 7 * invF 4 * invF 8 ^ 2 =
        expand 2 two_ne_zero (𝔣 1 ^ 7 * invF 2 * invF 4 ^ 2) * 𝔣 1 ^ 6 := by
      simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_invF 2 2 two_ne_zero (by decide),
        expand_invF 2 4 two_ne_zero (by decide)]
      ring
    nth_rw 1 [hexp]
    rw [slice_expand_mul two_ne_zero (by decide)]
    nth_rw 1 [f1_pow_six_dissection]
    rw [slice_sub, slice_expand_one two_ne_zero (by decide),
      slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_sub]
    have h1 := qEulerProduct_mul_invF 1 le_rfl
    have h2 := qEulerProduct_mul_invF 2 (by decide)
    have h4 := qEulerProduct_mul_invF 4 (by decide)
    have hmul : (𝔣 1 ^ 7 * invF 2 * invF 4 ^ 2) *
        (2 * 𝔣 2 ^ 10 * 𝔣 8 ^ 2 * invF 1 * invF 4 ^ 5 +
          4 * 𝔣 1 ^ 3 * 𝔣 4 ^ 9 * invF 2 ^ 4 * invF 8 ^ 2) =
        2 * (𝔣 1 ^ 6 * 𝔣 2 ^ 9 * 𝔣 8 ^ 2 * invF 4 ^ 7) +
          4 * (𝔣 1 ^ 10 * 𝔣 4 ^ 7 * invF 2 ^ 5 * invF 8 ^ 2) := by
      rw [mul_add]
      apply congrArg₂ (· + ·)
      · calc
          _ = (𝔣 1 * invF 1) * (𝔣 2 * invF 2) *
                (2 * (𝔣 1 ^ 6 * 𝔣 2 ^ 9 * 𝔣 8 ^ 2 * invF 4 ^ 7)) := by ring
          _ = _ := by rw [h1, h2]; ring
      · calc
          _ = (𝔣 4 * invF 4) ^ 2 *
                (4 * (𝔣 1 ^ 10 * 𝔣 4 ^ 7 * invF 2 ^ 5 * invF 8 ^ 2)) := by ring
          _ = _ := by rw [h4]; ring
    rw [mul_neg, hmul, map_neg, map_add, red_ofNat_mul, red_ofNat_mul]
  have hs2 : slice 2 1 (8 * X * red 16 (𝔣 8 ^ 3)) = 8 * red 16 (𝔣 4 ^ 3) := by
    rw [show (8 : (ZMod 16)⟦X⟧) * X * red 16 (𝔣 8 ^ 3) =
        (8 : (ZMod 16)⟦X⟧) * (X * expand 2 two_ne_zero (red 16 (𝔣 4 ^ 3))) by
      rw [red_expand_qEulerProduct_pow 16 2 4 3 two_ne_zero (by decide)]; ring,
      slice_ofNat_mul, slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp
  rw [hs1, hs2]
  have hr1 : red 8 (𝔣 1 ^ 6 * 𝔣 2 ^ 9 * 𝔣 8 ^ 2 * invF 4 ^ 7) =
      red 8 (𝔣 2 ^ 5 * 𝔣 8 ^ 2 * invF 1 ^ 2 * invF 4 ^ 3) := by
    have hf1 := red_qEulerProduct_pow_eight_mod_eight 1 le_rfl
    have hf2 := red_qEulerProduct_pow_eight_mod_eight 2 (by decide)
    have h1 := red_qEulerProduct_mul_invF 8 1 le_rfl
    have h4 := red_qEulerProduct_mul_invF 8 4 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 8 (𝔣 1) ^ 6 * red 8 (𝔣 2) ^ 9 * red 8 (𝔣 8) ^ 2 * red 8 (invF 4) ^ 7
          = (red 8 (𝔣 1) * red 8 (invF 1)) ^ 2 *
              (red 8 (𝔣 1) ^ 6 * red 8 (𝔣 2) ^ 9 * red 8 (𝔣 8) ^ 2 * red 8 (invF 4) ^ 7) := by
            rw [h1, one_pow, one_mul]
      _ = (red 8 (𝔣 1) ^ 8) * red 8 (𝔣 2) ^ 9 * red 8 (𝔣 8) ^ 2 * red 8 (invF 1) ^ 2 *
            red 8 (invF 4) ^ 7 := by ring
      _ = red 8 (𝔣 2) ^ 8 * red 8 (𝔣 2) ^ 5 * red 8 (𝔣 8) ^ 2 * red 8 (invF 1) ^ 2 *
            red 8 (invF 4) ^ 7 := by rw [hf1]; ring
      _ = (red 8 (𝔣 4) * red 8 (invF 4)) ^ 4 *
            (red 8 (𝔣 2) ^ 5 * red 8 (𝔣 8) ^ 2 * red 8 (invF 1) ^ 2 * red 8 (invF 4) ^ 3) := by
            rw [hf2]; ring
      _ = _ := by rw [h4]; ring
  have hr2 : red 4 (𝔣 1 ^ 10 * 𝔣 4 ^ 7 * invF 2 ^ 5 * invF 8 ^ 2) =
      red 4 (𝔣 2 * 𝔣 4 ^ 3 * invF 1 ^ 2) := by
    have hf1 := red_qEulerProduct_pow_four_mod_four 1 le_rfl
    have hf4 := red_invF_pow_eq (by decide) (by decide)
      (red_qEulerProduct_pow_four_mod_four 4 (by decide))
    have h1 := red_qEulerProduct_mul_invF 4 1 le_rfl
    have h2 := red_qEulerProduct_mul_invF 4 2 (by decide)
    have h4 := red_qEulerProduct_mul_invF 4 4 (by decide)
    simp only [map_mul, map_pow]
    calc
      red 4 (𝔣 1) ^ 10 * red 4 (𝔣 4) ^ 7 * red 4 (invF 2) ^ 5 * red 4 (invF 8) ^ 2
          = (red 4 (𝔣 1) * red 4 (invF 1)) ^ 2 *
              (red 4 (𝔣 1) ^ 10 * red 4 (𝔣 4) ^ 7 * red 4 (invF 2) ^ 5 * red 4 (invF 8) ^ 2) := by
            rw [h1, one_pow, one_mul]
      _ = (red 4 (𝔣 1) ^ 4) ^ 3 * red 4 (𝔣 4) ^ 7 * red 4 (invF 1) ^ 2 * red 4 (invF 2) ^ 5 *
            red 4 (invF 8) ^ 2 := by ring
      _ = (red 4 (𝔣 2) ^ 2) ^ 3 * red 4 (𝔣 4) ^ 7 * red 4 (invF 1) ^ 2 * red 4 (invF 2) ^ 5 *
            red 4 (invF 4) ^ 4 := by rw [hf1, ← hf4]
      _ = (red 4 (𝔣 2) * red 4 (invF 2)) ^ 5 * (red 4 (𝔣 4) * red 4 (invF 4)) ^ 4 *
            (red 4 (𝔣 2) * red 4 (𝔣 4) ^ 3 * red 4 (invF 1) ^ 2) := by ring
      _ = _ := by rw [h2, h4]; ring
  have hm1 := mul_red_eq_of_red_eq (c := 2) (d := 8) hr1
  have hm2 := mul_red_eq_of_red_eq (c := 4) (d := 4) hr2
  simp only [Nat.reduceMul, Nat.cast_ofNat] at hm1 hm2
  rw [hm1, hm2, slice_four_two_bt_mod_sixteen]
  have h16z : (16 : (ZMod 16)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 16)) (show (16 : ZMod 16) = 0 by decide)
  linear_combination red 16 (𝔣 4 ^ 3) * h16z

private lemma slice_sixteen_eight_eq_neg_slice_four_two_mod_eight :
    slice 16 8 (red 8 overcubicTripleSeries) = -slice 4 2 (red 8 overcubicTripleSeries) := by
  have h40_8 : slice 4 0 (red 8 overcubicTripleSeries) =
      red 8 (𝔣 1 ^ 6 * 𝔣 2 ^ 7 * invF 4 * invF 8 ^ 2) := by
    have h := congrArg (map (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)))
      slice_four_zero_bt_mod_sixteen
    simp only [← slice_map, map_add, map_mul, map_ofNat, map_X, red_castHom] at h
    have h8z : (8 : (ZMod 8)⟦X⟧) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (C (R := ZMod 8)) (show (8 : ZMod 8) = 0 by decide)
    simpa [h8z] using h
  have h80_8 : slice 8 0 (red 8 overcubicTripleSeries) =
      slice 4 0 (red 8 overcubicTripleSeries) := by
    have h : slice 8 0 (red 8 overcubicTripleSeries) =
        slice 2 0 (slice 4 0 (red 8 overcubicTripleSeries)) := by
      rw [slice_slice]
    rw [h, h40_8, slice_red]
    have hexp : 𝔣 1 ^ 6 * 𝔣 2 ^ 7 * invF 4 * invF 8 ^ 2 =
        expand 2 two_ne_zero (𝔣 1 ^ 7 * invF 2 * invF 4 ^ 2) * 𝔣 1 ^ 6 := by
      simp only [map_mul, map_pow,
        expand_qEulerProduct 2 1 two_ne_zero le_rfl,
        expand_invF 2 2 two_ne_zero (by decide),
        expand_invF 2 4 two_ne_zero (by decide)]
      ring
    nth_rw 1 [hexp]
    rw [slice_expand_mul two_ne_zero (by decide)]
    nth_rw 1 [f1_pow_six_dissection]
    rw [slice_sub, slice_expand_one two_ne_zero (by decide),
      slice_X_mul_expand two_ne_zero (by decide) (by decide)]
    simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, sub_zero]
    have h1 := qEulerProduct_mul_invF 1 le_rfl
    have h2 := qEulerProduct_mul_invF 2 (by decide)
    have h4 := qEulerProduct_mul_invF 4 (by decide)
    have hmul : (𝔣 1 ^ 7 * invF 2 * invF 4 ^ 2) *
        (𝔣 2 ^ 8 * 𝔣 4 * invF 1 * invF 8 ^ 2 +
          8 * X * 𝔣 1 ^ 3 * 𝔣 4 ^ 3 * 𝔣 8 ^ 2 * invF 2 ^ 2) =
        𝔣 1 ^ 6 * 𝔣 2 ^ 7 * invF 4 * invF 8 ^ 2 +
          8 * (X * 𝔣 1 ^ 10 * 𝔣 4 * 𝔣 8 ^ 2 * invF 2 ^ 3) := by
      rw [mul_add]
      apply congrArg₂ (· + ·)
      · calc
          _ = (𝔣 1 * invF 1) * (𝔣 2 * invF 2) * (𝔣 4 * invF 4) *
                (𝔣 1 ^ 6 * 𝔣 2 ^ 7 * invF 4 * invF 8 ^ 2) := by ring
          _ = _ := by rw [h1, h2, h4]; ring
      · calc
          _ = (𝔣 4 * invF 4) ^ 2 * (8 * (X * 𝔣 1 ^ 10 * 𝔣 4 * 𝔣 8 ^ 2 * invF 2 ^ 3)) := by ring
          _ = _ := by rw [h4]; ring
    rw [hmul, map_add, red_ofNat_mul]
    have h8z : (8 : (ZMod 8)⟦X⟧) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (C (R := ZMod 8)) (show (8 : ZMod 8) = 0 by decide)
    rw [h8z, zero_mul, add_zero]
  have h168 : slice 16 8 (red 8 overcubicTripleSeries) =
      slice 2 1 (slice 8 0 (red 8 overcubicTripleSeries)) := by
    rw [slice_slice]
  have h84_8 : slice 8 4 (red 8 overcubicTripleSeries) =
      -slice 4 2 (red 8 overcubicTripleSeries) := by
    have h := congrArg (map (ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)))
      slice_eight_four_eq_neg_slice_four_two_mod_sixteen
    simpa [← slice_map, red_castHom] using h
  rw [h168, h80_8, slice_slice]
  simpa using h84_8

private lemma coeff_sixtyFour_mul_add_twentyFour_bt_mod_eight (n : ℕ) :
    coeff (64 * n + 24) (red 8 overcubicTripleSeries) = 4 * coeff n (red 8 (𝔣 1 ^ 9)) := by
  have h1 := congrArg (coeff (4 * n + 1)) slice_sixteen_eight_eq_neg_slice_four_two_mod_eight
  simp only [map_neg, coeff_slice] at h1
  have hidx1 : 16 * (4 * n + 1) + 8 = 64 * n + 24 := by ring
  have hidx2 : 4 * (4 * n + 1) + 2 = 16 * n + 6 := by ring
  rw [hidx1, hidx2] at h1
  have h2 := congrArg (coeff n) slice_sixteen_six_bt_mod_eight
  rw [coeff_slice, coeff_ofNat_mul] at h2
  rw [h1, h2]
  have h8 : -(4 : ZMod 8) = 4 := by decide
  rw [← neg_mul, h8]

/-! ### Modulo 2 dissections of `𝔣 1 ^ 9` (Theorems 5 and 6) -/

private lemma red_two_f1_cube :
    red 2 (𝔣 1 ^ 3) = expand 3 (by decide) (red 2 (𝔣 1)) +
      X * expand 3 (by decide) (red 2 (𝔣 3 ^ 3)) := by
  have h := congrArg (red 2) f1_cube_three_dissection
  have h2z : (2 : (ZMod 2)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
  have hf3 : red 2 (𝔣 3) ^ 2 = red 2 (𝔣 6) := red_qEulerProduct_pow_two_mod_two 3 (by decide)
  have hf9 : red 2 (𝔣 9) ^ 2 = red 2 (𝔣 18) := red_qEulerProduct_pow_two_mod_two 9 (by decide)
  have hu : IsUnit (red 2 (𝔣 3 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 18 ^ 3)) :=
    ((((isUnit_qEulerProduct 3 (by decide)).mul ((isUnit_qEulerProduct 6 (by decide)).pow 2)).mul
      ((isUnit_qEulerProduct 9 (by decide)).pow 3)).mul
      ((isUnit_qEulerProduct 18 (by decide)).pow 3)).map (red 2)
  apply hu.mul_left_cancel
  rw [← red_expand, expand_qEulerProduct 3 1 (by decide) le_rfl,
    red_expand_qEulerProduct_pow 2 3 3 3 (by decide) (by decide)]
  norm_num1
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at h ⊢
  rw [red_X] at h
  linear_combination
    h +
    (2 * X ^ 3 * red 2 (𝔣 3) ^ 3 * red 2 (𝔣 18) ^ 9 -
      2 * X * red 2 (𝔣 3) * red 2 (𝔣 6) ^ 2 * red 2 (𝔣 9) ^ 6 * red 2 (𝔣 18) ^ 3) * h2z +
    (red 2 (𝔣 6) ^ 3 * red 2 (𝔣 9) ^ 3 *
      (red 2 (𝔣 9) ^ 4 + red 2 (𝔣 9) ^ 2 * red 2 (𝔣 18) + red 2 (𝔣 18) ^ 2)) * hf9 -
    (red 2 (𝔣 6) ^ 2 * red 2 (𝔣 9) ^ 3 * red 2 (𝔣 18) ^ 3) * hf3

private lemma slice_three_f1_cube_mod_two :
    slice 3 0 (red 2 (𝔣 1 ^ 3)) = red 2 (𝔣 1) ∧
      slice 3 1 (red 2 (𝔣 1 ^ 3)) = red 2 (𝔣 3 ^ 3) ∧
      slice 3 2 (red 2 (𝔣 1 ^ 3)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [red_two_f1_cube, slice_add, slice_expand_one (by decide) (by decide),
      slice_X_mul_expand (by decide) (by decide) (by decide)]
    simp
  · rw [red_two_f1_cube, slice_add, slice_expand_one (by decide) (by decide),
      slice_X_mul_expand (by decide) (by decide) (by decide)]
    simp
  · rw [red_two_f1_cube, slice_add, slice_expand_one (by decide) (by decide),
      slice_X_mul_expand (by decide) (by decide) (by decide)]
    simp

private lemma slice_three_zero_f1_pow_nine_mod_two :
    slice 3 0 (red 2 (𝔣 1 ^ 9)) = red 2 (𝔣 1 ^ 3) + X * red 2 (𝔣 3 ^ 9) := by
  have h9 : red 2 (𝔣 1 ^ 9) = red 2 (𝔣 1 ^ 3) ^ 3 := by
    rw [← map_pow, ← pow_mul]
  rw [h9]
  nth_rw 1 [red_two_f1_cube]
  set A := red 2 (𝔣 1)
  set B := red 2 (𝔣 3 ^ 3)
  have h2z : (2 : (ZMod 2)⟦X⟧) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
  have hcube : (expand 3 (by decide) A + X * expand 3 (by decide) B) ^ 3 =
      expand 3 (by decide) (A ^ 3) +
        X * expand 3 (by decide) (A ^ 2 * B) +
        X ^ 2 * expand 3 (by decide) (A * B ^ 2) +
        X ^ 3 * expand 3 (by decide) (B ^ 3) := by
    simp only [map_mul, map_pow]
    linear_combination
      (X * expand 3 (by decide) A ^ 2 * expand 3 (by decide) B +
        X ^ 2 * expand 3 (by decide) A * expand 3 (by decide) B ^ 2) * h2z
  rw [hcube, slice_add, slice_add, slice_add,
    slice_expand_one (by decide) (by decide),
    slice_X_mul_expand (by decide) (by decide) (by decide),
    slice_X_sq_mul_expand_three 0 (by decide),
    slice_X_cube_mul_expand_three 0 (by decide)]
  simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide, add_zero]
  simp only [A, B, ← map_pow]
  rw [← pow_mul]

private lemma slice_nine_f1_pow_nine_mod_two :
    slice 9 0 (red 2 (𝔣 1 ^ 9)) = red 2 (𝔣 1) ∧
      slice 9 6 (red 2 (𝔣 1 ^ 9)) = 0 ∧
      slice 9 3 (red 2 (𝔣 1 ^ 9)) = red 2 (𝔣 3 ^ 3) + red 2 (𝔣 1 ^ 9) := by
  have h90 : slice 9 0 (red 2 (𝔣 1 ^ 9)) = slice 3 0 (slice 3 0 (red 2 (𝔣 1 ^ 9))) := by
    rw [slice_slice]
  have h96 : slice 9 6 (red 2 (𝔣 1 ^ 9)) = slice 3 2 (slice 3 0 (red 2 (𝔣 1 ^ 9))) := by
    rw [slice_slice]
  have h93 : slice 9 3 (red 2 (𝔣 1 ^ 9)) = slice 3 1 (slice 3 0 (red 2 (𝔣 1 ^ 9))) := by
    rw [slice_slice]
  have hexp : red 2 (𝔣 3 ^ 9) = expand 3 (by decide) (red 2 (𝔣 1 ^ 9)) :=
    (red_expand_qEulerProduct_pow 2 3 1 9 (by decide) le_rfl).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [h90, slice_three_zero_f1_pow_nine_mod_two, slice_add, slice_three_f1_cube_mod_two.1,
      hexp, slice_X_mul_expand (by decide) (by decide) (by decide)]
    simp
  · rw [h96, slice_three_zero_f1_pow_nine_mod_two, slice_add, slice_three_f1_cube_mod_two.2.2,
      hexp, slice_X_mul_expand (by decide) (by decide) (by decide)]
    simp
  · rw [h93, slice_three_zero_f1_pow_nine_mod_two, slice_add, slice_three_f1_cube_mod_two.2.1,
      hexp, slice_X_mul_expand (by decide) (by decide) (by decide)]
    simp

private lemma slice_eightyOne_f1_pow_nine_mod_two :
    slice 81 3 (red 2 (𝔣 1 ^ 9)) = 0 ∧
      slice 81 57 (red 2 (𝔣 1 ^ 9)) = 0 ∧
      slice 81 30 (red 2 (𝔣 1 ^ 9)) = red 2 (𝔣 1 ^ 9) := by
  have h81_3 : slice 81 3 (red 2 (𝔣 1 ^ 9)) = slice 9 0 (slice 9 3 (red 2 (𝔣 1 ^ 9))) := by
    rw [slice_slice]
  have h81_57 : slice 81 57 (red 2 (𝔣 1 ^ 9)) = slice 9 6 (slice 9 3 (red 2 (𝔣 1 ^ 9))) := by
    rw [slice_slice]
  have h81_30 : slice 81 30 (red 2 (𝔣 1 ^ 9)) = slice 9 3 (slice 9 3 (red 2 (𝔣 1 ^ 9))) := by
    rw [slice_slice]
  have hf3 : red 2 (𝔣 3 ^ 3) = expand 3 (by decide) (red 2 (𝔣 1 ^ 3)) :=
    (red_expand_qEulerProduct_pow 2 3 1 3 (by decide) le_rfl).symm
  have hs3_0 : slice 9 0 (red 2 (𝔣 3 ^ 3)) = red 2 (𝔣 1) := by
    have h : slice 9 0 (red 2 (𝔣 3 ^ 3)) = slice 3 0 (slice 3 0 (red 2 (𝔣 3 ^ 3))) := by
      rw [slice_slice]
    rw [h, hf3, slice_expand_one (by decide) (by decide)]
    simp only [↓reduceIte, slice_three_f1_cube_mod_two.1]
  have hs3_6 : slice 9 6 (red 2 (𝔣 3 ^ 3)) = 0 := by
    have h : slice 9 6 (red 2 (𝔣 3 ^ 3)) = slice 3 2 (slice 3 0 (red 2 (𝔣 3 ^ 3))) := by
      rw [slice_slice]
    rw [h, hf3, slice_expand_one (by decide) (by decide)]
    simp only [↓reduceIte, slice_three_f1_cube_mod_two.2.2]
  have hs3_3 : slice 9 3 (red 2 (𝔣 3 ^ 3)) = red 2 (𝔣 3 ^ 3) := by
    have h : slice 9 3 (red 2 (𝔣 3 ^ 3)) = slice 3 1 (slice 3 0 (red 2 (𝔣 3 ^ 3))) := by
      rw [slice_slice]
    rw [h, hf3, slice_expand_one (by decide) (by decide)]
    simp only [↓reduceIte, slice_three_f1_cube_mod_two.2.1]
    exact hf3
  have h2z : ∀ F : (ZMod 2)⟦X⟧, F + F = 0 := by
    intro F
    have h2 : (2 : (ZMod 2)⟦X⟧) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (C (R := ZMod 2)) (show (2 : ZMod 2) = 0 by decide)
    linear_combination F * h2
  refine ⟨?_, ?_, ?_⟩
  · rw [h81_3, slice_nine_f1_pow_nine_mod_two.2.2, slice_add, hs3_0,
      slice_nine_f1_pow_nine_mod_two.1, h2z]
  · rw [h81_57, slice_nine_f1_pow_nine_mod_two.2.2, slice_add, hs3_6,
      slice_nine_f1_pow_nine_mod_two.2.1, add_zero]
  · rw [h81_30, slice_nine_f1_pow_nine_mod_two.2.2, slice_add, hs3_3,
      slice_nine_f1_pow_nine_mod_two.2.2, ← add_assoc, h2z, zero_add]

private def eightyOneIdx : ℕ → ℕ → ℕ
  | 0, n => 81 * n + 3
  | α + 1, n => 81 * eightyOneIdx α n + 30

private lemma coeff_eightyOneIdx_zero (α n : ℕ) :
    coeff (eightyOneIdx α n) (red 2 (𝔣 1 ^ 9)) = 0 := by
  induction α with
  | zero =>
      have h := congrArg (coeff n) slice_eightyOne_f1_pow_nine_mod_two.1
      simpa [eightyOneIdx] using h
  | succ α ih =>
      have h := congrArg (coeff (eightyOneIdx α n)) slice_eightyOne_f1_pow_nine_mod_two.2.2
      simp only [coeff_slice] at h
      rw [eightyOneIdx, h, ih]

private lemma sixtyFour_mul_eightyOneIdx (α n : ℕ) :
    64 * eightyOneIdx (α + 1) n + 24 = 64 * 81 ^ (α + 2) * n + 216 * 81 ^ (α + 1) := by
  induction α with
  | zero =>
      simp [eightyOneIdx]
      ring
  | succ α ih =>
      simp only [eightyOneIdx]
      calc
        64 * (81 * eightyOneIdx (α + 1) n + 30) + 24
            = 81 * (64 * eightyOneIdx (α + 1) n + 24) := by ring
        _ = 81 * (64 * 81 ^ (α + 2) * n + 216 * 81 ^ (α + 1)) := by rw [ih]
        _ = 64 * 81 ^ (α + 3) * n + 216 * 81 ^ (α + 2) := by ring

end OvercubicPartitionTriplesComplete

open OvercubicPartitionTriplesComplete

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **Congruences for overcubic partition triples at odd arguments.** Let $\mathrm{bt}(n)$ be the
number of overcubic partition triples of $n$. For all natural numbers $n$ and $\alpha$,
$\mathrm{bt}(8n+7)$ is divisible by $32$, and each of $\mathrm{bt}(8n+5)$, $\mathrm{bt}(72n+33)$,
$\mathrm{bt}(72n+57)$ and $\mathrm{bt}(8 \cdot 9^{\alpha+2} n + 33 \cdot 9^{\alpha+1})$ is divisible
by $8$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 1,
eqs. (2)-(6) (`integers-2024-A80-thm-1`). -/
public theorem overcubicTripleCount_congruences_odd_args (n α : ℕ) :
    overcubicTripleCount (8 * n + 7) ≡ 0 [ZMOD 32] ∧
      overcubicTripleCount (8 * n + 5) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (72 * n + 33) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (72 * n + 57) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (8 * 9 ^ (α + 2) * n + 33 * 9 ^ (α + 1)) ≡ 0 [ZMOD 8] := by
  have h1 : ∀ k, coeff (8 * 1 * k + 1) (red 8 overcubicTripleSeries) =
      6 * coeff k (red 8 (𝔣 1 * 𝔣 2)) := by
    simpa using coeff_eight_mul_add_one_bt_mod_eight
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply modEq_zero_of_red_coeff_zero
    have h := congrArg (coeff n) slice_eight_seven_bt_mod_thirtyTwo
    simpa using h
  · apply modEq_zero_of_red_coeff_zero
    have hs : slice 8 5 (red 8 overcubicTripleSeries) =
        slice 2 1 (slice 4 1 (red 8 overcubicTripleSeries)) := by
      rw [slice_slice]
    rw [slice_four_one_bt_mod_eight, slice_expand_one two_ne_zero (by decide)] at hs
    have h := congrArg (coeff n) hs
    simpa using h
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_four h1 0 n
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_seven h1 0 n
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_four h1 (α + 1) n

/-- **Congruences for overcubic partition triples at arguments congruent to 2 modulo 4.** Let
$\mathrm{bt}(n)$ be the number of overcubic partition triples of $n$. For all natural numbers $n$
and $\alpha$, both $\mathrm{bt}(16n+14)$ and $\mathrm{bt}(16n+10)$ are divisible by $16$; each of
$\mathrm{bt}(144n+66)$, $\mathrm{bt}(144n+114)$, $\mathrm{bt}(1296n+594)$, $\mathrm{bt}(1296n+1026)$
and $\mathrm{bt}(16 \cdot 9^{\alpha+3} n + 66 \cdot 9^{\alpha+2})$ is divisible by $8$; and
$\mathrm{bt}(432n+306) \equiv \mathrm{bt}(48n+34) \pmod 8$.

The paper's congruence (16), $\mathrm{bt}(432n+18) \equiv \mathrm{bt}(48n+2) \pmod 8$, is omitted:
it fails at $n = 0$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 4,
eqs. (9)-(15) and (17) (`integers-2024-A80-thm-4`). -/
public theorem overcubicTripleCount_congruences_two_mod_four_args (n α : ℕ) :
    overcubicTripleCount (16 * n + 14) ≡ 0 [ZMOD 16] ∧
      overcubicTripleCount (16 * n + 10) ≡ 0 [ZMOD 16] ∧
      overcubicTripleCount (144 * n + 66) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (144 * n + 114) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (1296 * n + 594) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (1296 * n + 1026) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (16 * 9 ^ (α + 3) * n + 66 * 9 ^ (α + 2)) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (432 * n + 306) ≡ overcubicTripleCount (48 * n + 34) [ZMOD 8] := by
  have h2 : ∀ k, coeff (8 * 2 * k + 2) (red 8 overcubicTripleSeries) =
      6 * coeff k (red 8 (𝔣 1 * 𝔣 2)) := by
    simpa using coeff_sixteen_mul_add_two_bt_mod_eight
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply modEq_zero_of_red_coeff_zero
    have hs : slice 16 14 (red 16 overcubicTripleSeries) =
        slice 2 1 (slice 8 6 (red 16 overcubicTripleSeries)) := by
      rw [slice_slice]
    rw [slice_eight_six_bt_mod_sixteen, slice_expand_one two_ne_zero (by decide)] at hs
    have h := congrArg (coeff n) hs
    simpa using h
  · apply modEq_zero_of_red_coeff_zero
    have hs : slice 16 10 (red 16 overcubicTripleSeries) =
        slice 2 1 (slice 8 2 (red 16 overcubicTripleSeries)) := by
      rw [slice_slice]
    rw [slice_eight_two_bt_mod_sixteen, slice_expand_one two_ne_zero (by decide)] at hs
    have h := congrArg (coeff n) hs
    simpa using h
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_four h2 0 n
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_seven h2 0 n
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_four h2 1 n
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_seven h2 1 n
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_four h2 (α + 2) n
  · apply modEq_of_red_coeff_eq (m := 8) (F := overcubicTripleSeries) (G := overcubicTripleSeries)
    have hL : 432 * n + 306 = 8 * 2 * 9 ^ 1 * (3 * n + 2) + 2 * 9 ^ 1 := by ring
    have hR : 48 * n + 34 = 8 * 2 * (3 * n + 2) + 2 := by ring
    rw [hL, f1_f2_family_iter h2 1 (3 * n + 2), hR, h2 (3 * n + 2)]
    have hs := congrArg (coeff n) (congrArg (red 8) slice_three_two_f1_f2)
    rw [← slice_red, coeff_slice,
      show -2 * (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2) =
        -(2 * (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2)) by ring,
      map_neg, red_ofNat_mul, map_neg, coeff_ofNat_mul] at hs
    rw [hs]
    have h62 : ((-1 : ZMod 8) ^ 1 * 6) * (-2 : ZMod 8) = 6 * (-2 : ZMod 8) := by decide
    calc
      (-1 : ZMod 8) ^ 1 * 6 * (-(2 * coeff n (red 8 (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2))))
          = ((-1 : ZMod 8) ^ 1 * 6 * (-2 : ZMod 8)) *
              coeff n (red 8 (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2)) := by ring
      _ = (6 * (-2 : ZMod 8)) * coeff n (red 8 (𝔣 1 * 𝔣 6 ^ 4 * invF 2 * invF 3 ^ 2)) := by rw [h62]
      _ = _ := by ring

/-- **Congruences for overcubic partition triples at multiples of 4.** Let $\mathrm{bt}(n)$ be the
number of overcubic partition triples of $n$. For all natural numbers $n$ and $\alpha$, both
$\mathrm{bt}(32n+28)$ and $\mathrm{bt}(32n+20)$ are divisible by $16$, and each of
$\mathrm{bt}(64n+56)$, $\mathrm{bt}(576n+408)$, $\mathrm{bt}(5184n+216)$, $\mathrm{bt}(5184n+3672)$
and $\mathrm{bt}(64 \cdot 81^{\alpha+2} n + 216 \cdot 81^{\alpha+1})$ is divisible by $8$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 5,
eqs. (18)-(24) (`integers-2024-A80-thm-5`). -/
public theorem overcubicTripleCount_congruences_four_mul_args (n α : ℕ) :
    overcubicTripleCount (32 * n + 28) ≡ 0 [ZMOD 16] ∧
      overcubicTripleCount (32 * n + 20) ≡ 0 [ZMOD 16] ∧
      overcubicTripleCount (64 * n + 56) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (576 * n + 408) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (5184 * n + 216) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (5184 * n + 3672) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (64 * 81 ^ (α + 2) * n + 216 * 81 ^ (α + 1)) ≡ 0 [ZMOD 8] := by
  have htwo := overcubicTripleCount_congruences_two_mod_four_args n α
  have h84_neg : ∀ m, overcubicTripleCount (8 * m + 4) ≡
      -overcubicTripleCount (4 * m + 2) [ZMOD 16] := by
    intro m
    have h := congrArg (coeff m) slice_eight_four_eq_neg_slice_four_two_mod_sixteen
    simp only [map_neg, coeff_slice] at h
    apply (ZMod.intCast_eq_intCast_iff _ _ 16).mp
    simpa [overcubicTripleCount, red] using h
  have h168_neg : ∀ m, overcubicTripleCount (16 * m + 8) ≡
      -overcubicTripleCount (4 * m + 2) [ZMOD 8] := by
    intro m
    have h := congrArg (coeff m) slice_sixteen_eight_eq_neg_slice_four_two_mod_eight
    simp only [map_neg, coeff_slice] at h
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
    simpa [overcubicTripleCount, red] using h
  have hzero_of_f19 : ∀ m, coeff m (red 2 (𝔣 1 ^ 9)) = 0 →
      overcubicTripleCount (64 * m + 24) ≡ 0 [ZMOD 8] := by
    intro m hm
    apply modEq_zero_of_red_coeff_zero
    rw [coeff_sixtyFour_mul_add_twentyFour_bt_mod_eight, coeff_red]
    rw [coeff_red] at hm
    have hdvd : (2 : ℤ) ∣ coeff m (𝔣 1 ^ 9) := by
      have := (ZMod.intCast_eq_intCast_iff (coeff m (𝔣 1 ^ 9)) 0 2).mp (by simpa using hm)
      simpa [Int.modEq_zero_iff_dvd] using this
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Int.cast_mul, Int.cast_ofNat, ← mul_assoc]
    have : (4 : ZMod 8) * 2 = 0 := by decide
    rw [this, zero_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := h84_neg (4 * n + 3)
    rw [show 8 * (4 * n + 3) + 4 = 32 * n + 28 by ring,
      show 4 * (4 * n + 3) + 2 = 16 * n + 14 by ring] at h
    exact h.trans (by simpa using htwo.1.neg)
  · have h := h84_neg (4 * n + 2)
    rw [show 8 * (4 * n + 2) + 4 = 32 * n + 20 by ring,
      show 4 * (4 * n + 2) + 2 = 16 * n + 10 by ring] at h
    exact h.trans (by simpa using htwo.2.1.neg)
  · have h := h168_neg (4 * n + 3)
    rw [show 16 * (4 * n + 3) + 8 = 64 * n + 56 by ring,
      show 4 * (4 * n + 3) + 2 = 16 * n + 14 by ring] at h
    exact h.trans (by simpa using (htwo.1.of_dvd (by decide : (8 : ℤ) ∣ 16)).neg)
  · rw [show 576 * n + 408 = 64 * (9 * n + 6) + 24 by ring]
    apply hzero_of_f19
    have h := congrArg (coeff n) slice_nine_f1_pow_nine_mod_two.2.1
    simpa using h
  · rw [show 5184 * n + 216 = 64 * (81 * n + 3) + 24 by ring]
    apply hzero_of_f19
    have h := congrArg (coeff n) slice_eightyOne_f1_pow_nine_mod_two.1
    simpa using h
  · rw [show 5184 * n + 3672 = 64 * (81 * n + 57) + 24 by ring]
    apply hzero_of_f19
    have h := congrArg (coeff n) slice_eightyOne_f1_pow_nine_mod_two.2.1
    simpa using h
  · rw [← sixtyFour_mul_eightyOneIdx α n]
    exact hzero_of_f19 _ (coeff_eightyOneIdx_zero (α + 1) n)

/-- **Overcubic partition triples of $576n+24$ modulo 8.** Let $\mathrm{bt}(n)$ be the number of
overcubic partition triples of $n$, and let $f_1 = \prod_{m \ge 1} (1 - q^m)$. For every natural
number $n$, $\mathrm{bt}(576n+24) \equiv 4 c_n \pmod 8$, where $c_n$ is the coefficient of $q^n$
in $f_1$; that is, $\sum_{n \ge 0} \mathrm{bt}(576n+24) q^n \equiv 4 f_1 \pmod 8$.

This is the $\alpha = 0$ case of the paper's statement.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 6,
eq. (25), case `α = 0` (`integers-2024-A80-thm-6`). -/
public theorem overcubicTripleCount_fiveHundredSeventySix_mul_add_twentyFour (n : ℕ) :
    overcubicTripleCount (576 * n + 24) ≡ 4 * coeff n (𝔣 1) [ZMOD 8] := by
  have h1 := coeff_sixtyFour_mul_add_twentyFour_bt_mod_eight (9 * n)
  rw [show 64 * (9 * n) + 24 = 576 * n + 24 by ring] at h1
  have h2 := congrArg (coeff n) slice_nine_f1_pow_nine_mod_two.1
  simp only [coeff_slice, add_zero] at h2
  have h2' : coeff (9 * n) (𝔣 1 ^ 9) ≡ coeff n (𝔣 1) [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    rw [coeff_red, coeff_red] at h2
    exact h2
  have hmul : 4 * coeff (9 * n) (𝔣 1 ^ 9) ≡ 4 * coeff n (𝔣 1) [ZMOD 8] := by
    rw [Int.modEq_iff_dvd] at h2' ⊢
    rw [← mul_sub]
    exact mul_dvd_mul_left 4 h2'
  have h1' : overcubicTripleCount (576 * n + 24) ≡ 4 * coeff (9 * n) (𝔣 1 ^ 9) [ZMOD 8] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
    rw [coeff_red, coeff_red] at h1
    simpa [overcubicTripleCount] using h1
  exact h1'.trans hmul

/-- **Congruences for overcubic partition triples at arguments congruent to 8 modulo 16.** Let
$\mathrm{bt}(n)$ be the number of overcubic partition triples of $n$. For all natural numbers $n$
and $\alpha$, each of $\mathrm{bt}(64n+40)$, $\mathrm{bt}(576n+264)$, $\mathrm{bt}(576n+456)$ and
$\mathrm{bt}(64 \cdot 9^{\alpha+2} n + 264 \cdot 9^{\alpha+1})$ is divisible by $8$.

Source: S. Shivaprasada Nayaka, B. N. Dharmendra, and M. C. Mahesh Kumar, *Divisibility
Properties for Overcubic Partition Triples*, INTEGERS 24 (2024), Article A80, Theorem 8,
eqs. (27)-(30) (`integers-2024-A80-thm-8`). -/
public theorem overcubicTripleCount_congruences_eight_mod_sixteen_args (n α : ℕ) :
    overcubicTripleCount (64 * n + 40) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (576 * n + 264) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (576 * n + 456) ≡ 0 [ZMOD 8] ∧
      overcubicTripleCount (64 * 9 ^ (α + 2) * n + 264 * 9 ^ (α + 1)) ≡ 0 [ZMOD 8] := by
  have h8 : ∀ k, coeff (8 * 8 * k + 8) (red 8 overcubicTripleSeries) =
      2 * coeff k (red 8 (𝔣 1 * 𝔣 2)) := by
    intro k
    have h1 := congrArg (coeff (4 * k)) slice_sixteen_eight_eq_neg_slice_four_two_mod_eight
    simp only [map_neg, coeff_slice] at h1
    have hidx1 : 16 * (4 * k) + 8 = 8 * 8 * k + 8 := by ring
    have hidx2 : 4 * (4 * k) + 2 = 16 * k + 2 := by ring
    rw [hidx1, hidx2, coeff_sixteen_mul_add_two_bt_mod_eight] at h1
    rw [h1]
    have hneg6 : -(6 : ZMod 8) = 2 := by decide
    rw [← neg_mul, hneg6]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := congrArg (coeff (4 * n + 2)) slice_sixteen_eight_eq_neg_slice_four_two_mod_eight
    simp only [map_neg, coeff_slice] at h
    have h1 : overcubicTripleCount (64 * n + 40) ≡
        -overcubicTripleCount (16 * n + 10) [ZMOD 8] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ 8).mp
      have hidx1 : 16 * (4 * n + 2) + 8 = 64 * n + 40 := by ring
      have hidx2 : 4 * (4 * n + 2) + 2 = 16 * n + 10 := by ring
      rw [hidx1, hidx2] at h
      simpa [overcubicTripleCount, red] using h
    have htwo := (overcubicTripleCount_congruences_two_mod_four_args n α).2.1
    exact h1.trans (by simpa using (htwo.of_dvd (by decide : (8 : ℤ) ∣ 16)).neg)
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_four h8 0 n
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_seven h8 0 n
  · apply modEq_zero_of_red_coeff_zero
    simpa using f1_f2_family_zero_four h8 (α + 1) n

end

end MetaMathlibExt
