/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.CubeStructure
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.ExponentBound
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.MixedFive
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.MixedFiveSize
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RamifiedProduct
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RamifiedProductSize
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RamifiedSplit
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RungeCriterion
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RungeProduct
import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.RungeReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- A product whose degree is a multiple of l is ruled out by the polynomial test.
private theorem obstruct {l X m Y B M : ℕ} {P : Polynomial ℕ} (hl : l.Prime) (hlM : l ≤ M)
    (hb : 0 < B) (hb₁ : B ≤ M ^ 2) (hb₂ : B ≤ 4 * M) (hn : ¬l ∣ P.eval 0)
    (hP : P.eval₂ (Nat.castRingHom ℝ) (B : ℝ)⁻¹ ≤ B)
    (hs : (2 * (m + 3) ^ 4 * M ^ (2 * m + 2)) ^ 2 < X)
    (he : (Y : ℝ) ^ l = (X : ℝ) ^ (m * l) *
      (1 + (X : ℝ)⁻¹ * P.eval₂ (Nat.castRingHom ℝ) (X : ℝ)⁻¹)) : False := by
  have hx : B ≤ X := by
    refine hb₁.trans (le_trans ?_ hs.le)
    have hm := hl.pos.trans_le hlM
    have h1 : M ≤ M ^ (2 * m + 2) := Nat.le_pow (by omega)
    gcongr
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have ht := runge_criterion (Y := X * Y) P hl (by omega : 1 ≤ m + 1) hlM hb hb₁ hb₂ hx hn hP
    (by simpa [mul_add, add_assoc] using hs)
  apply ht
  rw [Nat.cast_mul, mul_pow, he, pow_succ, mul_pow, pow_mul]
  ring

public theorem ramification {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (hl : l.Prime) (hl3 : 3 ≤ l) (h : (x ^ n - 1) / (x - 1) = y ^ l)
    (hm : 29 ≤ n.minFac) (hΩ : 5 ≤ ArithmeticFunction.cardFactors n) :
    ∃ p : ℕ, p.Prime ∧ 29 ≤ p ∧ p ^ l ∣ n ∧ p ∣ x - 1 := by
  have hub := exponent_bound_of_dvd hx hn (Nat.minFac_prime (by omega : n ≠ 1))
    (by omega) (Nat.minFac_dvd n) hl h
  rcases runge_reduction hx hy hn hl hl3 h hm hΩ hub with hr |
      ⟨X, s, r, a, m, Y, hX, _, hs, hr, ha, hal, hdeg, hsize, he⟩
  · exact hr
  obtain ⟨P, h0, hP, hval⟩ := runge_product hX hs hr ha hal
  rw [hdeg] at hval
  exfalso
  apply obstruct (B := 2 * l) (Y := Y) (P := P) hl le_rfl (by omega)
    (by rw [sq]; gcongr; omega) (by omega) (h0.symm ▸ Nat.not_dvd_of_pos_of_lt ha hal)
    (by push_cast; exact hP) hsize
  rw [← hval]
  exact_mod_cast he.symm

private theorem no_diagonal_ramification {x y n p : ℕ} (hx : 2 ≤ x)
    (hp : p.Prime) (hp29 : 29 ≤ p) (hd : p ∣ x - 1) (hpn : p ^ p ∣ n) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ p) : False := by
  obtain ⟨t, j, V, ht, ht', hj, hs, he, hle⟩ := ramified_diagonal_data hx hp hp29 hd hpn hn h
  obtain ⟨P, h0, hP, hval⟩ := runge_product ht hp.two_le hp.one_le
    (by omega : 0 < p - 1) (by omega : p - 1 < p)
  have hd : ¬p ∣ P.eval 0 := by rw [h0]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply runge_criterion (Y := V) P hp hj le_rfl (by omega : 0 < 2 * p)
    (by rw [sq]; gcongr; omega) (by omega) ht' hd (by push_cast; exact hP) hs
  have hd' : (p - 1) * (p - 1) + p * (p - 1) = (p - 1) * (2 * p - 1) := by
    rw [mul_comm p (p - 1), ← mul_add, show p - 1 + p = 2 * p - 1 by omega]
  rw [hd'] at hval
  rw [← pow_mul, ← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← hval]
  rw [← Nat.cast_pow, ← he, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  ring

private theorem three_terms {x y n p l M : ℕ} (hx : 2 ≤ x) (hp : p.Prime) (hp29 : 29 ≤ p)
    (hl : l.Prime) (hlp : l ≠ p) (hlM : l ≤ M) (hm4 : 4 ≤ M) (hd : p ∣ x - 1)
    (hpn : p ^ 3 ∣ n) (hn : 3 ≤ n) (h : (x ^ n - 1) / (x - 1) = y ^ l)
    (hsize : ∀ a b m : ℕ, a < l → b < l → (p - 1) * (a + p * b + p ^ 2) = m * l →
      m ≤ p ^ 3 → (2 * (m + 3) ^ 4 * M ^ (2 * m + 2)) ^ 2 < x ^ (n / p ^ 3)) : False := by
  let k := n / p ^ 3
  have hnk : n = k * p ^ 3 := (Nat.div_mul_cancel hpn).symm
  have hk : 0 < k := Nat.pos_of_ne_zero (fun hk => by rw [hk, zero_mul] at hnk; omega)
  obtain ⟨a, b, m, ha, hal, hbl, hdiv, hdeg, hm⟩ := ramified_weights hp hl hlp
  obtain ⟨P, h0, hP, hval⟩ := ramified_product (hx.trans (Nat.le_pow hk)) hp.two_le ha hal hbl
  have hs := ramified_split hx hk hp (by omega) hd hnk h
  obtain ⟨u, hu⟩ := hs 0 (by decide)
  obtain ⟨v, hv⟩ := hs 1 (by decide)
  obtain ⟨w, hw⟩ := hs 2 (by decide)
  simp only [pow_zero, pow_one] at hu hv
  rw [hu, hv, hw, hdeg] at hval
  obtain ⟨d, hd'⟩ := hdiv
  have hf : (p * u ^ l) ^ a * (p * v ^ l) ^ b * (p * w ^ l) =
      (p ^ d * u ^ a * v ^ b * w) ^ l := by
    rw [mul_pow, mul_pow, mul_pow (p ^ d * u ^ a * v ^ b), mul_pow (p ^ d * u ^ a),
      mul_pow (p ^ d), ← pow_mul p d, mul_comm d l, ← hd', pow_succ, pow_add,
      pow_right_comm u, pow_right_comm v]
    ring
  have hl0 := hl.pos
  apply obstruct (Y := p ^ d * u ^ a * v ^ b * w) (B := 4 * l) (P := P) hl hlM
    (by omega) (by rw [sq]; gcongr) (by omega) (h0.symm ▸ Nat.not_dvd_of_pos_of_lt ha hal)
    (by push_cast; exact hP) (hsize a b m hal hbl hdeg hm)
  rw [← hval, ← Nat.cast_pow, ← hf]
  push_cast
  ring

-- In the cubic case the only composite index left is the cube of a ramified prime.
public theorem cube_alternatives {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hn : 3 ≤ n)
    (h : (x ^ n - 1) / (x - 1) = y ^ 3) (hm : 29 ≤ n.minFac) :
    n.Prime ∨ ∃ p : ℕ, p.Prime ∧ 29 ≤ p ∧ p ∣ x - 1 ∧ n = p ^ 3 := by
  rcases cube_structure hx hy hn h hm with hpr | ⟨p, hp, hp29, hd, he | h9⟩
  · exact Or.inl hpr
  · exact Or.inr ⟨p, hp, hp29, hd, he⟩
  · exfalso
    apply three_terms (M := 12) hx hp hp29 Nat.prime_three (by omega) (by decide) (by decide) hd
      ((pow_dvd_pow p (by decide : 3 ≤ 9)).trans h9) hn h
    intro a b m _ _ _ hmp
    exact cube_size_sq hp29 hmp (ramified_base hp29 (by decide : 7 ≤ 9) hx (by omega) h9)

private theorem fifth_alternatives {x y n p : ℕ} (hx : 2 ≤ x) (hn : 3 ≤ n)
    (hp : p.Prime) (hp29 : 29 ≤ p) (hpn : p ^ 5 ∣ n) (hd : p ∣ x - 1)
    (h : (x ^ n - 1) / (x - 1) = y ^ 5) : n = p ^ 5 := by
  obtain ⟨s, hs⟩ := hpn
  rw [mul_comm] at hs
  have hs0 : s ≠ 0 := fun e => by rw [e, zero_mul] at hs; omega
  by_cases hs1 : s = 1
  · rwa [hs1, one_mul] at hs
  by_cases hsp : s < p
  · exact (mixed_five hx hp hp29 (by omega) hsp hd hs h).elim
  exfalso
  have hv : p ^ 3 ∣ n := (pow_dvd_pow p (by decide : 3 ≤ 5)).trans ⟨s, hs.trans (mul_comm _ _)⟩
  apply three_terms (M := 5) hx hp hp29 Nat.prime_five (by omega) le_rfl (by decide) hd hv hn h
  intro a b m ha hb he _
  apply five_size_sq hp29 ha hb he
  have hp1 := Nat.le_of_dvd (show 0 < x - 1 by omega) hd
  have hpow : p ^ 3 ≤ n / p ^ 3 := by
    rw [Nat.le_div_iff_mul_le (by positivity), hs]
    calc
      _ = p * p ^ 5 := by ring
      _ ≤ s * p ^ 5 := Nat.mul_le_mul_right _ (by omega)
  exact (Nat.pow_le_pow_left (show p + 1 ≤ x by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hpow)

-- Only the ramified fifth power requires a further bound beyond the Runge estimates.
public theorem multiplicity_alternatives {x y n l : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hn : 3 ≤ n) (hl : l.Prime) (hl3 : 3 ≤ l) (h : (x ^ n - 1) / (x - 1) = y ^ l)
    (hm : 29 ≤ n.minFac) : ArithmeticFunction.cardFactors n ≤ 4 ∨
      (l = 5 ∧ ∃ p : ℕ, p.Prime ∧ 29 ≤ p ∧ p ∣ x - 1 ∧ n = p ^ 5) := by
  by_cases h3 : l = 3
  · subst l
    left
    rcases cube_alternatives hx hy hn h hm with hpr | ⟨p, hp, _, _, rfl⟩
    · rw [ArithmeticFunction.cardFactors_apply_prime hpr]; decide
    · rw [ArithmeticFunction.cardFactors_apply_prime_pow hp]; decide
  refine or_iff_not_imp_left.mpr fun hΩ => ?_
  obtain ⟨p, hp, hp29, hpn, hd⟩ := ramification hx hy hn hl hl3 h hm (by omega)
  by_cases h5 : l = 5
  · subst l
    exact ⟨rfl, p, hp, hp29, hd, fifth_alternatives hx hn hp hp29 hpn hd h⟩
  exfalso
  by_cases hlp : l = p
  · subst l
    exact no_diagonal_ramification hx hp hp29 hd hpn hn h
  have hl7 : 7 ≤ l := by
    have h4 : l ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hl)
    have h6 : l ≠ 6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hl)
    omega
  apply three_terms (M := l) hx hp hp29 hl hlp le_rfl (by omega) hd
    ((pow_dvd_pow p hl3).trans hpn) hn h
  intro a b m _ _ _ hmp
  exact ramified_size_sq hp29 hl7 hmp (ramified_base hp29 hl7 hx (by omega) hpn)

end MetaMathlibExt.NagellLjunggrenStructure.Internal
