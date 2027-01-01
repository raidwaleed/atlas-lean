/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NagellLjunggrenStructure.Internal.FiveDefs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open scoped ComplexConjugate

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

-- For the two extreme centered residues, double the relation and center it again.
private theorem short_relation {l : ℕ} (hl : l.Prime) (hl7 : 7 ≤ l)
    {α β : ℂ} (hα : α ^ l = 1) (hβ : β ^ l = 1) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ 2 * (a.natAbs + b.natAbs) < l ∧ α ^ a * β ^ b = 1 := by
  by_cases ha : α = 1
  · exact ⟨1, 0, by simp, by omega, by simp [ha]⟩
  have hp := isPrimitiveRoot_of_mem_nthRootsFinset hl
    ((Polynomial.mem_nthRootsFinset hl.pos 1).2 hα) ha
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨n, hn, rfl⟩ := hp.eq_pow_of_pow_eq_one hβ
  suffices ∃ a b : ℤ, b ≠ 0 ∧ 2 * (a.natAbs + b.natAbs) < l ∧
      (a + n * b = 0 ∨ a + n * b = l) by
    obtain ⟨a, b, hb, hs, hd⟩ := this
    refine ⟨a, b, Or.inr hb, hs, ?_⟩
    rw [← zpow_natCast α n, ← zpow_mul, ← zpow_add₀ (hp.ne_zero hl.ne_zero)]
    rcases hd with h | h
    · rw [h, zpow_zero]
    · rw [h, zpow_natCast, hα]
  by_cases h : 2 * n + 2 < l
  · exact ⟨-n, 1, one_ne_zero, by omega, Or.inl (by ring)⟩
  by_cases h' : 2 * (l - n) + 2 < l
  · exact ⟨l - (n : ℤ), 1, one_ne_zero, by omega, Or.inr (by ring)⟩
  obtain ⟨k, hk⟩ := hl.odd_of_ne_two (by omega)
  exact ⟨l - 2 * (n : ℤ), 2, by decide, by omega, Or.inr (by ring)⟩

private theorem log_bound {X : ℕ} {z : ℂ} (hx : 1 < (X : ℝ)) (hz : ‖z‖ = 1) :
    1 - z / (X : ℂ) ≠ 0 ∧ ‖Complex.log (1 - z / (X : ℂ))‖ ≤ 1 / ((X : ℝ) - 1) := by
  have hx0 : 0 < (X : ℝ) := by linarith
  have hn : ‖z / (X : ℂ)‖ < 1 := by
    rw [norm_div, hz, Complex.norm_natCast]
    exact (div_lt_one hx0).2 hx
  constructor
  · exact sub_ne_zero.mpr fun h ↦ hn.ne (by rw [← h, norm_one])
  rw [sub_eq_add_neg]
  apply (Complex.norm_log_one_add_le (by rwa [norm_neg])).trans
  rw [norm_neg, norm_div, hz, Complex.norm_natCast, one_sub_div hx0.ne']
  have hX := sub_pos.mpr hx
  field_simp
  linarith

-- Split off an exact root of unity; the small logarithms need no branch choice for u.
public theorem exists_phase {X l : ℕ} {z u : ℂ} (hx : 1 < (X : ℝ)) (hl : 0 < l)
    (hz : ‖z‖ = 1) (hu : u ^ l = ((X : ℂ) - z) / ((X : ℂ) - conj z)) :
    ∃ α t : ℂ, α ^ l = 1 ∧ u = α * Complex.exp t ∧ ‖t‖ ≤ 2 / ((l : ℝ) * (X - 1)) := by
  obtain ⟨hn, h⟩ := log_bound hx hz
  obtain ⟨hn', h'⟩ := log_bound hx (show ‖conj z‖ = 1 by rw [Complex.norm_conj, hz])
  let t := (Complex.log (1 - z / (X : ℂ)) - Complex.log (1 - conj z / (X : ℂ))) / (l : ℂ)
  have hxNat : 1 < X := by exact_mod_cast hx
  have hx0 : (X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have he : Complex.exp t ^ l = u ^ l := by
    dsimp [t]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hl0, Complex.exp_sub, Complex.exp_log hn,
      Complex.exp_log hn', one_sub_div hx0, one_sub_div hx0, div_div_div_cancel_right₀ hx0, hu]
  refine ⟨u / Complex.exp t, t, ?_, (div_mul_cancel₀ _ (Complex.exp_ne_zero t)).symm, ?_⟩
  · rw [div_pow, ← he, div_self (pow_ne_zero _ (Complex.exp_ne_zero _))]
  dsimp [t]
  rw [norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (norm_sub_le_of_le h h') (by positivity)).trans ?_
  apply le_of_eq
  simp only [div_eq_mul_inv, mul_inv]
  ring

public theorem small_at_first {X l : ℕ} {α β t r u v : ℂ} {a b : ℤ}
    (hx : 1 < (X : ℝ)) (hl : 0 < l) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (eu : u = α * Complex.exp t) (ev : v = β * Complex.exp r)
    (ht : ‖t‖ ≤ 2 / ((l : ℝ) * (X - 1))) (hr : ‖r‖ ≤ 2 / ((l : ℝ) * (X - 1)))
    (hs : 2 * (a.natAbs + b.natAbs) < l) (he : α ^ a * β ^ b = 1) :
    ‖u ^ a * v ^ b - 1‖ ≤ 1 / ((X : ℝ) - 1) := by
  let w : ℂ := a * t + b * r
  have hw : u ^ a * v ^ b = Complex.exp w := by
    dsimp [w]
    rw [eu, ev, mul_zpow, mul_zpow, mul_mul_mul_comm, he, one_mul, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_int_mul]
  have hw0 : w.re = 0 := by
    rw [← Real.exp_eq_one_iff, ← Complex.norm_exp, ← hw, norm_mul, norm_zpow, norm_zpow,
      hu, hv, one_zpow, one_zpow, one_mul]
  have hi : Complex.I * (w.im : ℂ) = w := by
    simpa [hw0, mul_comm] using w.re_add_im
  rw [hw]
  calc
    ‖Complex.exp w - 1‖ ≤ ‖w.im‖ := by
      simpa only [hi] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := w.im)
    _ ≤ ‖w‖ := by rw [Real.norm_eq_abs]; exact w.abs_im_le_norm
    _ ≤ ‖(a : ℂ) * t‖ + ‖(b : ℂ) * r‖ := norm_add_le _ _
    _ ≤ ((a.natAbs : ℝ) + b.natAbs) * (2 / ((l : ℝ) * (X - 1))) := by
      simp only [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
        Int.cast_natCast, add_mul]
      gcongr
    _ ≤ 1 / ((X : ℝ) - 1) := by
      have hp := sub_pos.mpr hx
      have hs' : 2 * ((a.natAbs : ℝ) + b.natAbs) < l := by exact_mod_cast hs
      field_simp
      linarith

private theorem weight_bound {X W c l s : ℕ} (hx : 50 ≤ X) (hw : 11 ≤ W) (hc : c ≤ 5)
    (he : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = c * W ^ l) (hs : 2 * s < l) :
    (c : ℝ) * W ^ s * (1 / ((X : ℝ) - 1)) ^ 2 * 2 ^ 2 < 5 := by
  have hx' : 50 ≤ (X : ℝ) := by exact_mod_cast hx
  have hw' : 11 ≤ (W : ℝ) := by exact_mod_cast hw
  have hc' : (c : ℝ) ≤ 5 := by exact_mod_cast hc
  have hx1 : 0 < (X : ℝ) - 1 := by linarith
  have hpoly : (c : ℝ) * W ^ l < 2 * ((X : ℝ) - 1) ^ 4 := by
    have he' : (X : ℝ) ^ 4 + X ^ 3 + X ^ 2 + X + 1 = (c : ℝ) * W ^ l := by
      exact_mod_cast he
    rw [← he', ← sub_pos]
    obtain ⟨d, hd, hX⟩ := exists_nonneg_add_of_le hx'
    rw [← hX]
    ring_nf
    positivity
  -- Square and use the spare factor of W from 2s < l.
  have h : 4 * (c : ℝ) * W ^ s < 5 * ((X : ℝ) - 1) ^ 2 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg W)
    calc
      (4 * (c : ℝ) * W ^ s) ^ 2 * W = 16 * c * (c * (W : ℝ) ^ (2 * s + 1)) := by
        rw [pow_succ (W : ℝ) (2 * s), mul_comm 2 s, pow_mul]
        ring
      _ ≤ 16 * 5 * (c * (W : ℝ) ^ l) := by
        have hw1 : 1 ≤ (W : ℝ) := by linarith
        gcongr
        exact hs
      _ < 16 * 5 * (2 * ((X : ℝ) - 1) ^ 4) := by gcongr
      _ < (5 * ((X : ℝ) - 1) ^ 2) ^ 2 * W := by
        have hcoeff : (160 : ℝ) < 25 * W := by linarith
        linarith only [mul_lt_mul_of_pos_right hcoeff (pow_pos hx1 4)]
  field_simp
  linarith only [h]

-- A short relation between the two phases at just one of the places.
public theorem five_large {X W c l : ℕ} {z u v : ℂ} (hx : 50 ≤ X) (hw : 11 ≤ W)
    (hc : c = 1 ∨ c = 5) (hl : l.Prime) (hl7 : 7 ≤ l)
    (he : X ^ 4 + X ^ 3 + X ^ 2 + X + 1 = c * W ^ l) (ha : Angles X l z u v) :
    SmallMono c W z u v := by
  have hx' : 1 < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hz := Complex.norm_eq_one_of_pow_eq_one ha.hz.pow_eq_one (by decide)
  obtain ⟨m, hm, hu, hv⟩ := ha.pow
  have hm0 : m = 0 := hm.resolve_left (by omega)
  rw [hm0, pow_zero, one_mul] at hu hv
  obtain ⟨α, t, hα, eu, ht⟩ := exists_phase hx' hl.pos hz hu
  obtain ⟨β, r, hβ, ev, hr⟩ := exists_phase hx' hl.pos (by rw [norm_pow, hz, one_pow]) hv
  obtain ⟨a, b, hab, hs, hrel⟩ := short_relation hl hl7 hα hβ
  refine ⟨0, a, b, hab, ?_⟩
  simp only [mono, pow_zero, one_mul]
  have h₁ := small_at_first hx' hl.pos ha.hu ha.hv eu ev ht hr hs hrel
  have h₂ : ‖v ^ a * (conj u) ^ b - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_zpow, norm_zpow, Complex.norm_conj, ha.hu, ha.hv, one_zpow,
      one_zpow, norm_one]
    norm_num
  apply lt_of_le_of_lt _ (weight_bound hx hw (by omega) he hs)
  gcongr

end MetaMathlibExt.NagellLjunggrenStructure.Internal
