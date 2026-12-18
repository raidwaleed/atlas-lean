/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.Data.Rat.Floor
public import MathlibExt.Data.Float.Model32
import all CSLibExt.Algorithms.Lean.Numerical.FloatModel
import all MathlibExt.Data.Float.Model

/-!
# Rounding of core binary32 multiplication in the normal range

This module proves `Float32.Model.toRat?_mul`: for two finite core binary32 encodings whose exact
rational product lies in the inclusive normal range $[2^{-126}, (2^{24}-1)2^{104}]$, core binary32
multiplication returns a finite encoding whose rational value equals `fl 24 (x * y)`.
-/

namespace Float32.Model

open Cslib.Algorithms.Lean.FloatingPoint (fl rne ulpExp two_zpow_pos scaled_bounds
  le_rne_of_le rne_le_of_le)
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat

private theorem normal_exponent_bounds32 (m : Nat) (hm : 0 < m) (e : Int)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ m * (2 : ℚ) ^ e)
    (hhi : (m : ℚ) * 2 ^ e ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    -149 ≤ (m.log2 : ℤ) + e - 23 ∧ (m.log2 : ℤ) + e - 23 ≤ 104 := by
  have hp : (0 : ℚ) < m * (2 : ℚ) ^ e :=
    mul_pos (by exact_mod_cast hm) (two_zpow_pos e)
  have hlog := Float.Model.log_nat_mul_two_zpow m hm e
  have h₁ := (Int.zpow_le_iff_le_log (by decide : 1 < 2) hp).mp hlo
  have hbound : (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ) < (2 : ℚ) ^ (128 : ℤ) := by
    calc (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ) <
        2 ^ (24 : ℕ) * (2 : ℚ) ^ (104 : ℤ) :=
          mul_lt_mul_of_pos_right (by norm_num) (two_zpow_pos _)
      _ = (2 : ℚ) ^ (128 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
        rfl
  have h₂ := (Int.lt_zpow_iff_log_lt (by decide : 1 < 2) hp).mp (hhi.trans_lt hbound)
  rw [hlog] at h₁ h₂
  omega

private theorem toRat?_pack_normal32 (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hlo : 2 ^ 23 ≤ m) (hhi : m < 2 ^ 24) (he₁ : -149 ≤ e) (he₂ : e ≤ 104) :
    (Float32.Model.pack (.finite s m e hm)).toRat? = some ((s.apply m : ℚ) * 2 ^ e) := by
  have hlog : m.log2 = 23 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  have hbmax : BitVec.ofNat 8 (e + 127 + 23).toNat ≠ -1#8 := by
    intro h
    have ht := congrArg BitVec.toNat h
    norm_num at ht
    omega
  have hbzero : BitVec.ofNat 8 (e + 127 + 23).toNat ≠ 0#8 := by
    intro h
    have ht := congrArg BitVec.toNat h
    norm_num at ht
    omega
  rw [toRat?_eq]
  simp only [Float32.Model.unpack, Float32.Model.pack, UInt32.toBitVec_ofBitVec,
    UnpackedFloat.pack, hlog, Format.binary32, Format.exponentBias, Format.mantissaBits]
  have hb' : ¬255 ≤ (e + 127 + 23).toNat := by omega
  norm_num [hb', UnpackedFloat.unpack, Float.Model.unpackSign_packComponents,
    Float.Model.sign_ofBitVec_toBitVec, hbmax, hbzero, Format.exponentBias]
  have hor : 8388608 ||| m % 8388608 = 8388608 + m % 8388608 := by
    simpa using (Nat.two_pow_add_eq_or_of_lt
      (i := 23) (Nat.mod_lt m (by decide : 0 < 2 ^ 23)) 1).symm
  have hm' : 8388608 ||| m % 8388608 = m := by
    rw [hor]
    norm_num at hlo hhi
    omega
  have he' : max (e + 127 + 23) 0 % 256 - 150 = e := by omega
  rw [hm', he']

private theorem unpack_finite_bounds32 (f : Float32.Model) (s : Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (hu : f.unpack = .finite s m e hm) :
    m < 2 ^ 24 ∧ -149 ≤ e ∧ e ≤ 104 ∧ (2 ^ 23 ≤ m ∨ e = -149) := by
  have hmv : (UnpackedFloat.unpackMantissa (spec := Format.binary32) f.toBits.toBitVec).toNat <
      2 ^ 23 := BitVec.isLt _
  have hev : (UnpackedFloat.unpackExponent (spec := Format.binary32) f.toBits.toBitVec).toNat <
      256 := BitVec.isLt _
  unfold Float32.Model.unpack UnpackedFloat.unpack at hu
  dsimp only at hu
  split_ifs at hu <;> cases hu
  · rename_i hmax hz hn
    norm_num [hz, Format.exponentBias]
    omega
  · rename_i hmax hz
    rw [← BitVec.toNat_inj] at hmax hz
    norm_num at hmax hz
    have hor : 8388608 |||
        (unpackMantissa (spec := Format.binary32) f.toBits.toBitVec).toNat =
        8388608 + (unpackMantissa (spec := Format.binary32) f.toBits.toBitVec).toNat := by
      simpa using (Nat.two_pow_add_eq_or_of_lt (i := 23) hmv 1).symm
    norm_num [BitVec.toNat_append, Nat.shiftLeft_eq, Format.exponentBias, hor]
    omega

private theorem roundWithAccuracy_toRat?_of_shift32 (s : Sign) (m : Nat) (e : Int)
    (em : ExtendedMantissa) (t : Int)
    (hshift : shiftToTargetExponent Format.binary32 m e .exact = (em, t))
    (hrlo : 2 ^ 23 ≤ em.roundedMantissa) (hrhi : em.roundedMantissa ≤ 2 ^ 24)
    (htlo : -149 ≤ t) (hthi : t ≤ 104)
    (hcarry : em.roundedMantissa = 2 ^ 24 → t < 104) :
    (Float32.Model.pack (roundWithAccuracy Format.binary32 s m e .exact)).toRat? =
      some ((s.apply em.roundedMantissa : ℚ) * 2 ^ t) := by
  by_cases hc : em.roundedMantissa = 2 ^ 24
  · have ht : t + 1 ≤ 104 := by have := hcarry hc; omega
    have htarget : Format.binary32.targetExponent (totalExponent (2 ^ 24) t) = t + 1 := by
      norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent, totalExponent]
      omega
    have hsecond : shiftToTargetExponent Format.binary32 em.roundedMantissa t .exact =
        (ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 23) .exact, t + 1) := by
      simp only [hc, shiftToTargetExponent, htarget, shiftToExponent]
      have hsub : (t + 1 - t).toNat = 1 := by omega
      rw [hsub]
      rfl
    have hnz : (2 ^ 23 : Nat) ≠ 0 := pow_ne_zero _ (by decide)
    simp only [roundWithAccuracy, hshift, hsecond, ExtendedMantissa.ofMantissaAndAccuracy,
      hnz, dite_false]
    trans some ((s.apply (2 ^ 23) : ℚ) * 2 ^ (t + 1))
    · exact toRat?_pack_normal32 s (2 ^ 23) (t + 1) (by decide) (by decide) (by decide)
        (by omega) ht
    rw [hc]
    cases s <;> simp [Sign.apply, zpow_add₀ (by decide : (2 : ℚ) ≠ 0)] <;> ring
  · have hrlt : em.roundedMantissa < 2 ^ 24 := by omega
    have hrpos : 0 < em.roundedMantissa := by omega
    have hlog : em.roundedMantissa.log2 = 23 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_eq_of_pow_le_of_lt_pow hrlo hrlt
    have htarget : Format.binary32.targetExponent (totalExponent em.roundedMantissa t) = t := by
      norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent, totalExponent, hlog]
      omega
    have hsecond : shiftToTargetExponent Format.binary32 em.roundedMantissa t .exact =
        (ExtendedMantissa.ofMantissaAndAccuracy em.roundedMantissa .exact, t) := by
      simp only [shiftToTargetExponent, htarget, shiftToExponent, sub_self, Int.toNat_zero]
      change (Nat.repeat ExtendedMantissa.shiftRightOne 0 _, t + 0) = _
      simp only [Nat.repeat, add_zero]
    simp only [roundWithAccuracy, hshift, hsecond, ExtendedMantissa.ofMantissaAndAccuracy,
      hrpos.ne', dite_false]
    exact toRat?_pack_normal32 s _ t hrpos hrlo hrlt htlo hthi

private theorem roundWithAccuracy_normal32 (s : Sign) (m : Nat) (e : Int)
    (hm : 2 ^ 23 ≤ m)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ m * (2 : ℚ) ^ e)
    (hhi : (m : ℚ) * 2 ^ e ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    (Float32.Model.pack (roundWithAccuracy Format.binary32 s m e .exact)).toRat? =
      some (fl 24 ((s.apply m : ℚ) * 2 ^ e)) := by
  have hmpos : 0 < m := by omega
  have hlogge : 23 ≤ m.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) hm
  let n := m.log2 - 23
  let t : Int := e + n
  let em := ExtendedMantissa.ofMantissaAndAccuracy m .exact >>> n
  let x : ℚ := m * (2 : ℚ) ^ e
  have hxpos : 0 < x := mul_pos (by exact_mod_cast hmpos) (two_zpow_pos e)
  have htexp : t = (m.log2 : Int) + e - 23 := by dsimp [t, n]; omega
  obtain ⟨htlo, hthi⟩ := normal_exponent_bounds32 m hmpos e hlo hhi
  rw [← htexp] at htlo hthi
  have htarget : Format.binary32.targetExponent (totalExponent m e) = t := by
    norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent, totalExponent]
    omega
  have hshift : shiftToTargetExponent Format.binary32 m e .exact = (em, t) := by
    simp only [shiftToTargetExponent, htarget, shiftToExponent]
    have hn : (t - e).toNat = n := by dsimp [t]; omega
    rw [hn]
  have hscale : x / 2 ^ t = (m : ℚ) / 2 ^ n := by
    dsimp [x, t]
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
    field_simp
  have hulp : ulpExp 24 x = t := by
    rw [ulpExp, abs_of_pos hxpos, Float.Model.log_nat_mul_two_zpow m hmpos e]
    norm_num
    omega
  have hr : (em.roundedMantissa : Int) = rne (x / 2 ^ t) := by
    rw [hscale]
    exact Cslib.Algorithms.Lean.FloatingPoint.rounded_shift_eq_rne m n
  have hb := scaled_bounds (p := 24) (by decide) hxpos.ne'
  rw [hulp, abs_of_pos (div_pos hxpos (two_zpow_pos t))] at hb
  have hrlo : 2 ^ 23 ≤ em.roundedMantissa := by
    have h : ((2 ^ 23 : Nat) : Int) ≤ em.roundedMantissa := by
      rw [hr]
      apply le_rne_of_le
      exact_mod_cast hb.1
    exact_mod_cast h
  have hrhi : em.roundedMantissa ≤ 2 ^ 24 := by
    have h : (em.roundedMantissa : Int) ≤ ((2 ^ 24 : Nat) : Int) := by
      rw [hr]
      apply rne_le_of_le
      exact_mod_cast hb.2.le
    exact_mod_cast h
  have hcarry : em.roundedMantissa = 2 ^ 24 → t < 104 := by
    intro hc
    by_contra hn
    have ht : t = 104 := by omega
    have hs : x / 2 ^ t ≤ ((2 ^ 24 - 1 : Int) : ℚ) := by
      rw [div_le_iff₀ (two_zpow_pos t), ht]
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hhi
    have hh := rne_le_of_le hs
    rw [← hr, hc] at hh
    norm_num at hh
  rw [roundWithAccuracy_toRat?_of_shift32 s m e em t hshift hrlo hrhi htlo hthi hcarry]
  have hfl : fl 24 x = (em.roundedMantissa : ℚ) * 2 ^ t := by
    rw [fl, hulp, ← hr]
    simp
  cases s <;>
    simp only [Sign.apply, Int.cast_neg, Int.cast_natCast, neg_mul,
      Cslib.Algorithms.Lean.FloatingPoint.fl_neg]
  · rw [hfl]
  · rw [hfl]

/-- **Binary32 multiplication rounds the exact product in the normal range.** Suppose finite
core binary32 encodings $a,b$ represent rationals $x,y$. The inputs need not be normal.
If $2^{-126} \le |xy| \le (2^{24}-1)2^{104}$, core binary32 multiplication represents $xy$
rounded to 24 significant bits, to nearest with ties to even. Both bounds concern the exact
product and are inclusive. -/
public theorem toRat?_mul (a b : Float32.Model) (x y : ℚ)
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ |x * y|)
    (hhi : |x * y| ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    (Float32.Model.mul a b).toRat? = some (fl 24 (x * y)) := by
  rw [toRat?_eq] at ha hb
  cases ha' : a.unpack <;> cases hb' : b.unpack <;>
    simp only [ha', hb'] at ha hb <;> try contradiction
  all_goals
    simp only [Option.some.injEq] at ha hb
    subst x
    subst y
  case zero.zero s₁ s₂ =>
    simp only [zero_mul, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  case zero.finite s₁ s₂ m e hm =>
    simp only [zero_mul, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  case finite.zero s₁ m e hm s₂ =>
    simp only [mul_zero, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    have hv := Float.Model.mul_signed_value s₁ s₂ m₁ m₂ e₁ e₂
    have hl : (2 : ℚ) ^ (-126 : ℤ) ≤ (m₁ * m₂ : Nat) * (2 : ℚ) ^ (e₁ + e₂) := by
      rw [← Float.Model.abs_sign_value (s₁ * s₂), hv]
      exact hlo
    have hh : ((m₁ * m₂ : Nat) : ℚ) * (2 : ℚ) ^ (e₁ + e₂) ≤
        (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ) := by
      rw [← Float.Model.abs_sign_value (s₁ * s₂), hv]
      exact hhi
    have hmlo : 2 ^ 23 ≤ m₁ * m₂ := by
      by_contra hsmall
      have hsmall' : m₁ * m₂ < 2 ^ 23 := by omega
      have h₁ := (unpack_finite_bounds32 a s₁ m₁ e₁ hm₁ ha').2.2.2
      have h₂ := (unpack_finite_bounds32 b s₂ m₂ e₂ hm₂ hb').2.2.2
      have hm₁le : m₁ ≤ m₁ * m₂ := Nat.le_mul_of_pos_right _ hm₂
      have hm₂le : m₂ ≤ m₁ * m₂ := Nat.le_mul_of_pos_left _ hm₁
      have he₁ : e₁ = -149 := h₁.resolve_left (by omega)
      have he₂ : e₂ = -149 := h₂.resolve_left (by omega)
      have hsmallRat : ((m₁ * m₂ : Nat) : ℚ) < 2 ^ (23 : ℕ) := by exact_mod_cast hsmall'
      have hprod : ((m₁ * m₂ : Nat) : ℚ) * (2 : ℚ) ^ (-298 : ℤ) <
          (2 : ℚ) ^ (-126 : ℤ) := by
        calc ((m₁ * m₂ : Nat) : ℚ) * (2 : ℚ) ^ (-298 : ℤ) <
            (2 : ℚ) ^ (23 : ℕ) * (2 : ℚ) ^ (-298 : ℤ) :=
              mul_lt_mul_of_pos_right hsmallRat (two_zpow_pos _)
          _ = (2 : ℚ) ^ (-275 : ℤ) := by
            rw [← zpow_natCast, ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
            rfl
          _ < (2 : ℚ) ^ (-126 : ℤ) :=
            zpow_right_strictMono₀ (by decide : (1 : ℚ) < 2) (by decide)
      rw [he₁, he₂] at hl
      exact (not_lt_of_ge hl) hprod
    have h := roundWithAccuracy_normal32 (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) hmlo hl hh
    rw [hv] at h
    simpa only [Float32.Model.mul, ha', hb', UnpackedFloat.mul] using h

end Float32.Model
