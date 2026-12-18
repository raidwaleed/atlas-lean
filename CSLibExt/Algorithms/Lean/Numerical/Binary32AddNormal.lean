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
import all MathlibExt.Data.Float.Model
import all CSLibExt.Algorithms.Lean.Numerical.FloatModel

/-!
# Rounding of core binary32 addition in the normal range

This module proves `Float32.Model.toRat?_add`: for finite core binary32 encodings `a, b`
representing rationals `x, y` (including subnormals and signed zeros), if
`2^(-126) ≤ |x + y| ≤ (2^24 - 1) * 2^104`, then
`(Float32.Model.add a b).toRat? = some (fl 24 (x + y))`.
-/

@[expose] public section

namespace Float32.Model

open Cslib.Algorithms.Lean.FloatingPoint (fl rne rne_le_of_le le_rne_of_le scaled_bounds
  fl_eq_self two_zpow_pos rounded_shift_eq_rne fl_neg)
open Float.Model (Format UnpackedFloat decreaseExponent_value decreaseExponent_signed_value
  log_nat_mul_two_zpow unpackSign_packComponents sign_ofBitVec_toBitVec)
open Float.Model.UnpackedFloat (Sign ExtendedMantissa shiftToTargetExponent shiftToExponent
  roundWithAccuracy decreaseExponent normalize)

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
  norm_num [hb', UnpackedFloat.unpack, unpackSign_packComponents, sign_ofBitVec_toBitVec,
    hbmax, hbzero, Format.exponentBias]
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
        (UnpackedFloat.unpackMantissa (spec := Format.binary32) f.toBits.toBitVec).toNat =
        8388608 +
          (UnpackedFloat.unpackMantissa (spec := Format.binary32) f.toBits.toBitVec).toNat := by
      simpa using (Nat.two_pow_add_eq_or_of_lt (i := 23) hmv 1).symm
    norm_num [BitVec.toNat_append, Nat.shiftLeft_eq, Format.exponentBias, hor]
    omega

private theorem toRat?_pack_subnormal32 (s : Sign) (m : Nat) (hm : 0 < m) (hhi : m < 2 ^ 23) :
    (Float32.Model.pack (.finite s m (-149) hm)).toRat? =
      some ((s.apply m : ℚ) * 2 ^ (-149 : ℤ)) := by
  have hlog : m.log2 + 1 ≠ 24 := by
    have hh : m.log2 < 23 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_lt_of_lt_pow hm.ne' hhi
    omega
  have hz : BitVec.ofNat 23 m ≠ 0#23 := by
    intro h
    have hh := congrArg BitVec.toNat h
    have hmzero : m = 0 := by
      simpa only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt hhi] using hh
    exact hm.ne' hmzero
  rw [toRat?_eq]
  norm_num [Float32.Model.unpack, Float32.Model.pack, UnpackedFloat.pack, UnpackedFloat.unpack,
    Format.exponentBias, Format.mantissaBits, hlog, hz, Nat.mod_eq_of_lt hhi,
    unpackSign_packComponents, sign_ofBitVec_toBitVec]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg m) (by exact_mod_cast hhi)]

private theorem toRat?_pack_decoded32 (f : Float32.Model) (s : Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (hu : f.unpack = .finite s m e hm) :
    (Float32.Model.pack (.finite s m e hm)).toRat? = some ((s.apply m : ℚ) * 2 ^ e) := by
  obtain ⟨hmhi, helo, hehi, hn⟩ := unpack_finite_bounds32 f s m e hm hu
  by_cases hmlo : 2 ^ 23 ≤ m
  · exact toRat?_pack_normal32 s m e hm hmlo hmhi helo hehi
  · have he : e = -149 := hn.resolve_left hmlo
    subst e
    exact toRat?_pack_subnormal32 s m hm (by omega)

private theorem decreaseExponent_mantissa_ge32 (m : Nat) (e target : Int) (hm : 0 < m)
    (ht : target ≤ (m.log2 : Int) + e - 23) :
    2 ^ 23 ≤ (decreaseExponent m e target).1 := by
  have hn : 23 ≤ m.log2 + (e - target).toNat := by omega
  have hpow : 2 ^ 23 ≤ 2 ^ (m.log2 + (e - target).toNat) :=
    Nat.pow_le_pow_right (by decide) hn
  have hbase : 2 ^ m.log2 ≤ m := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hm.ne'
  simp only [decreaseExponent, Nat.shiftLeft_eq]
  rw [pow_add] at hpow
  exact hpow.trans (Nat.mul_le_mul_right _ hbase)

private theorem normal_exponent_bounds32 (m : Nat) (hm : 0 < m) (e : Int)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ m * (2 : ℚ) ^ e)
    (hhi : (m : ℚ) * 2 ^ e ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    -149 ≤ (m.log2 : Int) + e - 23 ∧ (m.log2 : Int) + e - 23 ≤ 104 := by
  have hp : (0 : ℚ) < m * (2 : ℚ) ^ e :=
    mul_pos (by exact_mod_cast hm) (two_zpow_pos e)
  have hlog := log_nat_mul_two_zpow m hm e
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
    have htarget :
        Format.binary32.targetExponent (Float.Model.totalExponent (2 ^ 24) t) = t + 1 := by
      norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent,
        Float.Model.totalExponent]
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
    have htarget :
        Format.binary32.targetExponent (Float.Model.totalExponent em.roundedMantissa t) = t := by
      norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent,
        Float.Model.totalExponent, hlog]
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
  have htarget : Format.binary32.targetExponent (Float.Model.totalExponent m e) = t := by
    norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent,
      Float.Model.totalExponent]
    omega
  have hshift : shiftToTargetExponent Format.binary32 m e .exact = (em, t) := by
    simp only [shiftToTargetExponent, htarget, shiftToExponent]
    have hn : (t - e).toNat = n := by dsimp [t]; omega
    rw [hn]
  have hscale : x / 2 ^ t = (m : ℚ) / 2 ^ n := by
    dsimp [x, t]
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
    field_simp
  have hulp : Cslib.Algorithms.Lean.FloatingPoint.ulpExp 24 x = t := by
    rw [Cslib.Algorithms.Lean.FloatingPoint.ulpExp, abs_of_pos hxpos,
      log_nat_mul_two_zpow m hmpos e]
    norm_num
    omega
  have hr : (em.roundedMantissa : Int) = rne (x / 2 ^ t) := by
    rw [hscale]
    exact rounded_shift_eq_rne m n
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
  cases s <;> simp only [Sign.apply, Int.cast_neg, Int.cast_natCast, neg_mul, fl_neg]
  · rw [hfl]
  · rw [hfl]

private theorem round_normal32 (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ m * (2 : ℚ) ^ e)
    (hhi : (m : ℚ) * 2 ^ e ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    (Float32.Model.pack (UnpackedFloat.round Format.binary32 s m e)).toRat? =
      some (fl 24 ((s.apply m : ℚ) * 2 ^ e)) := by
  let t := Format.binary32.targetExponent (Float.Model.totalExponent m e)
  let dm := decreaseExponent m e t
  obtain ⟨he, -⟩ := normal_exponent_bounds32 m hm e hlo hhi
  have ht : t ≤ (m.log2 : Int) + e - 23 := by
    dsimp [t]
    norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent,
      Float.Model.totalExponent]
    omega
  have hm' : 2 ^ 23 ≤ dm.1 := decreaseExponent_mantissa_ge32 m e t hm ht
  have hv : (dm.1 : ℚ) * 2 ^ dm.2 = (m : ℚ) * 2 ^ e :=
    decreaseExponent_value m e t
  have hs : (s.apply dm.1 : ℚ) * 2 ^ dm.2 = (s.apply m : ℚ) * 2 ^ e := by
    cases s <;> simp only [Sign.apply, Int.cast_neg, Int.cast_natCast, neg_mul]
    · exact congrArg Neg.neg hv
    · exact hv
  have h := roundWithAccuracy_normal32 s dm.1 dm.2 hm'
    (by simpa only [hv] using hlo) (by simpa only [hv] using hhi)
  rw [hs] at h
  simpa only [UnpackedFloat.round, dm, t] using h

private theorem toRat?_pack_normalize32 (m : Int) (e : Int) (zs : Sign)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ |(m : ℚ) * 2 ^ e|)
    (hhi : |(m : ℚ) * 2 ^ e| ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    (Float32.Model.pack (normalize Format.binary32 m e zs)).toRat? =
      some (fl 24 ((m : ℚ) * 2 ^ e)) := by
  rcases lt_trichotomy m 0 with hn | hz | hp
  · have hm : 0 < (-m).toNat := by omega
    have hc : ((-m).toNat : ℚ) = -(m : ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -m))
    have hv : |(m : ℚ) * 2 ^ e| = ((-m).toNat : ℚ) * 2 ^ e := by
      rw [hc, abs_of_neg (mul_neg_of_neg_of_pos (by exact_mod_cast hn) (two_zpow_pos e))]
      ring
    have hs : (Sign.negative.apply (-m).toNat : ℚ) * 2 ^ e = (m : ℚ) * 2 ^ e := by
      simp only [Sign.apply, Int.cast_neg, Int.cast_natCast, hc, neg_neg]
    have hr := round_normal32 .negative (-m).toNat e hm (by rwa [← hv]) (by rwa [← hv])
    rw [hs] at hr
    simpa only [normalize, Int.compare_eq_lt.mpr hn] using hr
  · subst m
    simp only [Int.cast_zero, zero_mul, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  · have hm : 0 < m.toNat := by omega
    have hc : (m.toNat : ℚ) = (m : ℚ) := by
      exact_mod_cast (Int.toNat_of_nonneg hp.le)
    have hv : |(m : ℚ) * 2 ^ e| = (m.toNat : ℚ) * 2 ^ e := by
      rw [hc, abs_of_pos (mul_pos (by exact_mod_cast hp) (two_zpow_pos e))]
    have hr := round_normal32 .positive m.toNat e hm (by rwa [← hv]) (by rwa [← hv])
    simpa only [normalize, Int.compare_eq_gt.mpr hp, Sign.apply, Int.cast_natCast, hc] using hr

private theorem fl_decoded32 (f : Float32.Model) (s : Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (hu : f.unpack = .finite s m e hm) :
    fl 24 ((s.apply m : ℚ) * 2 ^ e) = (s.apply m : ℚ) * 2 ^ e := by
  have hb := (unpack_finite_bounds32 f s m e hm hu).1
  apply fl_eq_self (by decide)
  refine ⟨s.apply m, e, ?_, rfl⟩
  cases s <;> simpa [Sign.apply] using (show (m : ℤ) < 2 ^ 24 by exact_mod_cast hb)

/-- **Binary32 addition rounds the exact sum in the normal range.** Suppose finite core binary32
encodings $a,b$ represent rationals $x,y$; they may be subnormal encodings or signed zeros. If
$2^{-126} \le |x+y| \le (2^{24}-1)2^{104}$, then core binary32 addition represents $x+y$ rounded
to 24 significant bits, to nearest with ties to even. The bounds apply to the exact sum. -/
public theorem toRat?_add (a b : Float32.Model) (x y : ℚ)
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ |x + y|)
    (hhi : |x + y| ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    (Float32.Model.add a b).toRat? = some (fl 24 (x + y)) := by
  rw [toRat?_eq] at ha hb
  cases hua : a.unpack <;> cases hub : b.unpack <;>
    simp only [hua, hub] at ha hb <;> try contradiction
  all_goals
    simp only [Option.some.injEq] at ha hb
    subst x
    subst y
  case zero.zero s₁ s₂ =>
    simp only [zero_add, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  case zero.finite s₁ s₂ m e hm =>
    have hv := toRat?_pack_decoded32 b s₂ m e hm hub
    have hf := fl_decoded32 b s₂ m e hm hub
    simpa only [Float32.Model.add, hua, hub, UnpackedFloat.add, zero_add, hf] using hv
  case finite.zero s₁ m e hm s₂ =>
    have hv := toRat?_pack_decoded32 a s₁ m e hm hua
    have hf := fl_decoded32 a s₁ m e hm hua
    simpa only [Float32.Model.add, hua, hub, UnpackedFloat.add, add_zero, hf] using hv
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    let t := min e₁ e₂
    let M :=
      s₁.apply (decreaseExponent m₁ e₁ t).1 + s₂.apply (decreaseExponent m₂ e₂ t).1
    have hv : (M : ℚ) * 2 ^ t =
        (s₁.apply m₁ : ℚ) * 2 ^ e₁ + (s₂.apply m₂ : ℚ) * 2 ^ e₂ := by
      dsimp [M]
      rw [Int.cast_add, add_mul,
        decreaseExponent_signed_value s₁ m₁ e₁ t (min_le_left _ _),
        decreaseExponent_signed_value s₂ m₂ e₂ t (min_le_right _ _)]
    have h := toRat?_pack_normalize32 M t .positive (by rwa [hv]) (by rwa [hv])
    rw [hv] at h
    simpa only [Float32.Model.add, hua, hub, UnpackedFloat.add, M, t] using h

end Float32.Model
