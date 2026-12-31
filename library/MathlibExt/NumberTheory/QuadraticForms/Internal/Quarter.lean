/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TailSide
public import MathlibExt.NumberTheory.QuadraticForms.Internal.PullMask
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The finite interval of a divisibility branch, split modulo four

For an odd factor `f` and a target congruent to `a`, the quotient is congruent
to `a f` modulo four. This gives a single progression on which the dyadic test
is constant. Pull the local conditions back to this progression and drop only
indices excluded by squarefreeness or the chosen branch.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open Neighbour

structure Quarter where
  factor : ℕ
  base : ℕ
  width : ℕ

namespace Quarter

def value (Q : Quarter) (j : ℕ) := Q.factor * (Q.base + 4 * j)

def slice (f a top : ℕ) : Quarter :=
  let lo := 5000 / f + 1
  let base := lo + ((a * f % 4 + 4 - lo % 4) % 4)
  let hi := (top - 1) / f + 1
  ⟨f, base, (hi + 3 - base) / 4⟩

theorem index {f a top m : ℕ} (hf : 0 < f) (ho : f * f % 4 = 1) (hd : f ∣ m)
    (ha : m % 4 = a) (hm : 5000 < m) (ht : m < top) :
    ∃ j < (slice f a top).width, (slice f a top).value j = m := by
  obtain ⟨n, rfl⟩ := hd
  have hlo : 5000 / f < n := by rw [Nat.div_lt_iff_lt_mul hf, mul_comm]; exact hm
  have hhi : n ≤ (top - 1) / f := by rw [Nat.le_div_iff_mul_le hf, mul_comm]; omega
  have hr : a * f % 4 = n % 4 := by
    rw [← ha, Nat.mod_mul_mod, mul_right_comm, Nat.mul_mod (f * f), ho, one_mul, Nat.mod_mod]
  let b := 5000 / f + 1 + ((a * f % 4 + 4 - (5000 / f + 1) % 4) % 4)
  refine ⟨(n - b) / 4, ?_, ?_⟩
  · dsimp only [slice, b]
    omega
  · apply congrArg (f * ·)
    dsimp only [slice, b]
    omega

def ban (Q : Quarter) (d : ℕ) : ℕ := Mask.affine d (fun _ => Mask.one 0) 4 Q.base Q.width

def forbidden (Q : Quarter) (R : Part) (p : ℕ) : ℕ :=
  if 1 < p then Q.ban (if p ∣ Q.factor ∨ p ∈ R.omitted then p else p * p) else 0

def need (Q : Quarter) (R : Part) : ℕ :=
  Mask.exclude (Mask.interval Q.width) (Mask.union (Q.forbidden R) factors)

variable {Q : Quarter} {R : Part} {j : ℕ}

private theorem ban_sound {d : ℕ} (h : (Q.ban d).testBit j = true) : d ∣ Q.base + 4 * j := by
  obtain ⟨hd, hinv, hb⟩ := Mask.affine_sound h
  have hz := congrArg (fun x : ℕ => (x : ℤ)) (Mask.one_iff.mp hb)
  simp only [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hd.ne')),
    Nat.cast_zero] at hz
  have hh := Int.dvd_of_emod_eq_zero hz.symm
  apply Int.natCast_dvd_natCast.mp
  push_cast
  convert dvd_sub (hh.mul_left 4) (hinv.mul_right (Q.base : ℤ)) using 1
  ring

theorem need_bit (hj : j < Q.width) (hp : R.fits (Q.value j)) (hs : Squarefree (Q.value j)) :
    (Q.need R).testBit j = true := by
  refine Mask.exclude_iff.mpr ⟨Mask.interval_iff.mpr hj, Bool.eq_false_iff.mpr ?_⟩
  intro h
  obtain ⟨p, _, ht⟩ := Mask.of_union h
  unfold forbidden at ht
  split at ht
  next hpos =>
    have hne : ¬p * p ∣ Q.value j := fun he => hpos.ne' (Nat.isUnit_iff.mp (hs p he))
    split at ht
    next hc =>
      have hd := ban_sound ht
      rcases hc with hdiv | hmem
      · exact hne (mul_dvd_mul hdiv hd)
      · exact hp.2 p hmem (hd.mul_left Q.factor)
    next => exact hne ((ban_sound ht).mul_left Q.factor)
  next => simp at ht

def localBits (Q : Quarter) (B : LocalBlock) (q : ℕ) (A : Extension) (L : ℕ) (w : ℤ) : ℕ :=
  if localCheck B q A L w then Mask.interval Q.width else
    let bits := B.localMask A w L
    let k := Mask.inv L 4
    if bits ≠ 0 ∧ 0 < L ∧ (L : ℤ) ∣ 4 * k - 1 then
      Mask.shift (Mask.pull bits L (4 * Q.factor)) L (k * Q.base) Q.width
    else 0

private theorem lifted {L : ℕ} {k : ℤ} (hl : 0 < L) (hk : (L : ℤ) ∣ 4 * k - 1) :
    4 * Q.factor * (j + (k * Q.base % L).toNat) % L = Q.value j % L := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod]
  apply Int.modEq_iff_dvd.mpr
  unfold value
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hl.ne')), Int.emod_def]
  obtain ⟨a, ha⟩ := hk
  refine ⟨4 * (Q.factor : ℤ) * (k * Q.base / L) - (Q.factor : ℤ) * Q.base * a, ?_⟩
  linear_combination -(Q.factor : ℤ) * Q.base * ha

theorem localBits_sound {B : LocalBlock} {P : Plan} {q L : ℕ} {A : Extension} {w : ℤ}
    (hb : Ready B P q) (ha : A.T = B.keys.stage.T) (hs : Squarefree (Q.value j))
    (h : (Q.localBits B q A L w).testBit j = true) :
    A.locallySoluble (Q.value j) w ∧ A.uniqueMark w := by
  simp only [localBits] at h
  split at h
  next hc => exact hb.local_sound ha hs hc
  next =>
    split at h
    next hh =>
      have hv := Mask.of_repeatFrom h
      rw [add_comm] at hv
      have hl := Mask.pull_sound hv
      rw [lifted hh.2.1 hh.2.2] at hl
      exact LocalBlock.local_sound hb.valid ha hl
    next => simp at h

end Quarter

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
