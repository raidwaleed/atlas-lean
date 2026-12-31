/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.PlanMasks
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TransferStrip
import Mathlib.Tactic.Ring

/-!
# Transfer strips for plans with a slot at two

Write the constant term of the residual as `2 d k + c`. The transfer test on
`c - 2 d j` can be shared by every trial with the same remainder. Its dyadic
level repeats after four positions. Shifting by `k` and dropping index zero
ensures that all resulting residuals are strictly negative.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

open Neighbour

namespace Early

def band (d c : ℤ) (direct : Bool) (k width : ℕ) : ℕ :=
  let bits := Mask.union (fun (i : ℕ) =>
    if k = level (c + (-2 * d) * i) direct then Mask.one i else 0) (List.range 4)
  Mask.repeatFrom bits 4 0 width

def strip (S : Stage) (P : Plan) (width : ℕ) (c : ℤ) : ℕ :=
  let d := Receiver.det S.T
  Mask.exclude (Mask.union (fun k =>
    let b := band d c P.directTwo k width
    if b = 0 then 0 else b &&& transferBits S P k width (-2 * d) c) (List.range 4)) (Mask.one 0)

/- The transfer masks indexed by the remainder of the constant term. -/
def strips (S : Stage) (P : Plan) (width : ℕ) : List ℕ :=
  (List.range (2 * Receiver.det S.T).toNat).map fun (c : ℕ) => strip S P width c

private theorem band_sound {d c : ℤ} {direct : Bool} {k width j : ℕ} (hd : 2 ∣ d)
    (h : (band d c direct k width).testBit j = true) : k = level (c + (-2 * d) * j) direct := by
  have hb := Mask.of_repeatFrom h
  rw [zero_add] at hb
  obtain ⟨i, _, hi⟩ := Mask.of_union hb
  split at hi
  next he =>
    rw [Mask.one_iff.mp hi] at he
    have hh : (16 : ℤ) ∣ (c + (-2 * d) * (j : ℤ)) - (c + (-2 * d) * ((j % 4 : ℕ) : ℤ)) := by
      obtain ⟨a,rfl⟩ := hd
      rw [Int.natCast_emod, Nat.cast_ofNat, Int.emod_def]
      exact ⟨-(a * ((j : ℤ) / 4)), by ring⟩
    generalize c + (-2 * d) * (j : ℤ) = g at hh ⊢
    generalize c + (-2 * d) * ((j % 4 : ℕ) : ℤ) = g' at hh he
    rw [he, level, level, show g' % 16 = g % 16 by omega, show g' % 8 = g % 8 by omega,
      show g' % 4 = g % 4 by omega]
  next => simp at hi

theorem strip_sound {S : Stage} {P : Plan} {width c j : ℕ} (he : 2 ∣ S.T.det)
    (h : ((strips S P width)[c]?.getD 0).testBit j = true) :
    0 < j ∧ (Plan.squareDivisor S (c - 2 * Receiver.det S.T * j) ∨
      P.permits (c - 2 * Receiver.det S.T * j)) := by
  have hs := Strip.mask_bit h
  simp only [strip, Receiver.det_eq] at hs
  obtain ⟨hs, hz⟩ := Mask.exclude_iff.mp hs
  refine ⟨Nat.pos_of_ne_zero (fun heq => Bool.false_ne_true
    (hz.symm.trans (Mask.one_iff.mpr heq.symm))), ?_⟩
  obtain ⟨k, _, hk⟩ := Mask.of_union hs
  split at hk
  next => simp at hk
  next =>
    rw [Nat.testBit_and, Bool.and_eq_true] at hk
    have hx := transferBits_sound hk.2 rfl (band_sound he hk.1).le
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg, ← Receiver.det_eq] at hx

end Early

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
