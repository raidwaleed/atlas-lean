/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TransferMask
import Mathlib.Tactic.LinearCombination

/-!
# Progressions with noninvertible steps at auxiliary primes

On the progression of multiples of a fixed factor some of the prescribed primes
divide the step. At such a prime it suffices to test the constant coefficient once.
For the separate square-divisor alternative only invertible steps are used.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Mask

/- A square test at a single residue. -/
def squareAt (s c : ℤ) : Bool :=
  let p := s.natAbs
  (squares p 1 (decide (¬ 0 < s))).testBit (c % p).toNat

private theorem squareAt_sound {s c : ℤ} (hs : 0 < s.natAbs) (h : squareAt s c = true) :
    Pass s c := by
  obtain ⟨t, he, hn⟩ := square_hit hs h
  rw [one_mul] at he
  exact signed_square (Int.modEq_iff_dvd.mp he) hn

/- Include constant congruences as well as those with invertible linear coefficient. -/
def possiblyConstant (s d c : ℤ) (width : ℕ) : ℕ :=
  if s ∣ d then
    if 0 < s.natAbs ∧ squareAt s c = true then interval width else 0
  else signed s d c width

private theorem possiblyConstant_sound {s d c : ℤ} {width j : ℕ}
    (h : (possiblyConstant s d c width).testBit j = true) : Pass s (c + d * j) := by
  unfold possiblyConstant at h
  split at h
  next hd =>
    split at h
    next hh =>
      obtain ⟨hn, u, hu⟩ := squareAt_sound hh.1 hh.2
      have hmul := hd.mul_right (j : ℤ)
      refine ⟨?_, u, ?_⟩
      · exact hn.imp_right fun h' hsum => h' (by simpa using dvd_sub hsum hmul)
      · rw [add_sub_right_comm]
        exact dvd_add hu hmul
    next => simp at h
  next => exact signed_sound h

/- The full list of available transfer rules on an arithmetic progression. -/
def along (S : Stage) (D d c : ℤ) (width : ℕ) : ℕ :=
  union (fun r => inter width (fun s => possiblyConstant s d c width) r) S.rules |||
    union (fun l => direct D l d c width) S.direct

theorem along_sound {S : Stage} {D d c : ℤ} {width j : ℕ}
    (h : (along S D d c width).testBit j = true) : transfers S D (c + d * j) := by
  rw [along, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨r, hr, hh⟩ := of_union h
    refine ⟨1, by decide, isCoprime_one_left, by simp, Or.inr ⟨rfl, r, hr, ?_⟩⟩
    exact fun s hs => possiblyConstant_sound (of_inter hh s hs)
  · obtain ⟨l, hl, hh⟩ := of_union h
    exact direct_sound hl hh

end NumberTheory.QuadraticForms.Internal.Mask
