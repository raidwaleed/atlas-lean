/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.AffineTransfer
public import MathlibExt.NumberTheory.QuadraticForms.Internal.DivisorSplit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Restricting a local mask to a progression of multiples

For an invertible stride it is enough to move the missing bits by the inverse
permutation. Running out of steps discards the whole mask, which is conservative.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Mask

def avoid (L : ℕ) (k : ℤ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, missing =>
    if missing = 0 then interval L else
      let j := Nat.log2 missing
      let tail := exclude missing (one j)
      exclude (avoid L k fuel tail) (one ((k * j % L).toNat))

private theorem avoid_sound {L fuel missing i j : ℕ} {k : ℤ}
    (h : (avoid L k fuel missing).testBit i = true)
    (he : (k * j % L).toNat = i) : missing.testBit j = false := by
  induction fuel generalizing missing with
  | zero => simp [avoid] at h
  | succ fuel ih =>
    rw [avoid] at h
    split at h
    next hz => simp [hz]
    next =>
      obtain ⟨ha,hb⟩ := exclude_iff.mp h
      have hne : Nat.log2 missing ≠ j := by
        intro hlog
        rw [hlog, he] at hb
        exact Bool.false_ne_true (hb.symm.trans (one_iff.mpr rfl))
      have hm := ih ha
      apply Bool.eq_false_iff.mpr
      intro hx
      have ht := exclude_iff.mpr ⟨hx, Bool.eq_false_iff.mpr (mt one_iff.mp hne)⟩
      exact Bool.false_ne_true (hm.symm.trans ht)

/- Pull back a mask of period `L` by multiplication by `f`. -/
def pull (b L f : ℕ) : ℕ :=
  let k := inv L f
  if f = 1 then b else if 0 < L ∧ (L : ℤ) ∣ k * f - 1 then
    avoid L k (L+1) (exclude (interval L) b)
  else 0

private theorem inverse_index {f L i : ℕ} {k : ℤ}
    (hu : (L : ℤ) ∣ k * f - 1) : (k * ((f*i % L : ℕ) : ℤ) % L).toNat = i % L := by
  have hv : (L : ℤ) ∣ ((f*i : ℕ) : ℤ) - ((f*i % L : ℕ) : ℤ) := by
    rw [Int.natCast_emod, Int.emod_def, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hmod : k * ((f*i % L : ℕ) : ℤ) ≡ i [ZMOD (L : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [Nat.cast_mul] at hv
    convert dvd_sub (hv.mul_left k) (hu.mul_right (i : ℤ)) using 1
    ring
  rw [show k * ((f*i % L : ℕ) : ℤ) % L = (i : ℤ) % L from hmod, ← Int.natCast_emod,
    Int.toNat_natCast]

theorem pull_sound {b L f i : ℕ} (h : (pull b L f).testBit (i % L) = true) :
    b.testBit (f*i % L) = true := by
  simp only [pull] at h
  split at h
  next he => simpa only [he, one_mul] using h
  next =>
    split at h
    next hp =>
      have hn := avoid_sound h (inverse_index (i := i) hp.2)
      cases hb : b.testBit (f*i % L) with
      | true => rfl
      | false =>
        have he := exclude_iff.mpr ⟨interval_iff.mpr (Nat.mod_lt _ hp.1), hb⟩
        exact (Bool.false_ne_true (hn.symm.trans he)).elim
    next => simp at h

end NumberTheory.QuadraticForms.Internal.Mask
