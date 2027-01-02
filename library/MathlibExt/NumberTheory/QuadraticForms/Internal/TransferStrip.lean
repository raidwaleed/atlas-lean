/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.AffineTransfer
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TargetMasks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reusing masks of auxiliary-prime tests on an initial interval

For a fixed ternary form, write `D w² = 2 d k + c` with `0 ≤ c < 2 d`. The mask for
`c - 2 d j` is independent of the extension and the trial coordinate. Shifting it by
`k` sends its positive indices to targets for which the residual is strictly negative.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

namespace Strip

/- For positive `a`: if `0 ≤ v` and `v / a < width`, the mask for the remainder of `v` modulo `a`,
shifted left by `v / a`; otherwise zero. If that mask has no bit at zero, `v - a m` is negative at
every set bit `m` of the result. -/
def transfer (masks : List ℕ) (a : ℤ) (width : ℕ) (v : ℤ) : ℕ :=
  let k := (v / a).toNat
  if v < 0 ∨ width ≤ k then 0 else (masks[(v % a).toNat]?.getD 0) <<< k

theorem mask_bit {g : ℕ → ℕ} {n c j : ℕ}
    (h : (((List.range n).map g)[c]?.getD 0).testBit j = true) : (g c).testBit j = true := by
  rw [List.getElem?_map] at h
  by_cases hc : c < n
  · simpa [List.getElem?_range hc] using h
  · simp [List.getElem?_eq_none (by simpa using hc : (List.range n).length ≤ c)] at h

theorem transfer_sound {masks : List ℕ} {a v : ℤ} {width m : ℕ} {Q : ℤ → Prop} (ha : 0 < a)
    (hQ : ∀ c j : ℕ, (masks[c]?.getD 0).testBit j = true → 0 < j ∧ Q (c - a * j))
    (h : (transfer masks a width v).testBit m = true) : v - a * m < 0 ∧ Q (v - a * m) := by
  simp only [transfer] at h
  split at h
  next => simp at h
  next hcmp =>
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hj, hx⟩ := hQ _ _ h.2
    have hc := Int.toNat_of_nonneg (Int.emod_nonneg v ha.ne')
    have hk : 0 ≤ v / a := Int.ediv_nonneg (not_lt.mp (not_or.mp hcmp).1) ha.le
    have he : v % a - a * ((m - (v / a).toNat : ℕ) : ℤ) = v - a * m := by
      rw [Nat.cast_sub h.1, Int.toNat_of_nonneg hk, Int.emod_def]
      ring
    rw [hc, he] at hx
    refine ⟨?_, hx⟩
    have hpos : 1 ≤ ((m - (v / a).toNat : ℕ) : ℤ) := by exact_mod_cast hj
    linarith [Int.emod_lt_of_pos v ha, mul_le_mul_of_nonneg_left hpos ha.le]

def strips (S : Stage) (width : ℕ) : List ℕ :=
  let d := Receiver.det S.T
  (List.range (2*d).toNat).map fun (c : ℕ) =>
    Mask.exclude (Mask.along S d (-2*d) c width) (Mask.one 0)

private theorem strip_sound {S : Stage} {width c j : ℕ}
    (h : ((strips S width)[c]?.getD 0).testBit j = true) :
    0 < j ∧ Mask.transfers S S.T.det ((c : ℤ) - 2 * Receiver.det S.T * j) := by
  have hs := mask_bit h
  obtain ⟨hb,hz⟩ := Mask.exclude_iff.mp hs
  refine ⟨Nat.pos_of_ne_zero (fun he => ?_), ?_⟩
  · exact Bool.false_ne_true (hz.symm.trans (Mask.one_iff.mpr he.symm))
  · have ht := Mask.along_sound hb
    rw [← Receiver.det_eq]
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg] at ht

def trial (B : LocalBlock) (A : Extension) (w : ℤ) (period width : ℕ) : ℕ :=
  Mask.repeatFrom (B.localMask A w period) period 0 width &&&
    transfer (strips B.keys.stage width) (2 * Receiver.det B.keys.stage.T) width (disc A * w ^ 2)

theorem trial_sound {B : LocalBlock} {A : Extension} (hB : B.valid)
    (ha : A.T = B.keys.stage.T) {w : ℤ} {period width m : ℕ}
    (h : (trial B A w period width).testBit m = true) : Extension.covered B.keys.stage A m := by
  rw [trial, Nat.testBit_and, Bool.and_eq_true] at h
  have hp := Mask.of_repeatFrom h.1
  rw [zero_add] at hp
  have hd := (LocalBlock.basic_sound hB.1 ha).1
  rw [ha, ← Receiver.det_eq] at hd
  have ht := transfer_sound (by omega) (fun _ _ => strip_sound) h.2
  rw [← ha, disc_eq, Receiver.det_eq] at ht
  exact Or.inr ⟨w, LocalBlock.admissible hB ha hp ht.1 ht.2⟩

end Strip

end NumberTheory.QuadraticForms.Internal.Sieve
