/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Finite masks for periodic conditions

The operations in this file need only preserve the meaning of set bits. There is no
completeness assumption on the original masks. Repeating a short period by doubling
allows a single intersection to check many residue classes simultaneously.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Mask

/- A mask for the interval from zero up to but not including `width`. -/
def interval (width : ℕ) : ℕ := (1 <<< width) - 1

/- A singleton at a given offset. -/
def one (i : ℕ) : ℕ := 1 <<< i

/- Repeat a period by successive doublings. -/
def copies (b p : ℕ) : ℕ → ℕ
  | 0 => b &&& interval p
  | k + 1 =>
    let v := copies b p k
    v ||| (v <<< (p <<< k))

/- Periodic extension with the indicated starting offset. -/
def repeatFrom (b p offset width : ℕ) : ℕ :=
  let rounds := Nat.log2 ((width + offset) / p) + 1
  (copies b p rounds >>> offset) &&& interval width

/- Start a periodic test at the signed residue `s`. -/
def shift (b p : ℕ) (s : ℤ) (width : ℕ) : ℕ :=
  repeatFrom b p (s % p).toNat width

/- An integer mask containing all the initially requested bits. -/
def includes (b need : ℕ) : Bool := (b &&& need) == need

/- Delete every bit belonging to a second mask. This is `Nat.ldiff`, written with two operations
that the kernel evaluates directly on numerals. -/
def exclude (b c : ℕ) : ℕ := b ^^^ (b &&& c)

/- The bits belonging to a finite union. -/
def union {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| union f xs

/- The bits meeting every one of a list of tests. -/
def inter {α : Type} (width : ℕ) (f : α → ℕ) : List α → ℕ
  | [] => interval width
  | x :: xs => f x &&& inter width f xs

/- The interval mask is the strict upper-bound test. -/
theorem interval_iff {w i : ℕ} : (interval w).testBit i = true ↔ i < w := by
  rw [interval, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

/- The singleton mask only sets its specified bit. -/
theorem one_iff {j i : ℕ} : (one j).testBit i = true ↔ j = i := by
  rw [one, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]

/- Inclusion of masks gives pointwise inclusion of their supported sets. -/
theorem includes.get {b need i : ℕ} (h : includes b need = true) (hi : need.testBit i = true) :
    b.testBit i = true := by
  have he : b &&& need = need := eq_of_beq h
  have hm := congrArg (fun a => Nat.testBit a i) he
  simpa only [Nat.testBit_and, hi, Bool.and_true] using hm

theorem exclude_eq_ldiff (b c : ℕ) : exclude b c = Nat.ldiff b c :=
  Nat.eq_of_testBit_eq fun i => by
    rw [exclude, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_ldiff]
    cases b.testBit i <;> cases c.testBit i <;> rfl

/- A bit survives exclusion if and only if it was present and was not forbidden. -/
theorem exclude_iff {b c i : ℕ} :
    (exclude b c).testBit i = true ↔ b.testBit i = true ∧ c.testBit i = false := by
  rw [exclude_eq_ldiff, Nat.testBit_ldiff, Bool.and_eq_true, Bool.not_eq_true']

/- Every set bit of a union occurs in one of its terms. -/
theorem of_union {α : Type} {f : α → ℕ} {xs : List α} {i : ℕ}
    (h : (union f xs).testBit i = true) : ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [union] at h
  | cons x xs ih =>
    rw [union, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hh | hh
    · exact ⟨x, List.mem_cons_self, hh⟩
    obtain ⟨y, hy, he⟩ := ih hh
    exact ⟨y, List.mem_cons_of_mem _ hy, he⟩

/- Every set bit of an intersection passes each constituent test. -/
theorem of_inter {α : Type} {f : α → ℕ} {xs : List α} {w i : ℕ}
    (h : (inter w f xs).testBit i = true) : ∀ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [inter, Nat.testBit_and, Bool.and_eq_true] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact ih h.2 y hy

/- Repeated copies cannot add new residues. -/
private theorem of_copies {b p k i : ℕ} (h : (copies b p k).testBit i = true) :
    b.testBit (i % p) = true := by
  induction k generalizing i with
  | zero =>
    rw [copies, Nat.testBit_and, Bool.and_eq_true, interval_iff] at h
    rw [Nat.mod_eq_of_lt h.2]
    exact h.1
  | succ k ih =>
    rw [copies] at h
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hi,h⟩
    · exact ih h
    have he : (i - (p <<< k)) % p = i % p := by
      conv => rhs; rw [← Nat.sub_add_cancel hi]
      rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_left]
    rw [← he]
    exact ih h

/- The offset of a repeated mask is added before reducing the index modulo the period. -/
theorem of_repeatFrom {b p s w i : ℕ} (h : (repeatFrom b p s w).testBit i = true) :
    b.testBit ((s + i) % p) = true := by
  simp only [repeatFrom, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at h
  exact of_copies h.1

/- The signed translation computed at a set bit agrees with integer remainder. -/
theorem of_shift {b p w i : ℕ} {s : ℤ} (hp : 0 < p) (h : (shift b p s w).testBit i = true) :
    b.testBit (((i : ℤ) + s) % p).toNat = true := by
  have he : ((s % p).toNat + i) % p = (((i : ℤ) + s) % p).toNat := by
    have hnon := Int.emod_nonneg s (Int.natCast_ne_zero.mpr hp.ne')
    rw [← Int.toNat_natCast (((s % p).toNat + i) % p), Int.natCast_emod, Nat.cast_add,
      Int.toNat_of_nonneg hnon, add_comm, Int.add_emod_emod]
  rw [← he]
  exact of_repeatFrom h

end NumberTheory.QuadraticForms.Internal.Mask
