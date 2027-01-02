/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeLib
import MathlibExt.Computability.TuringMachine.Recursive.BitsVal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary arithmetic as folds over bits: values and state sizes

`CSLibExt.Computability.Complexity.PolyTimeLib` proves that addition, subtraction, multiplication
and division of binary numbers are polynomial-time. This file is about one loop for each of these
operations, written as a left fold over a list of bits. For each loop it states what the loop
computes and how long its encoded state can get.

**Size.** The encoded state is bounded from every start state and after any number of entries of
the list. With `n` the length of the encoded pair of start state and whole list, its length is at
most `12 n + 10` for addition and subtraction, `6 n + 4` for multiplication and `12 n + 12` for
division, the divisor `0` included.

**Value.** The value theorems for addition and subtraction assume that the fuel list is at least as
long as each input bit string. The one for long division assumes a positive divisor and a start
remainder below it. The one for multiplication allows any accumulator and any shift.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeLib

open Turing Function MetaMathlibExt MetaMathlibExt.BitstringEncoding
  MetaMathlibExt.ComplexityTheory MetaMathlibExt.TM2Composition
  Cslib.Complexity.PolyTimeCore

/-- The same as the private lemma of `PolyTimeLib`. -/
private theorem bitsToNat_append_singleton (xs : List Bool) (d : Bool) :
    bitsToNat (xs ++ [d]) = bitsToNat xs + 2 ^ xs.length * (if d then 1 else 0) := by
  induction xs with
  | nil => cases d <;> simp [bitsToNat]
  | cons x xs ih =>
    simp only [List.cons_append, bitsToNat_cons, List.length_cons, ih, Nat.pow_succ]
    cases x <;> cases d <;> simp <;> ring

/-! ### Addition -/

/-- State of the loops for addition and subtraction: the two bit strings still to be read, least
significant bit first, the carry or borrow, and the result bits found so far, the latest one first.
-/
abbrev AddSt := (List Bool × List Bool) × (Bool × List Bool)

/-- One step of binary addition. It adds the first bits of the two strings and the carry, puts the
sum bit in front of the result bits and keeps the new carry. A string that is used up counts as
zeros. The last argument only counts the steps. -/
def addStep (st : AddSt) (_ : Bool) : AddSt :=
  let x := st.1.1.headD false
  let y := st.1.2.headD false
  let c := st.2.1
  let sumBit := xor (xor x y) c
  let carry := (x && y) || (c && xor x y)
  ((st.1.1.tail, st.1.2.tail), (carry, sumBit :: st.2.2))

/-- **Value of the addition loop.** Let `fuel` be at least as long as both bit strings. From any
carry and any result bits `acc`, the loop ends with result bits whose value, with a last carry as
highest bit, is the value of `acc` plus `2 ^ |acc|` times the sum of the two numbers and the carry.
-/
theorem foldl_addStep (fuel : List Bool) :
    ∀ (la lb : List Bool) (c : Bool) (acc : List Bool),
      la.length ≤ fuel.length → lb.length ≤ fuel.length →
      let r := fuel.foldl addStep ((la, lb), (c, acc))
      bitsToNat ((if r.2.1 then true :: r.2.2 else r.2.2).reverse) =
        bitsToNat acc.reverse + 2 ^ acc.length *
          (bitsToNat la + bitsToNat lb + if c then 1 else 0) := by
  induction fuel with
  | nil =>
      intro la lb c acc hla hlb
      obtain rfl : la = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hla)
      obtain rfl : lb = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlb)
      cases c <;> simp [bitsToNat, List.reverse_cons, bitsToNat_append_singleton,
        List.length_reverse]
  | cons _ ft ih =>
      intro la lb c acc hla hlb
      simp only [List.foldl_cons, addStep]
      have hla' : la.tail.length ≤ ft.length := by cases la <;> simp at hla ⊢; omega
      have hlb' : lb.tail.length ≤ ft.length := by cases lb <;> simp at hlb ⊢; omega
      have h := ih la.tail lb.tail ((la.headD false && lb.headD false) ||
        (c && xor (la.headD false) (lb.headD false)))
        (xor (xor (la.headD false) (lb.headD false)) c :: acc) hla' hlb'
      dsimp only at h ⊢
      erw [h]
      rw [List.reverse_cons, bitsToNat_append_singleton, List.length_reverse,
        List.length_cons, Nat.pow_succ]
      have hda : bitsToNat la = 2 * bitsToNat la.tail + if la.headD false then 1 else 0 := by
        cases la <;> simp [bitsToNat]
      have hdb : bitsToNat lb = 2 * bitsToNat lb.tail + if lb.headD false then 1 else 0 := by
        cases lb <;> simp [bitsToNat]
      rw [hda, hdb]
      rcases Bool.eq_false_or_eq_true (la.headD false) with hba | hba <;>
        rcases Bool.eq_false_or_eq_true (lb.headD false) with hbb | hbb <;>
        cases c <;>
        simp only [hba, hbb, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.true_or, Bool.false_or, Bool.xor_true, Bool.xor_false, Bool.false_eq_true,
          ite_true, ite_false] <;> ring

/-- The addition loop never lengthens the two strings, and every step adds one result bit. -/
theorem foldl_addStep_len (fuel : List Bool) :
    ∀ (la lb : List Bool) (c : Bool) (acc : List Bool),
      let r := fuel.foldl addStep ((la, lb), (c, acc))
      r.1.1.length ≤ la.length ∧ r.1.2.length ≤ lb.length ∧
        r.2.2.length = acc.length + fuel.length := by
  induction fuel with
  | nil => intro la lb c acc; simp
  | cons _ ft ih =>
      intro la lb c acc
      simp only [List.foldl_cons, addStep]
      have h := ih la.tail lb.tail ((la.headD false && lb.headD false) ||
        (c && xor (la.headD false) (lb.headD false)))
        (xor (xor (la.headD false) (lb.headD false)) c :: acc)
      have h1 : la.tail.length ≤ la.length := by cases la <;> simp
      have h2 : lb.tail.length ≤ lb.length := by cases lb <;> simp
      simp only [List.length_cons] at h ⊢
      omega

/-- **State size of the addition loop.** From any start state and after the first `i` entries of
`fuel`, or all of them if there are fewer, the encoded state has length at most `12 n + 10`, where
`n` is the length of the encoded pair of start state and whole `fuel`. -/
theorem length_bitEncode_foldl_addStep_le (st : AddSt) (fuel : List Bool) (i : ℕ) :
    (bitEncode ((fuel.take i).foldl addStep st)).length ≤
      12 * (bitEncode (st, fuel)).length + 10 := by
  obtain ⟨⟨la, lb⟩, ⟨c, acc⟩⟩ := st
  have hl := foldl_addStep_len (fuel.take i) la lb c acc
  rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair,
    length_bitEncode_list_bool, length_bitEncode_list_bool, bitEncode_bool,
    List.length_singleton, length_bitEncode_list_bool]
  have hN : (bitEncode (((la, lb), (c, acc)), fuel)).length =
      2 * (2 * (2 * (3 * la.length) + 1 + 3 * lb.length) + 1 + (3 + 3 * acc.length)) + 1 +
        3 * fuel.length := by
    simp only [length_bitEncode_pair, length_bitEncode_list_bool, bitEncode_bool,
      List.length_singleton]
  have hti : (fuel.take i).length ≤ fuel.length := by simp
  set r := (fuel.take i).foldl addStep ((la, lb), (c, acc))
  change 2 * (2 * (3 * r.1.1.length) + 1 + 3 * r.1.2.length) + 1 +
    (2 * 1 + 1 + 3 * r.2.2.length) ≤ _
  omega

/-! ### Subtraction -/

/-- One step of binary subtraction. It subtracts the first bit of the second string and the borrow
from the first bit of the first string, puts the difference bit in front of the result bits and
keeps the new borrow. A string that is used up counts as zeros. The last argument only counts the
steps. -/
def subStep (st : AddSt) (_ : Bool) : AddSt :=
  let x := st.1.1.headD false
  let y := st.1.2.headD false
  let br := st.2.1
  let diffBit := xor (xor x y) br
  let borrow := (!x && (y || br)) || (y && br)
  ((st.1.1.tail, st.1.2.tail), (borrow, diffBit :: st.2.2))

/-- **Value of the subtraction loop.** Let `fuel` be at least as long as both bit strings. From any
borrow and any result bits `acc`, the loop ends with `|acc| + |fuel|` result bits. Their value plus
`2 ^ |acc|` times the sum of the second number and the borrow is the value of `acc` plus `2 ^ |acc|`
times the first number, plus `2 ^ (|acc| + |fuel|)` if a borrow is left. -/
theorem foldl_subStep (fuel : List Bool) :
    ∀ (la lb : List Bool) (br : Bool) (acc : List Bool),
      la.length ≤ fuel.length → lb.length ≤ fuel.length →
      let r := fuel.foldl subStep ((la, lb), (br, acc))
      bitsToNat r.2.2.reverse + 2 ^ acc.length * (bitsToNat lb + if br then 1 else 0) =
        bitsToNat acc.reverse + 2 ^ acc.length * bitsToNat la +
          (if r.2.1 then 2 ^ (acc.length + fuel.length) else 0) ∧
      r.2.2.length = acc.length + fuel.length := by
  induction fuel with
  | nil =>
      intro la lb br acc hla hlb
      obtain rfl : la = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hla)
      obtain rfl : lb = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlb)
      cases br <;> simp [bitsToNat]
  | cons _ ft ih =>
      intro la lb br acc hla hlb
      simp only [List.foldl_cons, subStep]
      have hla' : la.tail.length ≤ ft.length := by cases la <;> simp at hla ⊢; omega
      have hlb' : lb.tail.length ≤ ft.length := by cases lb <;> simp at hlb ⊢; omega
      obtain ⟨h1, h2⟩ := ih la.tail lb.tail
        ((!(la.headD false) && (lb.headD false || br)) || (lb.headD false && br))
        (xor (xor (la.headD false) (lb.headD false)) br :: acc) hla' hlb'
      refine ⟨?_, by simp only [List.length_cons] at h2 ⊢; omega⟩
      rw [List.reverse_cons, bitsToNat_append_singleton, List.length_reverse,
        List.length_cons] at h1
      have hda : bitsToNat la = 2 * bitsToNat la.tail + if la.headD false then 1 else 0 := by
        cases la <;> simp [bitsToNat]
      have hdb : bitsToNat lb = 2 * bitsToNat lb.tail + if lb.headD false then 1 else 0 := by
        cases lb <;> simp [bitsToNat]
      rw [hda, hdb]
      have hp1 : 2 ^ (acc.length + 1) = 2 * 2 ^ acc.length := by rw [Nat.pow_succ]; ring
      have hp2 : acc.length + 1 + ft.length = acc.length + (ft.length + 1) := by omega
      rw [hp1, hp2] at h1
      simp only [List.length_cons]
      rcases Bool.eq_false_or_eq_true (la.headD false) with hba | hba <;>
        rcases Bool.eq_false_or_eq_true (lb.headD false) with hbb | hbb <;> cases br <;>
        simp only [hba, hbb, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
          Bool.true_or, Bool.false_or, Bool.xor_true, Bool.xor_false, Bool.false_eq_true,
          ite_true, ite_false] at h1 ⊢ <;> linarith

/-- The subtraction loop never lengthens the two strings, and every step adds one result bit. -/
theorem foldl_subStep_len (fuel : List Bool) :
    ∀ (la lb : List Bool) (br : Bool) (acc : List Bool),
      let r := fuel.foldl subStep ((la, lb), (br, acc))
      r.1.1.length ≤ la.length ∧ r.1.2.length ≤ lb.length ∧
        r.2.2.length = acc.length + fuel.length := by
  induction fuel with
  | nil => intro la lb br acc; simp
  | cons _ ft ih =>
      intro la lb br acc
      simp only [List.foldl_cons, subStep]
      have h := ih la.tail lb.tail
        ((!(la.headD false) && (lb.headD false || br)) || (lb.headD false && br))
        (xor (xor (la.headD false) (lb.headD false)) br :: acc)
      have h1 : la.tail.length ≤ la.length := by cases la <;> simp
      have h2 : lb.tail.length ≤ lb.length := by cases lb <;> simp
      simp only [List.length_cons] at h ⊢
      omega

/-- **State size of the subtraction loop.** From any start state and after the first `i` entries of
`fuel`, or all of them if there are fewer, the encoded state has length at most `12 n + 10`, where
`n` is the length of the encoded pair of start state and whole `fuel`. -/
theorem length_bitEncode_foldl_subStep_le (st : AddSt) (fuel : List Bool) (i : ℕ) :
    (bitEncode ((fuel.take i).foldl subStep st)).length ≤
      12 * (bitEncode (st, fuel)).length + 10 := by
  obtain ⟨⟨la, lb⟩, ⟨br, acc⟩⟩ := st
  have hl := foldl_subStep_len (fuel.take i) la lb br acc
  rw [length_bitEncode_pair, length_bitEncode_pair, length_bitEncode_pair,
    length_bitEncode_list_bool, length_bitEncode_list_bool, bitEncode_bool,
    List.length_singleton, length_bitEncode_list_bool]
  have hN : (bitEncode (((la, lb), (br, acc)), fuel)).length =
      2 * (2 * (2 * (3 * la.length) + 1 + 3 * lb.length) + 1 + (3 + 3 * acc.length)) + 1 +
        3 * fuel.length := by
    simp only [length_bitEncode_pair, length_bitEncode_list_bool, bitEncode_bool,
      List.length_singleton]
  have hti : (fuel.take i).length ≤ fuel.length := by simp
  set r := (fuel.take i).foldl subStep ((la, lb), (br, acc))
  change 2 * (2 * (3 * r.1.1.length) + 1 + 3 * r.1.2.length) + 1 +
    (2 * 1 + 1 + 3 * r.2.2.length) ≤ _
  omega

/-! ### Multiplication -/

/-- **Value of the shift-and-add loop.** Read the bits of `l`, least significant first, from any
accumulator `acc` and any shift `sh`; at a one the shift is added to the accumulator, and at every
bit it is doubled. The loop ends with `acc` plus the value of `l` times `sh`, and with
`2 ^ |l| * sh`. -/
theorem foldl_mul_step (l : List Bool) :
    ∀ (acc sh : ℕ),
      l.foldl (fun (st : ℕ × ℕ) bit => (if bit then st.1 + st.2 else st.1, st.2 + st.2))
        (acc, sh) = (acc + bitsToNat l * sh, 2 ^ l.length * sh) := by
  induction l with
  | nil => intro acc sh; simp [bitsToNat]
  | cons bit t ih =>
    intro acc sh
    simp only [List.foldl_cons, ih, bitsToNat_cons, List.length_cons, Nat.pow_succ]
    cases bit <;> simp only [Bool.false_eq_true, ite_true, ite_false, Nat.add_zero,
      Prod.mk.injEq] <;> constructor <;> ring

/-- If `n ≤ 2 ^ k * m`, then `n` has at most `k` binary digits more than `m`. -/
theorem size_le_add_of_le_pow_mul (n k m : ℕ) (h : n ≤ 2 ^ k * m) :
    n.size ≤ k + m.size := by
  by_cases hm : m = 0
  · subst hm
    have hn : n = 0 := by simpa using h
    subst hn; simp
  · rw [Nat.size_le]
    have hlt := Nat.lt_size_self m
    have hpow : 2 ^ (k + m.size) = 2 ^ k * 2 ^ m.size := Nat.pow_add 2 k m.size
    rw [hpow]
    have h1 : 2 ^ k * m < 2 ^ k * 2 ^ m.size :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.two_pow_pos k)
    omega

/-- **State size of the shift-and-add loop.** From any accumulator and shift and after the first `i`
entries of `l`, or all of them if there are fewer, the encoded state has length at most `6 n + 4`,
where `n` is the length of the encoded pair of start state and whole `l`. -/
theorem length_bitEncode_foldl_mul_step_le (acc sh : ℕ) (l : List Bool) (i : ℕ) :
    (bitEncode ((l.take i).foldl (fun (st : ℕ × ℕ) bit =>
        (if bit then st.1 + st.2 else st.1, st.2 + st.2)) (acc, sh))).length ≤
      6 * (bitEncode ((acc, sh), l)).length + 4 := by
  rw [foldl_mul_step, length_bitEncode_pair,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  set N := (bitEncode ((acc, sh), l)).length
  have hN_eq : N = 2 * (2 * acc.size + 1 + sh.size) + 1 + 3 * l.length := by
    simp only [N, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      length_bitEncode_list_bool]
  have hacc : acc.size ≤ N := by omega
  have hsh : sh.size ≤ N := by omega
  have hl : (l.take i).length ≤ N := by
    have : (l.take i).length ≤ l.length := by simp
    omega
  have hsh' : (2 ^ (l.take i).length * sh).size ≤ (l.take i).length + sh.size :=
    size_le_add_of_le_pow_mul _ _ _ le_rfl
  have hacc' : (acc + bitsToNat (l.take i) * sh).size ≤
      acc.size + (l.take i).length + sh.size + 1 := by
    rw [Nat.size_le]
    have h1 := Nat.lt_size_self acc
    have h2 : bitsToNat (l.take i) < 2 ^ (l.take i).length :=
      MetaMathlibExt.TM2Recursive.bitsVal_lt _
    have h3 := Nat.lt_size_self sh
    have hprod : bitsToNat (l.take i) * sh < 2 ^ ((l.take i).length + sh.size) := by
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul'' h2 h3
    have hle1 : 2 ^ acc.size ≤ 2 ^ (acc.size + (l.take i).length + sh.size) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hle2 : 2 ^ ((l.take i).length + sh.size) ≤
        2 ^ (acc.size + (l.take i).length + sh.size) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hp : 2 ^ (acc.size + (l.take i).length + sh.size + 1) =
        2 * 2 ^ (acc.size + (l.take i).length + sh.size) := by rw [Nat.pow_succ]; ring
    omega
  omega

/-! ### Division -/

/-- State of the long-division loop: the divisor, the quotient so far and the remainder so far. -/
abbrev DivSt := ℕ × (ℕ × ℕ)

/-- One step of long division. The next bit is appended to the remainder. If the divisor is at most
the result, it is subtracted and the quotient gets the digit one; otherwise the quotient gets a
zero. -/
def divStep (st : DivSt) (bit : Bool) : DivSt :=
  let b := st.1
  let q := st.2.1
  let r1 := st.2.2 + st.2.2 + if bit then 1 else 0
  if decide (b ≤ r1) then (b, (q + q + 1, r1 - b)) else (b, (q + q, r1))

/-- **Value of the long-division loop.** Let the divisor `b` be positive and the start remainder `r`
below `b`. Reading `bits`, most significant first, the loop keeps the divisor and ends with a
remainder below `b` such that quotient times `b` plus remainder is `(q * b + r) * 2 ^ |bits|` plus
the value of `bits`. -/
theorem foldl_divStep (bits : List Bool) :
    ∀ (b q r : ℕ), 0 < b → r < b →
      let st := bits.foldl divStep (b, (q, r))
      st.1 = b ∧ st.2.2 < b ∧
        st.2.1 * b + st.2.2 = (q * b + r) * 2 ^ bits.length + bitsToNat bits.reverse := by
  induction bits with
  | nil => intro b q r _ hr; simp [bitsToNat, hr]
  | cons bit t ih =>
      intro b q r hb hr
      simp only [List.foldl_cons, divStep]
      set r1 := r + r + if bit then 1 else 0
      have hr1_lt : r1 < 2 * b := by cases bit <;> simp [r1] <;> omega
      by_cases hle : b ≤ r1
      · simp only [hle, decide_true, ite_true]
        obtain ⟨h1, h2, h3⟩ := ih b (q + q + 1) (r1 - b) hb (by omega)
        refine ⟨h1, h2, ?_⟩
        rw [h3, List.reverse_cons, bitsToNat_append_singleton, List.length_reverse,
          List.length_cons, Nat.pow_succ]
        have hstep : (q + q + 1) * b + (r1 - b) = 2 * (q * b + r) + if bit then 1 else 0 := by
          have : (q + q + 1) * b = 2 * (q * b) + b := by ring
          omega
        rw [hstep]
        ring
      · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
        obtain ⟨h1, h2, h3⟩ := ih b (q + q) r1 hb (by omega)
        refine ⟨h1, h2, ?_⟩
        rw [h3, List.reverse_cons, bitsToNat_append_singleton, List.length_reverse,
          List.length_cons, Nat.pow_succ]
        have hstep : (q + q) * b + r1 = 2 * (q * b + r) + if bit then 1 else 0 := by
          have : (q + q) * b = 2 * (q * b) := by ring
          omega
        rw [hstep]
        ring

/-- **Growth in the long-division loop.** For every divisor, zero included, and any start values `q`
and `r`, the loop keeps the divisor, its quotient is at most `2 ^ |bits| * (q + 1)`, and its
remainder is at most `2 ^ |bits| * (r + 1)`. -/
theorem foldl_divStep_bound (bits : List Bool) :
    ∀ (b q r : ℕ),
      let st := bits.foldl divStep (b, (q, r))
      st.1 = b ∧ st.2.1 ≤ 2 ^ bits.length * (q + 1) ∧ st.2.2 ≤ 2 ^ bits.length * (r + 1) := by
  induction bits with
  | nil => intro b q r; simp
  | cons bit t ih =>
      intro b q r
      simp only [List.foldl_cons, divStep, List.length_cons, Nat.pow_succ]
      set r1 := r + r + if bit then 1 else 0
      by_cases hle : b ≤ r1
      · simp only [hle, decide_true, ite_true]
        obtain ⟨h1, h2, h3⟩ := ih b (q + q + 1) (r1 - b)
        refine ⟨h1, ?_, ?_⟩
        · calc _ ≤ 2 ^ t.length * (q + q + 1 + 1) := h2
            _ = 2 ^ t.length * 2 * (q + 1) := by ring
        · calc _ ≤ 2 ^ t.length * (r1 - b + 1) := h3
            _ ≤ 2 ^ t.length * (2 * (r + 1)) :=
              Nat.mul_le_mul_left _ (by cases bit <;> simp [r1] <;> omega)
            _ = 2 ^ t.length * 2 * (r + 1) := by ring
      · simp only [hle, decide_false, Bool.false_eq_true, ite_false]
        obtain ⟨h1, h2, h3⟩ := ih b (q + q) r1
        refine ⟨h1, ?_, ?_⟩
        · calc _ ≤ 2 ^ t.length * (q + q + 1) := h2
            _ ≤ 2 ^ t.length * (2 * (q + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 2 ^ t.length * 2 * (q + 1) := by ring
        · calc _ ≤ 2 ^ t.length * (r1 + 1) := h3
            _ ≤ 2 ^ t.length * (2 * (r + 1)) :=
              Nat.mul_le_mul_left _ (by cases bit <;> simp [r1] <;> omega)
            _ = 2 ^ t.length * 2 * (r + 1) := by ring

/-- **State size of the long-division loop.** From any divisor, zero included, any quotient and any
remainder, and after the first `i` entries of `bits`, or all of them if there are fewer, the encoded
state has length at most `12 n + 12`, where `n` is the length of the encoded pair of start state and
whole `bits`. -/
theorem length_bitEncode_foldl_divStep_le (st : DivSt) (bits : List Bool) (i : ℕ) :
    (bitEncode ((bits.take i).foldl divStep st)).length ≤
      12 * (bitEncode (st, bits)).length + 12 := by
  obtain ⟨b, ⟨q, r⟩⟩ := st
  obtain ⟨h1, h2, h3⟩ := foldl_divStep_bound (bits.take i) b q r
  rw [length_bitEncode_pair, length_bitEncode_pair,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode, h1]
  set N := (bitEncode ((b, (q, r)), bits)).length
  have hN_eq : N = 2 * (2 * b.size + 1 + (2 * q.size + 1 + r.size)) + 1 + 3 * bits.length := by
    simp only [N, length_bitEncode_pair, MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
      length_bitEncode_list_bool]
  have hb_le : b.size ≤ N := by omega
  have hq_le : q.size ≤ N := by omega
  have hr_le : r.size ≤ N := by omega
  have hbits_le : (bits.take i).length ≤ N := by
    have : (bits.take i).length ≤ bits.length := by simp
    omega
  have hq1_sz : (q + 1).size ≤ q.size + 1 := by
    rw [Nat.size_le]
    have hlt := Nat.lt_size_self q
    have hpos : 1 ≤ 2 ^ q.size := Nat.one_le_two_pow
    have hp : 2 ^ (q.size + 1) = 2 * 2 ^ q.size := by rw [Nat.pow_succ]; ring
    omega
  have hr1_sz : (r + 1).size ≤ r.size + 1 := by
    rw [Nat.size_le]
    have hlt := Nat.lt_size_self r
    have hpos : 1 ≤ 2 ^ r.size := Nat.one_le_two_pow
    have hp : 2 ^ (r.size + 1) = 2 * 2 ^ r.size := by rw [Nat.pow_succ]; ring
    omega
  have hq'_le : ((bits.take i).foldl divStep (b, (q, r))).2.1.size ≤
      (bits.take i).length + q.size + 1 :=
    (size_le_add_of_le_pow_mul _ _ _ h2).trans (by omega)
  have hr'_le : ((bits.take i).foldl divStep (b, (q, r))).2.2.size ≤
      (bits.take i).length + r.size + 1 :=
    (size_le_add_of_le_pow_mul _ _ _ h3).trans (by omega)
  change 2 * b.size + 1 + (2 * ((bits.take i).foldl divStep (b, (q, r))).2.1.size + 1 +
    ((bits.take i).foldl divStep (b, (q, r))).2.2.size) ≤ _
  omega

end Cslib.Complexity.PolyTimeLib
