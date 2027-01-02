/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.ClearTail
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TransferStrip

/-!
# Passing from an initial interval to a periodic cover

The terminal fourth coordinate fixes a threshold. A short interval between the end of
the initial calculation and this threshold is checked by masks and explicit solutions.
Beyond it, a rectangular cover for a single rule applies. The records which use a
different test have zero as their rule code and receive no conclusion here.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

structure RangeData where
  localPeriod : ℕ
  descriptors : ℕ
  extraCount : ℕ
  extras : ℕ

namespace RangeData

/- Each entry consists of a rule index plus one, the last index of the periodic trials, the number
of trials for the intermediate interval and a stride minus one. The periodic trials start at index
zero, so there is one more of them than their last index. -/
def record (D : RangeData) (i : ℕ) : ℕ := (D.descriptors >>> (29 * i)) % 536870912

def ruleCode (D : RangeData) (i : ℕ) : ℕ := D.record i % 128

def stride (D : RangeData) (i : ℕ) : ℕ := 1 + (D.record i >>> 27) % 4

def lastIndex (D : RangeData) (i : ℕ) : ℕ := (D.record i >>> 7) % 4096

def shortCount (D : RangeData) (i : ℕ) : ℕ := (D.record i >>> 19) % 256

def progression (s n : ℕ) : List ℤ := (List.range n).map fun (j : ℕ) => ((s * j : ℕ) : ℤ)

def extra (A : Extension) (i width v : ℕ) : ℕ :=
  if v % 2048 = i then
    let x : ℤ := (v >>> 11) % 1024
    let y : ℤ := (((v >>> 21) % 32 : ℕ) : ℤ) - 16
    let z : ℤ := (((v >>> 26) % 32 : ℕ) : ℤ) - 16
    explicit A ![x,y,z] (((v >>> 31) % 16 : ℕ) : ℤ) width
  else 0

def witnesses (D : RangeData) (A : Extension) (i width : ℕ) : ℕ :=
  Mask.union (fun j => extra A i width (D.extras >>> (35 * j))) (List.range D.extraCount)

private theorem witnesses_sound {D : RangeData} {A : Extension} {i width m : ℕ}
    (h : (D.witnesses A i width).testBit m = true) : A.represents m := by
  obtain ⟨j, _, hj⟩ := Mask.of_union h
  unfold extra at hj
  split at hj
  · exact explicit_sound hj
  · simp at hj

/- Truncate to the necessary interval while allowing the transfer masks to be reused
at a common power-of-two width. -/
def middle (D : RangeData) (B : LocalBlock) (i top : ℕ) : Bool :=
  if top ≤ 5001 then true else
    let A := B.keys.row i
    let width := 1 <<< (Nat.log2 (top - 1) + 1)
    let need := Mask.exclude (initial top) (Mask.interval 5001)
    let ws := progression (D.stride i) (D.shortCount i)
    let found := Mask.union (fun w => Strip.trial B A w D.localPeriod width) ws
    Mask.includes (found ||| D.witnesses A i width) need

private theorem middle_sound {D : RangeData} {B : LocalBlock} {i top m : ℕ}
    (hb : B.valid) (h : D.middle B i top = true) (h0 : 5000 < m) (ht : m < top)
    (hm : Squarefree m) (hc : m ∉ exceptions) :
    Extension.covered B.keys.stage (B.keys.row i) m := by
  rw [middle, ite_eq_right (by omega : ¬top ≤ 5001)] at h
  have hn : (Mask.interval 5001).testBit m = false := by
    apply Bool.eq_false_iff.mpr
    intro h'
    exact (Nat.not_lt.mpr h0) (Mask.interval_iff.mp h')
  have hx := Mask.includes.get h (Mask.exclude_iff.mpr ⟨initial_bit hm hc ht, hn⟩)
  rw [Nat.testBit_or, Bool.or_eq_true] at hx
  rcases hx with hx | hx
  · obtain ⟨w, _, hw⟩ := Mask.of_union hx
    exact Strip.trial_sound hb rfl hw
  · exact Or.inl (witnesses_sound hx)

def rowCheck (D : RangeData) (B : LocalBlock) (i : ℕ) : Bool :=
  if D.ruleCode i = 0 then true else
    match B.keys.stage.rules[D.ruleCode i - 1]? with
    | none => false
    | some r =>
      let A := B.keys.row i
      let top := startAt A ((D.stride i * D.lastIndex i : ℕ) : ℤ)
      D.middle B i top && Tail.check B A r D.localPeriod top
        (progression (D.stride i) (D.lastIndex i + 1))

def check (D : RangeData) (B : LocalBlock) (lo count : ℕ) : Bool :=
  (List.range count).all fun j => D.rowCheck B (lo+j)

theorem sound {D : RangeData} {B : LocalBlock} {i m : ℕ} (hb : B.valid)
    (h : D.rowCheck B i = true) (hne : D.ruleCode i ≠ 0) (h0 : 5000 < m)
    (hm : Squarefree m) (hc : m ∉ exceptions) :
    Extension.covered B.keys.stage (B.keys.row i) m := by
  rw [rowCheck, ite_eq_right hne] at h
  cases hr : B.keys.stage.rules[D.ruleCode i - 1]? with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Bool.and_eq_true] at h
    have hr' := List.mem_of_getElem? hr
    by_cases ht : m < startAt (B.keys.row i) ((D.stride i * D.lastIndex i : ℕ) : ℤ)
    · exact middle_sound hb h.1 h0 ht hm hc
    · exact Tail.check_sound hb rfl hr' h.2 hm (not_lt.mp ht)

theorem row_of_check {D : RangeData} {B : LocalBlock} {lo count : ℕ}
    (h : D.check B lo count = true) {i : ℕ} (hi : lo ≤ i) (hj : i < lo + count) :
    D.rowCheck B i = true := by
  have hh := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le hi] at hh

end RangeData

end NumberTheory.QuadraticForms.Internal.Sieve
