/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TargetMasks
public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalBlocks

/-!
# Coverage when no auxiliary prime is required

For each last diagonal entry test a short list of fourth coordinates. A coordinate
covers a periodic set of targets above its cutoff. Below the cutoff the same bits are
removed from the finite interval, which can also be covered by explicit vectors.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

/- A packet of fourth-coordinate progressions and explicit solutions. -/
structure ShortData where
  /- Successive 24-bit descriptors, including a sentinel for the last offset. -/
  desc : ℕ
  /- Coordinates of direct representations in 16-bit fields. -/
  vectors : ℕ

namespace ShortData

def first (D : ShortData) (i : ℕ) : ℕ := (D.desc >>> (24*i+13)) % 2048

def period (D : ShortData) (i : ℕ) : ℕ := (D.desc >>> (24*i)) % 512

def trials (D : ShortData) (i : ℕ) : List ℤ :=
  let n := D.desc >>> (24*i+9)
  (List.range (2 + (n >>> 2) % 4)).map fun j => ((j * (1 + n % 4) : ℕ) : ℤ)

def vectorBit (A : Extension) (width v : ℕ) : ℕ :=
  explicit A ![(((v % 32 : ℕ) : ℤ) - 1), ((((v >>> 5) % 16 : ℕ) : ℤ) - 7),
    ((((v >>> 9) % 16 : ℕ) : ℤ) - 8)] (((v >>> 13) % 8 : ℕ) : ℤ) width

def vectorMask (D : ShortData) (i : ℕ) (A : Extension) (width : ℕ) : ℕ :=
  Mask.union (fun j => vectorBit A width (D.vectors >>> (16*(D.first i+j))))
    (List.range (D.first (i+1) - D.first i))

private theorem vectorMask_sound {D : ShortData} {A : Extension} {i m width : ℕ}
    (h : (D.vectorMask i A width).testBit m = true) : A.represents m := by
  obtain ⟨_, _, hv⟩ := Mask.of_union h
  exact explicit_sound hv

/- Bits covered by local lifting inside the initial interval. -/
def shortBits (B : LocalBlock) (A : Extension) (L width : ℕ) (w : ℤ) : ℕ :=
  Mask.exclude (Mask.repeatFrom (B.localMask A w L) L 0 width) (Mask.interval (startAt A w))

def checkRow (B : LocalBlock) (D : ShortData) (width i : ℕ) : Bool :=
  let A := B.keys.row i
  let L := D.period i
  let ws := D.trials i
  decide (0 < L) && (ws.all fun w => decide (startAt A w ≤ width)) &&
    Mask.includes (Mask.union (fun w => B.localMask A w L) ws) (recurring L B.primes) &&
    Mask.includes (D.vectorMask i A width ||| Mask.union (shortBits B A L width) ws) (initial width)

def check (B : LocalBlock) (D : ShortData) (lo count : ℕ) : Bool :=
  B.keys.stage.rules.contains [] && (List.range count).all fun j => D.checkRow B 1024 (lo+j)

private theorem hit {B : LocalBlock} {A : Extension} {m L : ℕ} {w : ℤ}
    (hb : B.valid) (ha : A.T = B.keys.stage.T) (he : [] ∈ B.keys.stage.rules)
    (hm : (B.localMask A w L).testBit (m % L) = true) (hw : startAt A w ≤ m) :
    Extension.covered B.keys.stage A m := by
  have hn := neg_of_start (LocalBlock.basic_sound hb.1 ha).1 hw
  refine Or.inr ⟨w, LocalBlock.admissible hb ha hm hn ?_⟩
  exact ⟨1, by decide, isCoprime_one_left, by simp, Or.inr ⟨rfl, [], he, by simp⟩⟩

private theorem row_sound {B : LocalBlock} {D : ShortData} {width i m : ℕ}
    (hb : B.valid) (he : [] ∈ B.keys.stage.rules) (h : D.checkRow B width i = true)
    (hm : Squarefree m) (hc : m ∉ exceptions) :
    Extension.covered B.keys.stage (B.keys.row i) m := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl, hcut⟩, htail⟩, hinit⟩ := h
  by_cases hw : m < width
  · have hh := Mask.includes.get hinit (initial_bit hm hc hw)
    rw [Nat.testBit_or, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact Or.inl (vectorMask_sound hh)
    obtain ⟨w, _, hw⟩ := Mask.of_union hh
    obtain ⟨hx, hn⟩ := Mask.exclude_iff.mp hw
    have hr := Mask.of_repeatFrom hx
    rw [zero_add] at hr
    refine hit hb rfl he hr (le_of_not_gt ?_)
    intro hlt
    exact Bool.false_ne_true (hn.symm.trans (Mask.interval_iff.mpr hlt))
  · have hh := Mask.includes.get htail (recurring_bit hm hl B.primes)
    obtain ⟨w, hw', hr⟩ := Mask.of_union hh
    exact hit hb rfl he hr ((of_decide_eq_true (List.all_eq_true.mp hcut w hw')).trans
      (not_lt.mp hw))

theorem sound {B : LocalBlock} {D : ShortData} {lo count : ℕ} (hb : B ∈ LocalBlock.blocks)
    (h : D.check B lo count = true) {i m : ℕ} (hi : lo ≤ i) (hj : i < lo + count)
    (hm : Squarefree m) (hc : m ∉ exceptions) :
    Extension.covered B.keys.stage (B.keys.row i) m := by
  rw [check, Bool.and_eq_true, List.contains_iff_mem] at h
  have hrow := List.all_eq_true.mp h.2 (i-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hi] at hrow
  exact row_sound (LocalBlock.valid_of_mem hb) h.1 hrow hm hc

end ShortData

end NumberTheory.QuadraticForms.Internal.Sieve
