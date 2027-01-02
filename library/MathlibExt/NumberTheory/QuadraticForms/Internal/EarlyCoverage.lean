/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.EarlyStrips
public import MathlibExt.NumberTheory.QuadraticForms.Internal.InitialInterval
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TailDirectory

/-!
# Checking the initial interval with selected fourth coordinates

Each row specifies a slice containing a list of coordinates and a list of direct
vectors. Coordinates not on the list need never be tested. Vectors with last
coordinate zero are shared by all the extensions of the same ternary form.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail.Early

open Neighbour

def trial (B : LocalBlock) (P : Plan) (q : ℕ) (A : Extension) (L : ℕ) (w : ℤ) : ℕ :=
  let t := Strip.transfer (strips B.keys.stage P 5001) (2 * Receiver.det B.keys.stage.T) 5001
    (disc A * w ^ 2)
  if localCheck B q A L w then t else Mask.repeatFrom (B.localMask A w L) L 0 5001 &&& t

variable {B : LocalBlock} {P : Plan} {q i m : ℕ} {A : Extension}

private theorem trial_sound {w : ℤ} {L : ℕ} (hb : Ready B P q) (ha : A.T = B.keys.stage.T)
    (hs : Squarefree m) (h : (trial B P q A L w).testBit m = true) : A.represents m := by
  have hh : (A.locallySoluble m w ∧ A.uniqueMark w) ∧
      (Strip.transfer (strips B.keys.stage P 5001) (2 * Receiver.det B.keys.stage.T) 5001
        (disc A * w ^ 2)).testBit m = true := by
    simp only [trial] at h
    split at h
    next hc => exact ⟨hb.local_sound ha hs hc, h⟩
    next =>
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      have hbit := Mask.of_repeatFrom h.1
      rw [zero_add] at hbit
      exact ⟨LocalBlock.local_sound hb.valid ha hbit, h.2⟩
  have hd : 0 < 2 * Receiver.det B.keys.stage.T := by
    rw [Receiver.det_eq]
    exact mul_pos two_pos hb.pos.det_pos
  obtain ⟨hn, hh'⟩ := Strip.transfer_sound
    (Q := fun g => Plan.squareDivisor B.keys.stage g ∨ P.permits g) hd
    (fun _ _ => strip_sound hb.even) hh.2
  have he : disc A * w ^ 2 - 2 * Receiver.det B.keys.stage.T * m = A.residual m w := by
    rw [disc_eq, Receiver.det_eq, ← ha, Extension.residual]
  rw [he] at hn hh'
  exact hb.represents ha hn hh.1.1 hh.1.2 hh'

/- The two lengths and the starting bit in the list of vectors and trial coordinates. -/
def rowCheck (D : InitialData) (B : LocalBlock) (P : Plan) (q i : ℕ) : Bool :=
  let A := B.keys.row i
  let recd := D.records >>> (23 * i)
  let n := recd % 8
  let v := (recd >>> 3) % 16
  let off := (recd >>> 7) % 65536
  let xs := D.vectors >>> off
  let ws := fields xs 5 n
  let vs := fields (xs >>> (5 * n)) 23 v
  let found := Mask.union (fun (w : ℕ) => trial B P q A D.period w) ws
  let direct := Mask.union (InitialData.directBit A) vs
  Mask.includes (found ||| direct) (Mask.exclude (initial 5001) (D.sharedBits B.keys.stage.T))

def check (D : InitialData) (B : LocalBlock) (P : Plan) (q lo count : ℕ) : Bool :=
  (List.range count).all fun j => rowCheck D B P q (lo + j)

/- A verified initial interval supplies a representation of every required target in it. -/
theorem sound {D : InitialData} {lo count : ℕ} (hb : Ready B P q)
    (h : check D B P q lo count = true) (hi : lo ≤ i) (hj : i < lo + count)
    (hm : Squarefree m) (hc : m ∉ exceptions) (hsmall : m ≤ 5000) :
    (B.keys.row i).represents m := by
  have ht := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hi] at ht
  cases he : (D.sharedBits B.keys.stage.T).testBit m with
  | true => exact InitialData.shared_sound (A := B.keys.row i) he
  | false =>
    have hh := Mask.includes.get ht
      (Mask.exclude_iff.mpr ⟨initial_bit hm hc (Nat.lt_succ_of_le hsmall), he⟩)
    rw [Nat.testBit_or, Bool.or_eq_true] at hh
    rcases hh with h' | h'
    · obtain ⟨_, _, hw⟩ := Mask.of_union h'
      exact trial_sound hb rfl hm hw
    · obtain ⟨_, _, hv⟩ := Mask.of_union h'
      exact explicit_sound hv

end NumberTheory.QuadraticForms.Internal.Sieve.Tail.Early
