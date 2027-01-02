/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.TransferStrip
public import MathlibExt.NumberTheory.QuadraticForms.Internal.NeighbourReduction

/-!
# The initial interval in a stage requiring neighbour moves

Direct representations by the ternary form can be used for every extension in the
stage. Other direct representations are indexed by the canonical extension. The
remaining bits of the initial interval are checked by the local and transfer masks.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve

local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Vec3" => Fin 3 → ℤ

structure InitialData where
  period : ℕ
  sharedCount : ℕ
  shared : ℕ
  records : ℕ
  vectors : ℕ

namespace InitialData

def offset (D : InitialData) (i : ℕ) : ℕ := (D.records >>> (18 * i)) % 1024

def trials (D : InitialData) (i : ℕ) : List ℤ :=
  let n := D.records >>> (18 * i + 10)
  (List.range (n % 64)).map fun j => ((j * (1 + (n >>> 6) % 4) : ℕ) : ℤ)

def firstThree (v : ℕ) : Vec3 :=
  ![(((v % 128 : ℕ) : ℤ) - 58), ((((v >>> 7) % 128 : ℕ) : ℤ) - 47),
    ((((v >>> 14) % 64 : ℕ) : ℤ) - 13)]

def directBit (A : Extension) (v : ℕ) : ℕ :=
  explicit A (firstThree v) (((v >>> 20) % 8 : ℕ) : ℤ) 5001

def sharedBits (D : InitialData) (T : Gram3) : ℕ :=
  Mask.union (fun j => explicit ⟨T, 0, 0⟩ (firstThree (D.shared >>> (20 * j))) 0 5001)
    (List.range D.sharedCount)

def directBits (D : InitialData) (A : Extension) (i : ℕ) : ℕ :=
  Mask.union (fun j => directBit A (D.vectors >>> (23 * (D.offset i + j))))
    (List.range (D.offset (i+1) - D.offset i))

def rowCheck (D : InitialData) (B : LocalBlock) (i : ℕ) : Bool :=
  let A := B.keys.row i
  let required := Mask.exclude (initial 5001) (D.sharedBits B.keys.stage.T)
  let found := Mask.union (fun w => Strip.trial B A w D.period 5001) (D.trials i)
  Mask.includes (found ||| D.directBits A i) required

def check (D : InitialData) (B : LocalBlock) (lo count : ℕ) : Bool :=
  (List.range count).all fun j => D.rowCheck B (lo + j)

theorem shared_sound {D : InitialData} {A : Extension} {m : ℕ}
    (h : (D.sharedBits A.T).testBit m = true) : A.represents m := by
  obtain ⟨j, _, hj⟩ := Mask.of_union h
  have he : explicit A (firstThree (D.shared >>> (20 * j))) 0 5001 =
      explicit ⟨A.T, 0, 0⟩ (firstThree (D.shared >>> (20 * j))) 0 5001 := by
    simp [explicit]
  exact explicit_sound (he.symm ▸ hj)

private theorem direct_sound {D : InitialData} {A : Extension} {m i : ℕ}
    (h : (D.directBits A i).testBit m = true) : A.represents m := by
  obtain ⟨_, _, hj⟩ := Mask.of_union h
  exact explicit_sound hj

theorem sound {B : LocalBlock} {D : InitialData} {lo count i m : ℕ}
    (hb : B ∈ LocalBlock.blocks) (h : D.check B lo count = true)
    (hi : lo ≤ i) (hj : i < lo + count) (hm : Squarefree m) (hc : m ∉ exceptions)
    (hsmall : m ≤ 5000) : Extension.covered B.keys.stage (B.keys.row i) m := by
  have hs := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hi] at hs
  cases he : (D.sharedBits B.keys.stage.T).testBit m with
  | true => exact Or.inl (shared_sound (A := B.keys.row i) he)
  | false =>
    have he' := Mask.includes.get hs
      (Mask.exclude_iff.mpr ⟨initial_bit hm hc (Nat.lt_succ_of_le hsmall), he⟩)
    rw [Nat.testBit_or, Bool.or_eq_true] at he'
    rcases he' with he' | he'
    · obtain ⟨w, _, hw⟩ := Mask.of_union he'
      exact Strip.trial_sound (LocalBlock.valid_of_mem hb) rfl hw
    · exact Or.inl (direct_sound he')

end InitialData

end NumberTheory.QuadraticForms.Internal.Sieve
