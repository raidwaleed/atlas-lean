/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.SharedRow
public import MathlibExt.NumberTheory.QuadraticForms.Internal.FallbackTail

/-!
# A table of reusable schedules

A descriptor contains up to four signed slots with exclusion flags, a coefficient
and a slice of the multiplier array. Each descriptor is checked independently. The
row which uses it checks the slot list and the exclusions again against the
actual divisor branch; no assumption about the encoding is necessary.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.Tail

def fields (data width count : ℕ) : List ℕ :=
  (List.range count).map fun i => (data >>> (width * i)) % (1 <<< width)

structure Directory where
  count : ℕ
  headers : ℕ
  data : ℕ

namespace Directory

def get (D : Directory) (i : ℕ) : Shared :=
  let x := D.headers >>> (64 * i)
  let slots := (fields x 8 4).filter fun v => v % 64 != 0
  let r := slots.map fun v => if v.testBit 6 then -((v % 64 : ℕ) : ℤ) else ((v % 64 : ℕ) : ℤ)
  let om := (slots.filter fun v => v.testBit 7).map fun v => v % 64
  let c := (x >>> 32) % 4096
  let n := (x >>> 44) % 128
  let off := (x >>> 51) % 8192
  ⟨r, om, c, fields (D.data >>> (8 * off)) 8 n⟩

def check (D : Directory) : Bool :=
  (List.range D.count).all fun i => (D.get i).check

theorem valid {D : Directory} (h : D.check = true) {i : ℕ} (hi : i < D.count) :
    (D.get i).check = true := List.all_eq_true.mp h _ (List.mem_range.mpr hi)

end Directory

end NumberTheory.QuadraticForms.Internal.Sieve.Tail
