/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.InitialInterval

/-!
# Initial targets at the ternary stage of index 27

The three packed integers hold the shared ternary vectors, the row descriptors and
additional representations particular to a row, in that order.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.InitialData

open LocalBlock

def data27 : InitialData :=
  ⟨49, 1,
   packWords 312 [
      0x4cccb],
   packWords 312 [
      0x1000040001000040001000060001000040001800040001000050001000040001800040001000,
      0x40001000060001000030001000040001400040001800040001800040001000030001000040,
      0x40001000030001400040001c00040001000040002c00170001000040001800070001000060001,
      0x41001040046c000400014000400010000400014000f0001000040001000080001800040001000,
      0x10500410010f0],
   packWords 312 [
      0x2317c6]⟩

theorem initial27_0 : data27.check block27 0 72 = true := by decide +kernel

end NumberTheory.QuadraticForms.Internal.Sieve.InitialData
