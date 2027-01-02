/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.RangeCoverage
public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalBlocks

/-!
# Periodic coverage and intermediate targets at ternary step 27

Nonzero rule codes select an auxiliary rotation. The next fields give the last index of
the trials for the periodic part, which start at index zero, and the number of trials for
the intermediate interval. A zero code reserves a row for a different coverage argument.
-/

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Sieve.RangeData

open LocalBlock

def data27 : RangeData :=
  ⟨49,
   packWords 312 [
      0x60400003020000a0200000c0800006040001604000018100000c080002c0800003020000181,
      0x302000018100000c0800006040000302000018100000c08000060400003020000181000058100,
      0x810100dc1000006040000302000018100000c080002c0800003020000a0200000c080806e08000,
      0x800032080c0420a000018100000c080000c040b037040000181000018080000604000030200001,
      0x302000018100000c08000060400003020000a0200000c0800032080000302000018100000c0,
      0xa0200000c080000604000030200008820181cc20000060400003020000181000050180002c080,
      0x441000006040607308000018100000c081c068140000302000], 0,
   0⟩

theorem tail27_0 : data27.check block27 0 72 = true := by decide +kernel

end NumberTheory.QuadraticForms.Internal.Sieve.RangeData
