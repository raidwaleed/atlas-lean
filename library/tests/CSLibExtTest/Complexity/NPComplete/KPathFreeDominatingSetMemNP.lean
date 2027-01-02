/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetMemNP

namespace MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitEncode delimit)
open Kernel (KernelInstance)

example : kPathFreeDominatingSetDec 2 ∈ Cslib.Complexity.NP :=
  kPathFreeDominatingSet_mem_NP 2 le_rfl

-- Only the target may be left out. Neither the certificate nor the search lists the isolates.
private def sparse : KernelInstance := (1000000, [(0, 1)])

example : verify 2 (sparse, [1]) = true := by decide +kernel
example : verify 2 (sparse, [0]) = false := by decide +kernel
example : verify 2 (sparse, []) = false := by decide +kernel
example : verify 3 (sparse, []) = true := by decide +kernel

-- A walk around a two-cycle repeats a vertex, so it cannot witness a three-vertex path.
example : forbidden 3 [(0, 1), (1, 0)] [] = false := by decide +kernel
example : forbidden 3 [(0, 1), (1, 2)] [] = true := by decide +kernel

-- The two payloads for 2 have the same value; the arc must count as repeated.
example : (bitDecode (α := KernelInstance) (delimit (bitEncode (3 : ℕ)) ++
    delimit (delimit [] ++ [false]) ++ delimit (delimit [] ++ [false, true]))).map
    (fun i => verify 2 (i, [2])) = some false := by decide +kernel

-- A loop or an out-of-range endpoint fails even when no three-vertex path exists.
example : verify 3 ((2, [(0, 0)]), []) = false := by decide +kernel
example : verify 3 ((2, [(2, 0)]), []) = false := by decide +kernel
example : verify 3 ((2, [(0, 2)]), []) = false := by decide +kernel

-- Malformed inputs fail to decode before the typed check runs.
example : bitDecode (α := KernelInstance × List ℕ) (delimit []) = none := by decide +kernel
example : bitDecode (α := KernelInstance × List ℕ) (delimit (bitEncode sparse) ++ [true]) =
    none := by decide +kernel

end MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet
