/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.SerialBatchingTotalTardinessMemNP

/-!
# Tests for the serial-batching total tardiness verifier
-/

namespace CSLibExtTest.Complexity.NPComplete.SerialBatchingTotalTardinessMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SerialBatchingTotalTardiness

example : serialBatchingTotalTardinessDec ∈ Cslib.Complexity.NP :=
  serialBatchingTotalTardiness_mem_NP

private def input (k : ℕ) : SerialBatchingTotalTardinessInstance := (1, [(1, 1), (2, 6)], k)

-- One setup, both jobs finish at 4. Only the first job is late, by three units.
private def together : List Row := [((1, 1), 0), ((2, 6), 0)]

example : check (input 3) together = true := by decide +kernel
example : check (input 2) together = false := by decide +kernel

-- Separate batches finish at 2 and 5. Starting the second at 1 would overlap the first.
private def apart (s : ℕ) : List Row := [((1, 1), 0), ((2, 6), s)]

example : check (input 1) (apart 2) = true := by decide +kernel
example : check (input 1) (apart 1) = false := by decide +kernel

-- With equal starts both jobs are in one batch, so the first job is three units late.
example : check (input 1) (apart 0) = false := by decide +kernel

-- A second batch delayed until 5 is two units late as well. Each tardiness fits 2,
-- but the sum needs a budget of 3.
example : check (input 2) (apart 5) = false := by decide +kernel
example : check (input 3) (apart 5) = true := by decide +kernel

-- The rows must list the jobs of the instance in order.
example : check (input 3) together.tail = false := by decide +kernel
example : check (input 3) together.reverse = false := by decide +kernel
example : check (input 3) [((1, 4), 0), ((2, 6), 0)] = false := by decide +kernel

-- A noncanonical encoding of the bound 4 has just two zero bits.
private def raw := delimit (bitEncode (1 : ℕ)) ++
  (delimit (bitEncode ([(1, 1), (2, 6)] : List (ℕ × ℕ))) ++ [false, false])

example : raw ≠ bitEncode (input 4) := by decide +kernel
example : bitDecode raw = some (input 4) := by decide +kernel
example : check (input 4) together = true := by decide +kernel

-- Empty job list, zero setup, and a malformed encoding.
example : check (1, [], 0) [] = true := by decide +kernel
example : check (0, [], 0) [] = false := by decide +kernel
example : bitDecode (α := SerialBatchingTotalTardinessInstance) [] = none := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.SerialBatchingTotalTardinessMemNP
