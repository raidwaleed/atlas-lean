/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.TwoColorSevenPowerPartitionTwoColorMultiplePartitionCountSevenPowCongr

/-! # Tests for two-color partition progressions modulo powers of seven -/

namespace MathlibExtTest.Combinatorics.Enumerative.Partition
namespace TwoColorSevenPowerPartitionTwoColorMultiplePartitionCountSevenPowCongr

open MetaMathlibExt

example (n : ℕ) : 49 ∣ twoColorMultiplePartitionCount 343 (2401 * n + 1615) :=
  (twoColorMultiplePartitionCount_seven_pow_congr 2 1 n (by decide)).1

example (n : ℕ) : 343 ∣ twoColorMultiplePartitionCount 2401 (16807 * n + 7103) :=
  (twoColorMultiplePartitionCount_seven_pow_congr 2 1 n (by decide)).2.1

example : 49 ∣ twoColorMultiplePartitionCount 49 96 :=
  (twoColorMultiplePartitionCount_seven_pow_congr 1 0 1 (by decide)).2.2.1

example : 343 ∣ twoColorMultiplePartitionCount 49 537 ∧
    343 ∣ twoColorMultiplePartitionCount 49 586 ∧ 343 ∣ twoColorMultiplePartitionCount 49 684 :=
  let h := (twoColorMultiplePartitionCount_seven_pow_congr 1 0 1 (by decide)).2.2.2
  ⟨h 3 (by decide), h 4 (by decide), h 6 (by decide)⟩

end TwoColorSevenPowerPartitionTwoColorMultiplePartitionCountSevenPowCongr
end MathlibExtTest.Combinatorics.Enumerative.Partition
