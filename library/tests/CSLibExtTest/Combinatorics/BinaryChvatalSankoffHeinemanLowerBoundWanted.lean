/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.BinaryChvatalSankoffHeinemanLowerBoundWanted

/-! The exact rational endpoint for the limit inferior of normalized binary LCS lengths. -/

namespace CSLibExtTest.Combinatorics.BinaryChvatalSankoffHeinemanLowerBoundWanted

open MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

example : (792665992 : ℝ) / 1000000000 ≤ Filter.liminf normalizedExpectedLCS Filter.atTop :=
  heinemanLowerBound_wanted

example : ¬ C31a < (792665992 : ℝ) / 1000000000 :=
  not_lt.mpr heinemanLowerBound_wanted

end CSLibExtTest.Combinatorics.BinaryChvatalSankoffHeinemanLowerBoundWanted
