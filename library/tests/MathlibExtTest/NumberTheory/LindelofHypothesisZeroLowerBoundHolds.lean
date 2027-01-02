/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LindelofHypothesisZeroLowerBoundHolds

namespace MathlibExt.NumberTheory.LindelofHypothesisWanted

example : (0 : ENNReal) ≤ lindelofPointwiseGrowthExponent :=
  zeroLowerBound_holds

example (h : C62a ≤ 0) : C62a = 0 :=
  le_antisymm h zeroLowerBound_holds

end MathlibExt.NumberTheory.LindelofHypothesisWanted
