/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CircularBlockMinimizationNPComplete
import CSLibExt.Complexity.NPComplete.ConsecutiveBlockMinimizationMemNP

/-!
# Tests for the NP-completeness of CIRCULAR BLOCK MINIMIZATION

* CONSECUTIVE BLOCK MINIMIZATION is in NP, so it has a polynomial-time many-one reduction to the
  circular problem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization

example : Cslib.Complexity.PolyManyOneRed
    ConsecutiveBlockMinimization.consecutiveBlockMinimizationDec circularBlockMinimizationDec :=
  circularBlockMinimization_npComplete.2 _
    ConsecutiveBlockMinimization.consecutiveBlockMinimization_mem_NP

end MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization
