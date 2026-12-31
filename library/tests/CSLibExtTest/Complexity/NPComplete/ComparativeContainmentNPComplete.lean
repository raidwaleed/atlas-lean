/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ComparativeContainmentNPComplete
import CSLibExt.Complexity.NPComplete.ComparativeContainmentUnitWeightsMemNP

/-!
# Tests for the NP-completeness of COMPARATIVE CONTAINMENT

* COMPARATIVE CONTAINMENT with unit weights is in NP, so it has a polynomial-time many-one
  reduction to the problem with arbitrary positive integer weights.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeContainment

example : Cslib.Complexity.PolyManyOneRed
    ComparativeContainmentUnitWeights.comparativeContainmentUnitWeightsDec
    comparativeContainmentDec :=
  comparativeContainment_npComplete.2 _
    ComparativeContainmentUnitWeights.comparativeContainmentUnitWeights_mem_NP

end MetaMathlibExt.Complexity.NPComplete.ComparativeContainment
