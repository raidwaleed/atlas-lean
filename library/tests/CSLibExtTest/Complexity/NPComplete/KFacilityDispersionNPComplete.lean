/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KFacilityDispersionNPComplete
import CSLibExt.Complexity.NPComplete.MetricKCenterMemNP

/-!
# Tests for the NP-completeness of K-FACILITY DISPERSION

* METRIC K-CENTER, on the same instance type, is in NP, so it has a polynomial-time many-one
  reduction to K-FACILITY DISPERSION.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion

example : Cslib.Complexity.PolyManyOneRed MetricKCenter.metricKCenterDec
    kFacilityDispersionDec :=
  kFacilityDispersion_npComplete.2 _ MetricKCenter.metricKCenter_mem_NP

end MetaMathlibExt.Complexity.NPComplete.KFacilityDispersion
