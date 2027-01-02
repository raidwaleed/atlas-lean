/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CosineProductIntegrationNonzeroNPComplete

/-!
Tests of the NP-completeness of COSINE PRODUCT INTEGRATION (nonzero form): the theorem gives
membership in NP and NP-hardness.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration

-- Both halves of NP-completeness are available.
example : cosineProductIntegrationNonzeroDec ∈ Cslib.Complexity.NP ∧
    Cslib.Complexity.NPHard cosineProductIntegrationNonzeroDec :=
  cosineProductIntegrationNonzero_npComplete

end MetaMathlibExt.Complexity.NPComplete.CosineProductIntegration
