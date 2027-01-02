/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThreeNPComplete
import CSLibExt.Complexity.NPComplete.SetPackingSetPackingMemNP

/-!
# Tests for the NP-completeness of SET PACKING with sets of size at most 3

* SET PACKING without the bound on the size of the sets is in NP, so it reduces to the restricted
  problem.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree

example : Cslib.Complexity.PolyManyOneRed SetPacking.setPackingDec
    setPackingSetSizeAtMostThreeDec :=
  setPackingSetSizeAtMostThree_npComplete.2 _ SetPacking.setPacking_mem_NP

end MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree
