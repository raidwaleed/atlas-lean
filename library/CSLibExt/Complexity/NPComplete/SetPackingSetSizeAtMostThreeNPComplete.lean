/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThreeHardness
import CSLibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThreeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SET PACKING with sets of size at most 3 is NP-complete

`setPackingSetSizeAtMostThree_npComplete` combines membership in NP with the reduction from SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree

/-- **SET PACKING is NP-complete for sets of size at most 3.** The decision problem SET PACKING,
restricted to collections whose sets all have at most `3` elements, belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem setPackingSetSizeAtMostThree_npComplete :
    Cslib.Complexity.NPComplete setPackingSetSizeAtMostThreeDec :=
  Cslib.Complexity.NPComplete.mk setPackingSetSizeAtMostThree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_setPackingSetSizeAtMostThree)

end MetaMathlibExt.Complexity.NPComplete.SetPackingSetSizeAtMostThree
