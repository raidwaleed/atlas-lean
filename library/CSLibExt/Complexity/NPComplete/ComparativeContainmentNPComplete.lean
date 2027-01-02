/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparativeContainmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ComparativeContainmentHardness
import CSLibExt.Complexity.NPComplete.ComparativeContainmentMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# COMPARATIVE CONTAINMENT is NP-complete

`comparativeContainment_npComplete` combines membership in NP with the polynomial-time many-one
reduction from SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeContainment

/-- **COMPARATIVE CONTAINMENT is NP-complete.** The decision problem COMPARATIVE CONTAINMENT belongs
to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem comparativeContainment_npComplete :
    Cslib.Complexity.NPComplete comparativeContainmentDec :=
  Cslib.Complexity.NPComplete.mk comparativeContainment_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_comparativeContainment)

end MetaMathlibExt.Complexity.NPComplete.ComparativeContainment
