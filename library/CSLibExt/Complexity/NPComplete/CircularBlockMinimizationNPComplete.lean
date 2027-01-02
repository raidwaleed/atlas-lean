/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CircularBlockMinimizationDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.CircularBlockMinimizationHardness
import CSLibExt.Complexity.NPComplete.CircularBlockMinimizationMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# CIRCULAR BLOCK MINIMIZATION is NP-complete

`circularBlockMinimization_npComplete` combines membership in NP with the polynomial-time many-one
reduction from SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization

/-- **CIRCULAR BLOCK MINIMIZATION is NP-complete.** The decision problem CIRCULAR BLOCK
MINIMIZATION belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction. -/
public theorem circularBlockMinimization_npComplete :
    Cslib.Complexity.NPComplete circularBlockMinimizationDec :=
  Cslib.Complexity.NPComplete.mk circularBlockMinimization_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_circularBlockMinimization)

end MetaMathlibExt.Complexity.NPComplete.CircularBlockMinimization
