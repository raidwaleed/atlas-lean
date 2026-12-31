/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.AsymmetricTspDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.AsymmetricTspHardness
import CSLibExt.Complexity.NPComplete.AsymmetricTspMemNP

/-!
# TRAVELING SALESPERSON (ASYMMETRIC) is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp

/-- **TRAVELING SALESPERSON (ASYMMETRIC) is NP-complete.** The decision problem `asymmetricTspDec`
belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), TRAVELING SALESPERSON
PROBLEM (asymmetric) (not read; unverified). -/
public theorem asymmetricTsp_npComplete :
    Cslib.Complexity.NPComplete asymmetricTspDec :=
  Cslib.Complexity.NPComplete.mk asymmetricTsp_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_asymmetricTsp)

end MetaMathlibExt.Complexity.NPComplete.AsymmetricTsp
