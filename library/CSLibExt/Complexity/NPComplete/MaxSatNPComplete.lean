/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaxSatDefs
import CSLibExt.Complexity.NPComplete.MaxSatMemNP
import CSLibExt.Complexity.NPComplete.MaxSatSatDecPolyManyOneRedMaxSat
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MAXIMUM SATISFIABILITY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxSat

/-- **MAXIMUM SATISFIABILITY is NP-complete:** the decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (1979), MAXIMUM SATISFIABILITY (not read; unverified). -/
public theorem maxSat_npComplete :
    Cslib.Complexity.NPComplete maxSatDec :=
  Cslib.Complexity.NPComplete.mk maxSat_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maxSat)

end MetaMathlibExt.Complexity.NPComplete.MaxSat
