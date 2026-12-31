/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwoDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwoSatDecPolyManyOneRedFeasibleRegisterAssignmentOutDegreeAtMostTwo
import CSLibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwoFeasibleRegisterAssignmentOutDegreeAtMostTwoMemNP

/-!
# FEASIBLE REGISTER ASSIGNMENT is NP-complete for out-degree at most 2
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo

/-- **FEASIBLE REGISTER ASSIGNMENT is NP-complete for out-degree at most 2.** The decision problem
FEASIBLE REGISTER ASSIGNMENT for out-degree at most 2 belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979) (not read; unverified), p. 272, problem [PO2] FEASIBLE
REGISTER ASSIGNMENT (comment: remains NP-complete even if all vertices of $G$ have out-degree 2
or less). R. Sethi, *Complete register allocation problems*, SIAM Journal on Computing 4 (1975),
226-248, doi:10.1137/0204020 (not read; unverified). -/
public theorem feasibleRegisterAssignmentOutDegreeAtMostTwo_npComplete :
    Cslib.Complexity.NPComplete feasibleRegisterAssignmentOutDegreeAtMostTwoDec :=
  Cslib.Complexity.NPComplete.mk feasibleRegisterAssignmentOutDegreeAtMostTwo_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_feasibleRegisterAssignmentOutDegreeAtMostTwo)

end MetaMathlibExt.Complexity.NPComplete.FeasibleRegisterAssignmentOutDegreeAtMostTwo
