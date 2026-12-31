/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingHardness
import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingMemNP

/-! # NP-completeness of cost-parametric linear programming -/

namespace MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming

/-- **COST-PARAMETRIC LINEAR PROGRAMMING is NP-complete.** The decision problem with a positive
rational norm bound, a nonempty set of selected coordinates and a strict threshold on the
attained minimum belongs to NP. Every decision problem in NP has a polynomial-time many-one
reduction to it. Undecodable bit strings and malformed instances are rejected.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), problem [MP3],
p. 245 (not read; unverified); R. G. Jeroslow, *Bracketing discrete problems by two problems of
linear optimization* (1976), 205–216 (not read; unverified). -/
public theorem costParametricLinearProgramming_npComplete :
    Cslib.Complexity.NPComplete costParametricLinearProgrammingDec :=
  Cslib.Complexity.NPComplete.mk costParametricLinearProgramming_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed Cslib.Complexity.Karp.sat3Dec_npComplete.2
      sat3Dec_polyManyOneRed_costParametricLinearProgramming)

end MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming
