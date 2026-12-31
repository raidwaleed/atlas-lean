/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsDefs
import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsHardness
import CSLibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquationsNonnegativeIntegerSolutionLinearEquationsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations

/-- **NON-NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS is NP-complete.** The decision problem NON-
NEGATIVE INTEGER SOLUTION OF LINEAR EQUATIONS belongs to NP, and every decision problem in NP
reduces to it by a polynomial-time many-one reduction.

An instance gives finitely many pairs `(x, b)` of an integer `m`-tuple `x` and an integer `b`. The
question is whether some `m`-tuple `y` of natural numbers satisfies `x · y = b` for every pair
`(x, b)`. Numbers are written in binary, and bit strings that decode to no well-formed instance are
no-instances.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979), problem [MP1] INTEGER
PROGRAMMING, comment; S. Sahni, "Computationally related problems" (1974), doi:10.1137/0203021;
I. Borosh and L. B. Treybig (1976), doi:10.1090/S0002-9939-1976-0396605-3 (not read; unverified). -/
public theorem nonnegativeIntegerSolutionLinearEquations_npComplete :
    Cslib.Complexity.NPComplete nonnegativeIntegerSolutionLinearEquationsDec :=
  Cslib.Complexity.NPComplete.mk nonnegativeIntegerSolutionLinearEquations_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_nonnegativeIntegerSolutionLinearEquations)

end MetaMathlibExt.Complexity.NPComplete.NonnegativeIntegerSolutionLinearEquations
