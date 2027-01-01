/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NaeThreeSatDefs
import CSLibExt.Complexity.NPComplete.NaeThreeSat
import CSLibExt.Complexity.NPComplete.NaeThreeSatReduction
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NOT-ALL-EQUAL 3-SAT is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.NaeThreeSat

/-- **NOT-ALL-EQUAL 3-SAT is NP-complete:** the decision problem on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a number $n$ and a finite list (possibly empty) of clauses over the variables $u_0,
\dots, u_{n-1}$, each clause a list of exactly three literals (a literal may repeat). Question: is
there a truth assignment to $u_0, \dots, u_{n-1}$ under which every clause contains at least one
true literal and at least one false literal?

Source: Michael R. Garey and David S. Johnson, *Computers and Intractability: A Guide to the Theory
of NP-Completeness* (1979), NOT-ALL-EQUAL 3-SAT (not read; unverified); Thomas J. Schaefer, "The
complexity of satisfiability problems" (1978) (not read; unverified). -/
public theorem naeThreeSat_npComplete :
    Cslib.Complexity.NPComplete naeThreeSatDec :=
  Cslib.Complexity.NPComplete.mk naeThreeSat_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_naeThreeSat)

end MetaMathlibExt.Complexity.NPComplete.NaeThreeSat
