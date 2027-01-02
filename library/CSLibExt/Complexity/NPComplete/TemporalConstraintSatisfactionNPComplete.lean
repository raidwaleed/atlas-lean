/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TemporalConstraintSatisfactionMemNP
import CSLibExt.Complexity.NPComplete.TemporalConstraintSatisfactionSatDecPolyManyOneRedTemporalConstraintSatisfaction
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TEMPORAL CONSTRAINT SATISFACTION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction

/-- **TEMPORAL CONSTRAINT SATISFACTION is NP-complete:** the decision problem on bitstrings belongs
to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Instance: a number $n$ of real variables $X_0, \dots, X_{n-1}$; a finite list of unary constraints,
each a variable $X_i$ and a finite list of closed intervals $[a, b]$ with rational endpoints $a \le
b$; and a finite list of binary constraints, each an ordered pair of variables $(X_i, X_j)$,
possibly $i = j$, and such a list of intervals. Question: are there real values of the variables
such that each unary constraint has $X_i$ in one of its intervals and each binary constraint has
$X_j - X_i$ in one of its intervals?

Source: R. Dechter, I. Meiri, and J. Pearl, "Temporal constraint networks", Artificial Intelligence
49 (1991), 61-95, doi:10.1016/0004-3702(91)90006-6, Section 2 (TCSP) and Theorem 4.1 (deciding
consistency of a TCSP is NP-hard) (not read; unverified). The paper credits it to E. Davis (private
communication, 1989) (not read; unverified). -/
public theorem temporalConstraintSatisfaction_npComplete :
    Cslib.Complexity.NPComplete temporalConstraintSatisfactionDec :=
  Cslib.Complexity.NPComplete.mk temporalConstraintSatisfaction_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_temporalConstraintSatisfaction)

end MetaMathlibExt.Complexity.NPComplete.TemporalConstraintSatisfaction
