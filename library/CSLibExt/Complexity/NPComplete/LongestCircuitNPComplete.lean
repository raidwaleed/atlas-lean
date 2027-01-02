/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LongestCircuitDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Complexity.NPComplete.LongestCircuitSatDecPolyManyOneRedLongestCircuit
import CSLibExt.Complexity.NPComplete.LongestCircuitMemNP

/-!
# LONGEST CIRCUIT is NP-complete

Combine membership in NP with the reduction from SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestCircuit

/-- **LONGEST CIRCUIT is NP-complete.**
For a finite simple undirected graph with positive integer edge lengths and a positive
integer bound, ask whether some simple cycle has total length at least that bound.
The decision problem on bit strings, rejecting undecodable and malformed inputs, belongs to
NP and every decision problem in NP has a polynomial-time many-one reduction to it.

Sources: M. R. Garey and D. S. Johnson, *Computers and Intractability* (not read; unverified),
Freeman, 1979, ND28; R. M. Karp, *Reducibility among combinatorial problems*
(not read; unverified), Complexity of Computer Computations, Plenum, 1972, pp. 85–103. -/
public theorem longestCircuit_npComplete :
    Cslib.Complexity.NPComplete longestCircuitDec :=
  Cslib.Complexity.NPComplete.mk longestCircuit_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_longestCircuit)

end MetaMathlibExt.Complexity.NPComplete.LongestCircuit
