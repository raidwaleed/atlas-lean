/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.InducedPathDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Complexity.NPComplete.InducedPathSatDecPolyManyOneRedInducedPath
import CSLibExt.Complexity.NPComplete.InducedPathMemNP

/-!
# INDUCED PATH is NP-complete

Combine membership in NP with the reduction from SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedPath

/-- **INDUCED PATH is NP-complete.**
For a finite simple undirected graph and a positive bound at most its order, ask whether
some vertex subset of at least that size induces a simple path.
The decision problem on bit strings, rejecting undecodable and malformed inputs, belongs to
NP and every decision problem in NP has a polynomial-time many-one reduction to it.

Sources: M. R. Garey and D. S. Johnson, *Computers and Intractability* (not read; unverified),
Freeman, 1979, GT23; M. Yannakakis, *Node- and edge-deletion NP-complete problems*
(not read; unverified), STOC 1978, Theorem 4. -/
public theorem inducedPath_npComplete :
    Cslib.Complexity.NPComplete inducedPathDec :=
  Cslib.Complexity.NPComplete.mk inducedPath_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_inducedPath)

end MetaMathlibExt.Complexity.NPComplete.InducedPath
