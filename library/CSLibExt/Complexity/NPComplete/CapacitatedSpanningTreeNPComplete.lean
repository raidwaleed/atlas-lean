/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeHardness
import CSLibExt.Complexity.NPComplete.CapacitatedSpanningTreeMemNP

/-!
# CAPACITATED SPANNING TREE is NP-complete

`capacitatedSpanningTree_npComplete` combines `capacitatedSpanningTree_mem_NP` with the reduction
`satDec_polyManyOneRed_capacitatedSpanningTree` from SAT and the NP-completeness of SAT.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND5] CAPACITATED SPANNING TREE (not read;
unverified); C. H. Papadimitriou, "The complexity of the capacitated tree problem", Networks 8
(1978), 217-230, doi:10.1002/net.3230080306 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree

/-- **CAPACITATED SPANNING TREE is NP-complete.** The decision problem CAPACITATED SPANNING TREE
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND5] CAPACITATED SPANNING TREE (not read;
unverified); C. H. Papadimitriou, "The complexity of the capacitated tree problem", Networks 8
(1978), 217-230, doi:10.1002/net.3230080306 (not read; unverified). -/
public theorem capacitatedSpanningTree_npComplete :
    Cslib.Complexity.NPComplete capacitatedSpanningTreeDec :=
  Cslib.Complexity.NPComplete.mk capacitatedSpanningTree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_capacitatedSpanningTree)

end MetaMathlibExt.Complexity.NPComplete.CapacitatedSpanningTree
