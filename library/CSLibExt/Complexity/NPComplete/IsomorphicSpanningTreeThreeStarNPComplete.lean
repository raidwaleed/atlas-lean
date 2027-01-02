/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarHardness
import CSLibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStarMemNP

/-!
# ISOMORPHIC SPANNING TREE for 3-stars is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar

/-- **ISOMORPHIC SPANNING TREE for 3-stars is NP-complete.** The decision problem
`isomorphicSpanningTreeThreeStarDec` belongs to NP, and every decision problem in NP reduces to it
by a polynomial-time many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND8] ISOMORPHIC SPANNING TREE, comment (c) (not
read; unverified). -/
public theorem isomorphicSpanningTreeThreeStar_npComplete :
    Cslib.Complexity.NPComplete isomorphicSpanningTreeThreeStarDec :=
  Cslib.Complexity.NPComplete.mk isomorphicSpanningTreeThreeStar_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_isomorphicSpanningTreeThreeStar)

end MetaMathlibExt.Complexity.NPComplete.IsomorphicSpanningTreeThreeStar
