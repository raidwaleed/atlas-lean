/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphSatDecPolyManyOneRedMaximumWeightConnectedSubgraph

/-!
# MAXIMUM WEIGHT CONNECTED SUBGRAPH is NP-complete

`maximumWeightConnectedSubgraph_npComplete` combines `maximumWeightConnectedSubgraph_mem_NP`
with the reduction `satDec_polyManyOneRed_maximumWeightConnectedSubgraph` from SAT and the
NP-completeness of SAT.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6
(1985), 145-159, doi:10.1016/0196-6774(85)90025-2, problem [5], with a reference to A. Vergis,
manuscript, 1983 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph

/-- **MAXIMUM WEIGHT CONNECTED SUBGRAPH is NP-complete.** The decision problem MAXIMUM WEIGHT
CONNECTED SUBGRAPH belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", Journal of Algorithms 6
(1985), 145-159, doi:10.1016/0196-6774(85)90025-2, problem [5], with a reference to A. Vergis,
manuscript, 1983 (not read; unverified). -/
public theorem maximumWeightConnectedSubgraph_npComplete :
    Cslib.Complexity.NPComplete maximumWeightConnectedSubgraphDec :=
  Cslib.Complexity.NPComplete.mk maximumWeightConnectedSubgraph_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumWeightConnectedSubgraph)

end MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
