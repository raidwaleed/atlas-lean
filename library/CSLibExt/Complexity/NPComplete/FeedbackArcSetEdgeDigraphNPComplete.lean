/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphHardness
import CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# FEEDBACK ARC SET on edge digraphs is NP-complete

`feedbackArcSetEdgeDigraph_npComplete` combines membership in NP with the polynomial-time many-one
reduction from SAT.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph

/-- **FEEDBACK ARC SET on edge digraphs is NP-complete.** The decision problem FEEDBACK ARC SET on
loopless edge digraphs (line digraphs of directed graphs) with `0 < K ≤ |A|`, where `A` is the set
of arcs, belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it. -/
public theorem feedbackArcSetEdgeDigraph_npComplete :
    Cslib.Complexity.NPComplete feedbackArcSetEdgeDigraphDec :=
  Cslib.Complexity.NPComplete.mk feedbackArcSetEdgeDigraph_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_feedbackArcSetEdgeDigraph)

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph
