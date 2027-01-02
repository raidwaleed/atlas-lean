/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraphNPComplete
import CSLibExt.Complexity.NPComplete.FeedbackArcSetMemNP

/-!
# Tests for the NP-completeness of FEEDBACK ARC SET on edge digraphs

* FEEDBACK ARC SET on finite digraphs without loops or multiple arcs is in NP, so it has a
  polynomial-time many-one reduction to the problem on edge digraphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph

example : Cslib.Complexity.PolyManyOneRed FeedbackArcSet.feedbackArcSetDec
    feedbackArcSetEdgeDigraphDec :=
  feedbackArcSetEdgeDigraph_npComplete.2 _ FeedbackArcSet.feedbackArcSet_mem_NP

end MetaMathlibExt.Complexity.NPComplete.FeedbackArcSetEdgeDigraph
