/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MatchingCutMemNP

/-!
# MATCHING CUT NP membership tests

The tests decide the condition `Valid` of the membership proof on instances and certificates. On
the four-cycle through `0, 2, 1, 3`, a red side whose two cut edges are disjoint passes; a red side
whose cut edges meet, a blue vertex that is also listed as red, and a red list that names no vertex
of the graph fail. On the complete graph on `0, 1, 2, 3` with the isolated vertex `4`, the
certificate with the four clique vertices red and `4` blue passes. An edge listed in both orders
fails. For the complete graph with the isolated vertex, `sound` on the passing certificate gives a
well-formed instance with a decomposition, and the decision problem accepts a bit string that spells
the vertex count of this instance a second way. No certificate passes for the complete graph on four
vertices alone.
-/

namespace CSLibExtTest.Complexity.NPComplete.MatchingCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MatchingCut

example : matchingCutDec ∈ Cslib.Complexity.NP := matchingCut_mem_NP

-- The condition is a conjunction of comparisons and bounded quantifiers over lists.
private instance instDecidableValid (i : MatchingCutInstance) (c : ℕ × List ℕ) :
    Decidable (Valid i c) := by
  unfold Valid WellFormed
  infer_instance

-- The four-cycle through `0, 2, 1, 3` and back to `0`.
private abbrev fourCycle : MatchingCutInstance := (4, [(0, 2), (2, 1), (1, 3), (3, 0)])

-- Red `{0, 2}`, blue vertex `1`: the edges `2 1` and `3 0` cross and share no vertex. Red `{0}`:
-- the crossing edges `0 2` and `3 0` both end at `0`.
example : Valid fourCycle (1, [0, 2]) ∧ ¬ Valid fourCycle (1, [0]) := by
  decide

-- First the vertex `2` is named blue but listed red; then the red list names no vertex below `4`.
example : ¬ Valid fourCycle (2, [0, 2]) ∧ ¬ Valid fourCycle (0, [7]) := by
  decide

-- The complete graph on `0, 1, 2, 3`, its edges listed by perfect matchings, plus the vertex `4`,
-- which no edge meets.
private abbrev completeFourPlus : MatchingCutInstance :=
  (5, [(0, 3), (1, 2), (0, 1), (2, 3), (0, 2), (1, 3)])

-- The four clique vertices red and `4` blue: no edge crosses.
private theorem valid_completeFourPlus : Valid completeFourPlus (4, [2, 0, 3, 1]) := by
  decide

-- The edge `1 2` listed in both orders: the instance is not well-formed.
example : ¬ Valid (3, [(1, 2), (2, 1)]) (0, [1]) := by
  decide

-- Soundness turns the passing certificate into a well-formed instance with a decomposition.
example : WellFormed completeFourPlus ∧ MatchingCutFeasible completeFourPlus :=
  sound valid_completeFourPlus

-- `[true, false]` also spells `5`, whose canonical form is `[true, false, true]`: the bit string
-- decodes to the same instance, and the decision problem accepts it.
example : matchingCutDec (delimit [true, false] ++ bitEncode completeFourPlus.2) = true := by
  have h : bitDecode (α := MatchingCutInstance)
      (delimit [true, false] ++ bitEncode completeFourPlus.2) = some completeFourPlus := by
    decide
  simpa only [matchingCutDec, h, decide_eq_true_eq] using sound valid_completeFourPlus

-- The complete graph on four vertices alone.
private abbrev completeFour : MatchingCutInstance :=
  (4, [(0, 3), (1, 2), (0, 1), (2, 3), (0, 2), (1, 3)])

-- The graph of an instance is Mathlib's `SimpleGraph.fromRel` of edge membership, so Mathlib's
-- instance for `fromRel` decides its adjacency.
private instance instDecidableRelAdjCompleteFour : DecidableRel (Graph completeFour).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel
    fun i j : Fin 4 => ((i : ℕ), (j : ℕ)) ∈ completeFour.2).Adj)

-- No certificate passes: a passing one would, by soundness, give a decomposition, and every
-- coloring of the complete graph with both colors puts two neighbors of some vertex on its other
-- side.
example (c : ℕ × List ℕ) : ¬ Valid completeFour c := by
  have hnone : ¬ MatchingCutFeasible completeFour := by
    unfold MatchingCutFeasible IsDecomposition
    decide
  exact fun h => hnone (sound h).2

end CSLibExtTest.Complexity.NPComplete.MatchingCutMemNP
